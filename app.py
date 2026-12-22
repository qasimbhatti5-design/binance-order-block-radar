
import os
import time
import threading
import uuid
import json
import math
import sys
import urllib.parse
import urllib.request
from pathlib import Path
from datetime import datetime, timezone

from flask import Flask, jsonify, render_template, request
import ccxt

app = Flask(__name__)

CACHE = {"key": None, "time": 0, "data": None}
EMA_CACHE = {"key": None, "time": 0, "data": None}
JOBS = {}
JOBS_LOCK = threading.Lock()

MARKET_OVERVIEW_CACHE = {}
MARKET_OVERVIEW_RUNNING = set()
MARKET_OVERVIEW_LOCK = threading.Lock()
MARKET_TIMEFRAMES = ["15m", "1h", "4h", "24h"]
MARKET_REFRESH_SECONDS = 300

TIMEFRAMES = ["15m", "1h", "4h"]

SWING_LENGTH = 3
ATR_LENGTH = 14
DISPLACEMENT_ATR = 0.8
SEARCH_BACK = 12
MAX_ZONES = 8

MAX_DISTANCE_PCT = {
    "15m": 1.0,
    "1h": 1.0,
    "4h": 1.0,
}

RECENT_BARS = {
    "15m": 150,
    "1h": 150,
    "4h": 150,
}

EMA_DISTANCE_PCT = 1.0

FIAT_BASES = {
    "USD", "EUR", "GBP", "AUD", "CAD",
    "CHF", "JPY", "NZD", "CNY", "CNH",
    "HKD", "SGD", "KRW", "INR", "BRL",
    "MXN", "ZAR", "TRY", "RUB", "PLN",
    "SEK", "NOK", "DKK", "THB", "IDR",
    "PHP", "VND", "TWD", "AED", "SAR",
    "ARS", "CLP", "COP", "PEN", "CZK",
    "HUF", "ILS", "MYR", "PKR"
}


# ---------------------------------------------------------
# EXCHANGE
# ---------------------------------------------------------

def make_exchange():
    return ccxt.binance({
        "enableRateLimit": True,
        "timeout": 30000,
        "options": {
            "defaultType": "future",
            "defaultSubType": "linear",
            "adjustForTimeDifference": True,
        },
    })


def get_usdt_perps(exchange):
    markets = exchange.load_markets()
    symbols = []

    excluded_words = [
        "TSLA", "TESLA", "NVDA", "NVIDIA",
        "SAMSUNG", "005930", "AAPL", "APPLE",
        "MSFT", "MICROSOFT", "AMZN", "AMAZON",
        "GOOGL", "GOOG", "GOOGLE", "META",
        "FACEBOOK", "SPY", "QQQ", "STOCK",
        "SHARES", "ETF",
        "UKOIL", "USOIL", "BRENT", "WTI",
        "NATGAS", "NGAS", "GOLD", "SILVER",
        "COPPER", "CRUDEOIL", "OIL"
    ]

    for symbol, market in markets.items():
        base = str(market.get("base") or "").upper()

        if (
            market.get("active") is not False
            and market.get("swap") is True
            and market.get("linear") is True
            and market.get("quote") == "USDT"
            and market.get("settle") == "USDT"
            and base
            and base not in FIAT_BASES
        ):
            details = (
                str(symbol) + " "
                + base + " "
                + str(market.get("id", "")) + " "
                + str(market.get("info", ""))
            ).upper()

            if not any(word in details for word in excluded_words):
                symbols.append(symbol)

    return symbols


# ---------------------------------------------------------
# EXISTING INDICATORS AND CHART FUNCTIONS
# ---------------------------------------------------------

def calculate_atr(candles, period=ATR_LENGTH):
    true_ranges = []

    for i, candle in enumerate(candles):
        high = float(candle[2])
        low = float(candle[3])

        if i == 0:
            tr = high - low
        else:
            previous_close = float(candles[i - 1][4])
            tr = max(
                high - low,
                abs(high - previous_close),
                abs(low - previous_close)
            )

        true_ranges.append(tr)

    atr_values = [None] * len(candles)

    if len(true_ranges) < period:
        return atr_values

    atr = sum(true_ranges[:period]) / period
    atr_values[period - 1] = atr

    for i in range(period, len(true_ranges)):
        atr = (
            (atr * (period - 1)) + true_ranges[i]
        ) / period
        atr_values[i] = atr

    return atr_values


def calculate_ema(candles, period=21):
    closes = [float(c[4]) for c in candles]

    if len(closes) < period:
        return None

    ema = sum(closes[:period]) / period
    multiplier = 2 / (period + 1)

    for close in closes[period:]:
        ema = (close * multiplier) + (ema * (1 - multiplier))

    return ema


def calculate_ema_series(candles, period=21, points=60):
    closes = [float(c[4]) for c in candles]

    if len(closes) < period:
        return []

    ema = sum(closes[:period]) / period
    multiplier = 2 / (period + 1)
    values = [None] * len(closes)
    values[period - 1] = ema

    for i in range(period, len(closes)):
        ema = (closes[i] * multiplier) + (ema * (1 - multiplier))
        values[i] = ema

    start = max(period - 1, len(candles) - points)

    return [
        [int(candles[i][0]), round(values[i], 12)]
        for i in range(start, len(candles))
        if values[i] is not None
    ]


def make_chart_data(candles, points=60):
    closed = candles[:-1]
    recent = closed[-max(10, int(points)): ]
    chart_candles = []

    for candle in recent:
        try:
            timestamp = int(candle[0])
            values = [float(candle[i]) for i in (1, 2, 3, 4)]

            if all(
                map(
                    lambda value: value == value
                    and abs(value) != float("inf"),
                    values
                )
            ):
                chart_candles.append([timestamp] + values)

        except (TypeError, ValueError, IndexError, OverflowError):
            continue

    return chart_candles


def candle_time(timestamp):
    return datetime.fromtimestamp(
        timestamp / 1000,
        timezone.utc
    ).strftime("%Y-%m-%d %H:%M UTC")


def btc_relationship(coin_candles, btc_candles, lookback=30):
    """
    Compare completed-candle returns for a coin and BTC.
    ALIGNED: strong positive correlation and same net direction.
    FOLLOWING: moderate positive correlation and same net direction.
    OPPOSING: meaningful negative correlation and opposite net direction.
    NEUTRAL: no clear relationship or insufficient data.
    """
    try:
        coin_closed = coin_candles[:-1]
        btc_closed = btc_candles[:-1]
        coin_by_time = {
            int(c[0]): float(c[4])
            for c in coin_closed
            if len(c) > 4 and float(c[4]) > 0
        }
        btc_by_time = {
            int(c[0]): float(c[4])
            for c in btc_closed
            if len(c) > 4 and float(c[4]) > 0
        }
        common_times = sorted(set(coin_by_time).intersection(btc_by_time))
        if len(common_times) < 12:
            return {
                "btc_relationship": "NEUTRAL",
                "btc_correlation": None,
                "btc_correlation_pct": None,
                "coin_change_pct": None,
                "btc_change_pct": None
            }

        common_times = common_times[-(lookback + 1):]
        coin_prices = [coin_by_time[t] for t in common_times]
        btc_prices = [btc_by_time[t] for t in common_times]
        coin_returns = [
            (coin_prices[i] / coin_prices[i - 1]) - 1
            for i in range(1, len(coin_prices))
        ]
        btc_returns = [
            (btc_prices[i] / btc_prices[i - 1]) - 1
            for i in range(1, len(btc_prices))
        ]

        n = min(len(coin_returns), len(btc_returns))
        coin_returns = coin_returns[-n:]
        btc_returns = btc_returns[-n:]
        coin_mean = sum(coin_returns) / n
        btc_mean = sum(btc_returns) / n
        covariance = sum(
            (coin_returns[i] - coin_mean) *
            (btc_returns[i] - btc_mean)
            for i in range(n)
        )
        coin_variance = sum((v - coin_mean) ** 2 for v in coin_returns)
        btc_variance = sum((v - btc_mean) ** 2 for v in btc_returns)
        denominator = (coin_variance * btc_variance) ** 0.5
        correlation = covariance / denominator if denominator else 0.0
        correlation = max(-1.0, min(1.0, correlation))

        coin_change = ((coin_prices[-1] / coin_prices[0]) - 1) * 100
        btc_change = ((btc_prices[-1] / btc_prices[0]) - 1) * 100
        same_direction = (
            (coin_change > 0 and btc_change > 0) or
            (coin_change < 0 and btc_change < 0)
        )
        opposite_direction = (
            (coin_change > 0 and btc_change < 0) or
            (coin_change < 0 and btc_change > 0)
        )

        if correlation >= 0.70 and same_direction:
            relationship = "ALIGNED"
        elif correlation >= 0.35 and same_direction:
            relationship = "FOLLOWING"
        elif correlation <= -0.35 and opposite_direction:
            relationship = "OPPOSING"
        else:
            relationship = "NEUTRAL"

        return {
            "btc_relationship": relationship,
            "btc_correlation": round(correlation, 4),
            "btc_correlation_pct": round(correlation * 100, 1),
            "coin_change_pct": round(coin_change, 3),
            "btc_change_pct": round(btc_change, 3)
        }
    except (TypeError, ValueError, IndexError, ZeroDivisionError, OverflowError):
        return {
            "btc_relationship": "NEUTRAL",
            "btc_correlation": None,
            "btc_correlation_pct": None,
            "coin_change_pct": None,
            "btc_change_pct": None
        }


# ---------------------------------------------------------
# EXISTING ORDER BLOCK DETECTOR
# ---------------------------------------------------------

def detect_order_blocks(
    candles,
    current_price,
    timeframe,
    exchange_name,
    symbol
):
    if len(candles) < 40 or current_price <= 0:
        return []

    closed = candles[:-1]

    if len(closed) < 40:
        return []

    atr_values = calculate_atr(closed)

    last_swing_high = None
    last_swing_low = None

    zones = []
    swing = SWING_LENGTH

    for i in range(len(closed)):
        pivot_index = i - swing

        if pivot_index >= swing:
            left_start = pivot_index - swing
            right_end = pivot_index + swing

            pivot_high = float(closed[pivot_index][2])
            pivot_low = float(closed[pivot_index][3])

            high_window = [
                float(closed[j][2])
                for j in range(left_start, right_end + 1)
            ]

            low_window = [
                float(closed[j][3])
                for j in range(left_start, right_end + 1)
            ]

            if pivot_high == max(high_window):
                last_swing_high = pivot_high

            if pivot_low == min(low_window):
                last_swing_low = pivot_low

        atr = atr_values[i]

        if atr is None or i == 0:
            continue

        candle = closed[i]

        open_price = float(candle[1])
        close = float(candle[4])
        previous_close = float(closed[i - 1][4])

        body = abs(close - open_price)

        strong_bull = (
            close > open_price
            and body >= atr * DISPLACEMENT_ATR
        )

        strong_bear = (
            close < open_price
            and body >= atr * DISPLACEMENT_ATR
        )

        bullish_bos = (
            strong_bull
            and last_swing_high is not None
            and close > last_swing_high
            and previous_close <= last_swing_high
        )

        bearish_bos = (
            strong_bear
            and last_swing_low is not None
            and close < last_swing_low
            and previous_close >= last_swing_low
        )

        direction = None
        opposing_index = None

        if bullish_bos:
            direction = "Bullish"

            for j in range(
                i - 1,
                max(-1, i - SEARCH_BACK - 1),
                -1
            ):
                if float(closed[j][4]) < float(closed[j][1]):
                    opposing_index = j
                    break

        elif bearish_bos:
            direction = "Bearish"

            for j in range(
                i - 1,
                max(-1, i - SEARCH_BACK - 1),
                -1
            ):
                if float(closed[j][4]) > float(closed[j][1]):
                    opposing_index = j
                    break

        if direction is None or opposing_index is None:
            continue

        ob = closed[opposing_index]

        ob_open = float(ob[1])
        ob_high = float(ob[2])
        ob_low = float(ob[3])

        if direction == "Bullish":
            zone_high = ob_open
            zone_low = ob_low
        else:
            zone_high = ob_high
            zone_low = ob_open

        if zone_high <= zone_low:
            continue

        zones.append({
            "direction": direction,
            "zone_low": zone_low,
            "zone_high": zone_high,
            "ob_time": candle_time(ob[0]),
            "bos_time": candle_time(candle[0]),
            "created_index": i,
        })

    recent_limit = RECENT_BARS[timeframe]
    earliest_index = max(0, len(closed) - recent_limit)

    zones = [
        z for z in zones
        if z["created_index"] >= earliest_index
    ]

    zones = zones[-MAX_ZONES:]

    results = []

    for zone in zones:
        invalid = False

        for i in range(zone["created_index"] + 1, len(closed)):
            close = float(closed[i][4])

            if (
                zone["direction"] == "Bullish"
                and close < zone["zone_low"]
            ):
                invalid = True
                break

            if (
                zone["direction"] == "Bearish"
                and close > zone["zone_high"]
            ):
                invalid = True
                break

        if invalid:
            continue

        zone_low = zone["zone_low"]
        zone_high = zone["zone_high"]

        if current_price < zone_low:
            distance = (
                (zone_low - current_price) / current_price
            ) * 100
            position = "Below zone"

        elif current_price > zone_high:
            distance = (
                (current_price - zone_high) / current_price
            ) * 100
            position = "Above zone"

        else:
            distance = 0.0
            position = "Inside zone"

        if distance > MAX_DISTANCE_PCT[timeframe]:
            continue

        results.append({
            "exchange": exchange_name,
            "symbol": symbol,
            "timeframe": timeframe,
            "direction": zone["direction"],
            "price": current_price,
            "zone_low": zone_low,
            "zone_high": zone_high,
            "distance_pct": round(distance, 4),
            "position": position,
            "ob_time": zone["ob_time"],
            "bos_time": zone["bos_time"],
            "status": "ACTIVE",
        })

    return results


# ---------------------------------------------------------
# EXISTING SCANNERS
# ---------------------------------------------------------

def fetch_ohlcv_retry(exchange, symbol, timeframe, limit, attempts=5):
    """Retry transient BINANCE/network failures with patient backoff."""
    retries = 0
    last_error = None
    for attempt in range(max(1, int(attempts))):
        try:
            rows = exchange.fetch_ohlcv(symbol, timeframe=timeframe, limit=limit)
            if not rows:
                raise RuntimeError("BINANCE returned no candles")
            return rows, retries
        except Exception as exc:
            last_error = exc
            if attempt >= attempts - 1:
                break
            retries += 1
            # BINANCE code 510 / rate limits need a longer pause than normal timeouts.
            message = str(exc).lower()
            delay = (2, 4, 8, 12)[min(attempt, 3)] if any(
                token in message for token in ("418", "429", "too frequent", "rate limit", "too many requests")
            ) else (1, 2, 4, 7)[min(attempt, 3)]
            time.sleep(delay)
    raise last_error


def get_ranked_symbols(exchange, limit):
    symbols = get_usdt_perps(exchange)
    tickers = exchange.fetch_tickers()

    ranked = []

    for symbol in symbols:
        ticker = tickers.get(symbol) or {}

        price = ticker.get("last")
        quote_volume = ticker.get("quoteVolume") or 0

        if price and quote_volume:
            ranked.append((quote_volume, symbol, float(price)))

    ranked.sort(reverse=True)
    return ranked[:limit]


def scan_binance(timeframe, limit, progress_callback=None):
    exchange = make_exchange()
    output = []
    errors = []

    try:
        ranked = get_ranked_symbols(exchange, limit)
        btc_symbol = find_btc_symbol(exchange)
        btc_candles, _ = fetch_ohlcv_retry(
            exchange, btc_symbol, timeframe, 150
        )

        if progress_callback:
            progress_callback(0, len(ranked), [], 0, len(errors))

        retry_total = 0
        for index, (_, symbol, price) in enumerate(ranked, start=1):
            if progress_callback and not progress_callback(index - 1, len(ranked), list(output), retry_total, len(errors)):
                break
            try:
                candles, retries_used = fetch_ohlcv_retry(
                    exchange, symbol, timeframe, 150
                )
                retry_total += retries_used

                rows = detect_order_blocks(
                    candles,
                    price,
                    timeframe,
                    "BINANCE",
                    symbol
                )

                chart_candles = make_chart_data(candles)
                relationship = btc_relationship(candles, btc_candles)

                for row in rows:
                    row["chart_candles"] = chart_candles
                    row.update(relationship)

                output.extend(rows)
                time.sleep(0.15)

            except Exception as exc:
                errors.append(f"{symbol}: {str(exc)[:100]}")
                time.sleep(0.5)

            finally:
                if progress_callback:
                    progress_callback(index, len(ranked), list(output), retry_total, len(errors))

        return output, errors[:20], len(ranked)

    finally:
        try:
            exchange.close()
        except Exception:
            pass


def scan_ob_ema(limit, progress_callback=None):
    exchange = make_exchange()
    output = []
    errors = []

    try:
        ranked = get_ranked_symbols(exchange, limit)
        btc_symbol = find_btc_symbol(exchange)
        btc_candles, _ = fetch_ohlcv_retry(
            exchange, btc_symbol, "1h", 150
        )

        if progress_callback:
            progress_callback(0, len(ranked), [], 0, len(errors))

        retry_total = 0
        for index, (_, symbol, price) in enumerate(ranked, start=1):
            if progress_callback and not progress_callback(index - 1, len(ranked), list(output), retry_total, len(errors)):
                break
            try:
                candles, retries_used = fetch_ohlcv_retry(
                    exchange, symbol, "1h", 150
                )
                retry_total += retries_used

                closed = candles[:-1]
                ema21 = calculate_ema(closed, 21)

                if ema21 is None or ema21 <= 0:
                    continue

                ema_distance = (
                    abs(price - ema21) / ema21
                ) * 100

                if ema_distance > EMA_DISTANCE_PCT:
                    time.sleep(0.15)
                    continue

                ob_results = detect_order_blocks(
                    candles,
                    price,
                    "1h",
                    "BINANCE",
                    symbol
                )

                chart_candles = make_chart_data(candles)
                chart_ema21 = calculate_ema_series(closed, 21, 60)
                relationship = btc_relationship(candles, btc_candles)

                for result in ob_results:
                    result.update(relationship)
                    result["ema21"] = ema21
                    result["ema_distance_pct"] = round(
                        ema_distance, 4
                    )
                    result["chart_candles"] = chart_candles
                    result["chart_ema21"] = chart_ema21
                    output.append(result)

                time.sleep(0.15)

            except Exception as exc:
                errors.append(f"{symbol}: {str(exc)[:100]}")
                time.sleep(0.5)

            finally:
                if progress_callback:
                    progress_callback(index, len(ranked), list(output), retry_total, len(errors))

        return output, errors[:20], len(ranked)

    finally:
        try:
            exchange.close()
        except Exception:
            pass


@app.route("/api/test")
def test_binance_api():
    """Lightweight live check for Binance Spot and USD-M Futures connectivity."""
    import requests
    checks = {
        "Spot API": "https://api.binance.com/api/v3/time",
        "USDT Futures API": "https://fapi.binance.com/fapi/v1/time",
    }
    output = {}
    for name, url in checks.items():
        try:
            response = requests.get(url, timeout=12)
            output[name] = {
                "status": response.status_code,
                "accessible": response.status_code == 200,
                "response": response.text[:300],
            }
        except Exception as exc:
            output[name] = {"accessible": False, "error": str(exc)[:200]}
    return jsonify(output)


@app.route("/")
def index():
    return render_template("index.html")


def job_cancel_requested(job_id):
    with JOBS_LOCK:
        return bool(JOBS.get(job_id, {}).get("cancel_requested"))


@app.route("/api/scan/stop/<job_id>", methods=["POST"])
def stop_scan_job(job_id):
    with JOBS_LOCK:
        job = JOBS.get(job_id)
        if not job:
            return jsonify({"error": "Scan job not found"}), 404
        if job.get("status") == "running":
            job["cancel_requested"] = True
            job["status"] = "stopping"
    return jsonify({"status": "stopping"})


def update_job(job_id, **values):
    with JOBS_LOCK:
        if job_id in JOBS:
            JOBS[job_id].update(values)


def run_scan_job(job_id, scanner, cache_key, timeframe, limit):
    try:
        cache = EMA_CACHE if scanner == "ema" else CACHE

        if (
            cache["key"] == cache_key
            and time.time() - cache["time"] < 60
        ):
            data = dict(cache["data"])
            data["cached"] = True

            update_job(
                job_id,
                status="completed",
                scanned=data.get("scanned", {}).get("BINANCE", 0),
                total=data.get("scanned", {}).get("BINANCE", 0),
                percent=100,
                eta_seconds=0,
                data=data
            )
            return

        def progress(done, total, partial_results=None, retry_count=0, error_count=0):
            percent = int((done / total) * 100) if total else 0
            with JOBS_LOCK:
                started = JOBS.get(job_id, {}).get("started_at", time.time())
            elapsed = max(0.0, time.time() - started)
            remaining = int((elapsed / done) * (total - done)) if done > 0 and total else None
            update_job(
                job_id, scanned=done, total=total, percent=percent,
                eta_seconds=remaining, results_partial=partial_results or [],
                retry_count=retry_count, error_count=error_count
            )
            return not job_cancel_requested(job_id)

        if scanner == "ema":
            results, errors, count = scan_ob_ema(limit, progress)
            results.sort(
                key=lambda x: x["distance_pct"] + x["ema_distance_pct"]
            )

            data = {
                "results": results,
                "timeframe": "1h",
                "scanned": {"BINANCE": count},
                "total": len(results),
                "ema_period": 21,
                "ema_max_distance_pct": EMA_DISTANCE_PCT,
                "ob_max_distance_pct": 1.0,
                "updated": datetime.now(timezone.utc).strftime(
                    "%Y-%m-%d %H:%M:%S UTC"
                ),
                "errors": ["BINANCE: " + error for error in errors],
                "cached": False,
            }

            EMA_CACHE.update({
                "key": cache_key,
                "time": time.time(),
                "data": data
            })

        else:
            results, errors, count = scan_binance(
                timeframe, limit, progress
            )
            results.sort(key=lambda x: x["distance_pct"])

            data = {
                "results": results,
                "timeframe": timeframe,
                "scanned": {"BINANCE": count},
                "total": len(results),
                "updated": datetime.now(timezone.utc).strftime(
                    "%Y-%m-%d %H:%M:%S UTC"
                ),
                "errors": ["BINANCE: " + error for error in errors],
                "cached": False,
            }

            CACHE.update({
                "key": cache_key,
                "time": time.time(),
                "data": data
            })

        if job_cancel_requested(job_id):
            data["results"] = data.get("results", [])
            update_job(job_id, status="cancelled", percent=100, eta_seconds=0,
                       data=data, results_partial=data["results"])
            return

        count = int(data.get("scanned", {}).get("BINANCE", 0))
        with JOBS_LOCK:
            data["retry_count"] = JOBS.get(job_id, {}).get("retry_count", 0)
            data["failed_count"] = JOBS.get(job_id, {}).get("error_count", 0)

        update_job(
            job_id,
            status="completed",
            scanned=count,
            total=count,
            percent=100,
            eta_seconds=0,
            data=data
        )

    except Exception as exc:
        update_job(
            job_id,
            status="error",
            error=str(exc)[:200],
            eta_seconds=None
        )


@app.route("/api/scan/start")
def start_scan():
    timeframe = request.args.get("timeframe", "1h")

    if timeframe not in TIMEFRAMES:
        return jsonify({"error": "Choose 15m, 1h or 4h"}), 400

    try:
        limit = max(5, min(1000, int(request.args.get("limit", "25"))))
    except ValueError:
        limit = 25

    return start_job("main", f"{timeframe}:{limit}", timeframe, limit)


@app.route("/api/ob-ema-scan/start")
def start_ema_scan():
    try:
        limit = max(5, min(1000, int(request.args.get("limit", "25"))))
    except ValueError:
        limit = 25

    return start_job("ema", str(limit), "1h", limit)


def start_job(scanner, cache_key, timeframe, limit):
    job_id = uuid.uuid4().hex

    with JOBS_LOCK:
        JOBS[job_id] = {
            "status": "running",
            "scanned": 0,
            "total": 0,
            "percent": 0,
            "eta_seconds": None,
            "started_at": time.time(),
            "data": None
        }

    thread = threading.Thread(
        target=run_scan_job,
        args=(job_id, scanner, cache_key, timeframe, limit),
        daemon=True
    )
    thread.start()

    return jsonify({"job_id": job_id})


@app.route("/api/scan/status/<job_id>")
def scan_status(job_id):
    with JOBS_LOCK:
        job = JOBS.get(job_id)

        if not job:
            return jsonify({"error": "Scan job not found"}), 404

        result = {
            k: v for k, v in job.items()
            if k not in ("started_at",)
        }

    return jsonify(result)


@app.route("/api/scan")
def scan():
    timeframe = request.args.get("timeframe", "1h")

    if timeframe not in TIMEFRAMES:
        return jsonify({"error": "Choose 15m, 1h or 4h"}), 400

    try:
        limit = max(
            5,
            min(1000, int(request.args.get("limit", "25")))
        )
    except ValueError:
        limit = 25

    cache_key = f"{timeframe}:{limit}"

    if (
        CACHE["key"] == cache_key
        and time.time() - CACHE["time"] < 60
    ):
        data = dict(CACHE["data"])
        data["cached"] = True
        return jsonify(data)

    try:
        results, errors, count = scan_binance(timeframe, limit)
        results.sort(key=lambda x: x["distance_pct"])

        data = {
            "results": results,
            "timeframe": timeframe,
            "scanned": {"BINANCE": count},
            "total": len(results),
            "updated": datetime.now(timezone.utc).strftime(
                "%Y-%m-%d %H:%M:%S UTC"
            ),
            "errors": ["BINANCE: " + error for error in errors],
            "cached": False,
        }

    except Exception as exc:
        data = {
            "results": [],
            "timeframe": timeframe,
            "scanned": {"BINANCE": 0},
            "total": 0,
            "updated": datetime.now(timezone.utc).strftime(
                "%Y-%m-%d %H:%M:%S UTC"
            ),
            "errors": ["BINANCE connection: " + str(exc)[:180]],
            "cached": False,
        }

    CACHE.update({
        "key": cache_key,
        "time": time.time(),
        "data": data,
    })

    return jsonify(data)


@app.route("/api/ob-ema-scan")
def ob_ema_scan():
    try:
        limit = max(
            5,
            min(1000, int(request.args.get("limit", "25")))
        )
    except ValueError:
        limit = 25

    cache_key = str(limit)

    if (
        EMA_CACHE["key"] == cache_key
        and time.time() - EMA_CACHE["time"] < 60
    ):
        data = dict(EMA_CACHE["data"])
        data["cached"] = True
        return jsonify(data)

    try:
        results, errors, count = scan_ob_ema(limit)

        results.sort(
            key=lambda x: (
                x["distance_pct"] + x["ema_distance_pct"]
            )
        )

        data = {
            "results": results,
            "timeframe": "1h",
            "scanned": {"BINANCE": count},
            "total": len(results),
            "ema_period": 21,
            "ema_max_distance_pct": EMA_DISTANCE_PCT,
            "ob_max_distance_pct": 1.0,
            "updated": datetime.now(timezone.utc).strftime(
                "%Y-%m-%d %H:%M:%S UTC"
            ),
            "errors": ["BINANCE: " + error for error in errors],
            "cached": False,
        }

    except Exception as exc:
        data = {
            "results": [],
            "timeframe": "1h",
            "scanned": {"BINANCE": 0},
            "total": 0,
            "updated": datetime.now(timezone.utc).strftime(
                "%Y-%m-%d %H:%M:%S UTC"
            ),
            "errors": ["BINANCE connection: " + str(exc)[:180]],
            "cached": False,
        }

    EMA_CACHE.update({
        "key": cache_key,
        "time": time.time(),
        "data": data,
    })

    return jsonify(data)


# ---------------------------------------------------------
# MARKET OVERVIEW
# ---------------------------------------------------------

def get_market_overview_symbols(exchange):
    markets = exchange.load_markets()
    symbols = []

    for symbol, market in markets.items():
        if (
            market.get("active") is not False
            and market.get("swap") is True
            and market.get("linear") is True
            and market.get("quote") == "USDT"
            and market.get("settle") == "USDT"
        ):
            symbols.append(symbol)

    return symbols


def calculate_market_overview(timeframe):
    """Scan market breadth with bounded retries for temporary BINANCE failures."""
    exchange = make_exchange()

    try:
        # Use the same strict USDT-linear perpetual filter as the other scanners.
        symbols = get_usdt_perps(exchange)
        tickers = exchange.fetch_tickers()

        rising = falling = unchanged = scanned = errors = retry_count = 0
        error_messages = []

        for symbol in symbols:
            try:
                ticker = tickers.get(symbol) or {}
                last = ticker.get("last")

                if last is None or float(last) <= 0:
                    raise ValueError("No valid last price in ticker")

                last = float(last)
                if timeframe == "24h":
                    change = ticker.get("percentage")
                    if change is None:
                        raise ValueError("24h percentage unavailable")
                    change = float(change)
                else:
                    # Retry transient 510/rate-limit and network errors.
                    candles, retries = fetch_ohlcv_retry(
                        exchange, symbol, timeframe, 2, attempts=3
                    )
                    retry_count += retries
                    if not candles:
                        raise ValueError("No OHLCV candles returned")
                    candle_open = float(candles[-1][1])
                    if candle_open <= 0:
                        raise ValueError("Invalid candle open")
                    change = ((last - candle_open) / candle_open) * 100

                scanned += 1
                if change > 0.000001:
                    rising += 1
                elif change < -0.000001:
                    falling += 1
                else:
                    unchanged += 1

                # Small spacing between symbols helps avoid bursts at BINANCE.
                if timeframe != "24h":
                    time.sleep(0.08)

            except Exception as exc:
                errors += 1
                if len(error_messages) < 25:
                    error_messages.append(f"{symbol}: {str(exc)[:120]}")
                # Keep a small pause after a final failure before next symbol.
                if timeframe != "24h":
                    time.sleep(0.15)

        if rising > falling:
            condition = "Bullish"
        elif falling > rising:
            condition = "Bearish"
        else:
            condition = "Neutral"

        def percentage(value):
            return round((value / scanned) * 100, 2) if scanned else 0

        return {
            "status": "completed",
            "timeframe": timeframe,
            "condition": condition,
            "total_pairs": len(symbols),
            "scanned": scanned,
            "errors": errors,
            "retry_count": retry_count,
            "error_details": error_messages,
            "rising": rising,
            "falling": falling,
            "unchanged": unchanged,
            "rising_pct": percentage(rising),
            "falling_pct": percentage(falling),
            "unchanged_pct": percentage(unchanged),
            "updated": datetime.now(timezone.utc).strftime(
                "%Y-%m-%d %H:%M:%S UTC"
            ),
        }

    finally:
        try:
            exchange.close()
        except Exception:
            pass


def run_market_overview(timeframe):
    try:
        data = calculate_market_overview(timeframe)

        with MARKET_OVERVIEW_LOCK:
            MARKET_OVERVIEW_CACHE[timeframe] = {
                "time": time.time(),
                "data": data
            }

    except Exception as exc:
        with MARKET_OVERVIEW_LOCK:
            MARKET_OVERVIEW_CACHE[timeframe] = {
                "time": time.time(),
                "data": {
                    "status": "error",
                    "timeframe": timeframe,
                    "error": str(exc)[:200]
                }
            }

    finally:
        with MARKET_OVERVIEW_LOCK:
            MARKET_OVERVIEW_RUNNING.discard(timeframe)


@app.route("/api/market-overview")
def market_overview():
    timeframe = request.args.get("timeframe", "1h")

    if timeframe not in MARKET_TIMEFRAMES:
        return jsonify({
            "error": "Choose 15m, 1h, 4h or 24h"
        }), 400

    now = time.time()

    with MARKET_OVERVIEW_LOCK:
        cached = MARKET_OVERVIEW_CACHE.get(timeframe)

        if (
            cached
            and cached["data"].get("status") == "completed"
            and now - cached["time"] < MARKET_REFRESH_SECONDS
        ):
            result = dict(cached["data"])
            result["cached"] = True
            return jsonify(result)

        already_running = timeframe in MARKET_OVERVIEW_RUNNING

        if not already_running:
            MARKET_OVERVIEW_RUNNING.add(timeframe)

            thread = threading.Thread(
                target=run_market_overview,
                args=(timeframe,),
                daemon=True
            )
            thread.start()

        if cached and cached["data"].get("status") == "completed":
            result = dict(cached["data"])
            result["status"] = "refreshing"
            result["cached"] = True
            return jsonify(result)

    return jsonify({
        "status": "scanning",
        "timeframe": timeframe,
        "message": "Market scan started"
    })


# ---------------------------------------------------------
# QUANT ANALYSIS
# ---------------------------------------------------------

QUANT_JOBS = {}
QUANT_JOBS_LOCK = threading.Lock()
QUANT_BTC_CACHE = {"time": 0, "data": None}
QUANT_BTC_CACHE_SECONDS = 60

QUANT_TIMEFRAMES = ["15m", "1h", "4h"]


def quant_ema(values, period):
    if len(values) < period:
        return None

    ema = sum(values[:period]) / period
    multiplier = 2 / (period + 1)

    for value in values[period:]:
        ema = (value * multiplier) + (ema * (1 - multiplier))

    return ema


def quant_rsi(values, period=14):
    if len(values) < period + 1:
        return None

    gains = []
    losses = []

    for i in range(1, len(values)):
        change = values[i] - values[i - 1]
        gains.append(max(change, 0))
        losses.append(max(-change, 0))

    average_gain = sum(gains[:period]) / period
    average_loss = sum(losses[:period]) / period

    for i in range(period, len(gains)):
        average_gain = (
            (average_gain * (period - 1)) + gains[i]
        ) / period

        average_loss = (
            (average_loss * (period - 1)) + losses[i]
        ) / period

    if average_loss == 0:
        return 100.0

    rs = average_gain / average_loss
    return 100 - (100 / (1 + rs))


def quant_macd(values):
    if len(values) < 35:
        return None, None, None

    fast = []
    slow = []

    ema_fast = sum(values[:12]) / 12
    ema_slow = sum(values[:26]) / 26

    multiplier_fast = 2 / 13
    multiplier_slow = 2 / 27

    for i, value in enumerate(values):
        if i >= 12:
            ema_fast = (
                value * multiplier_fast
                + ema_fast * (1 - multiplier_fast)
            )

        if i >= 26:
            ema_slow = (
                value * multiplier_slow
                + ema_slow * (1 - multiplier_slow)
            )

        if i >= 25:
            fast.append(ema_fast)
            slow.append(ema_slow)

    macd_values = [
        fast[i] - slow[i]
        for i in range(min(len(fast), len(slow)))
    ]

    if len(macd_values) < 9:
        return None, None, None

    signal = quant_ema(macd_values, 9)
    macd_line = macd_values[-1]

    if signal is None:
        return None, None, None

    return macd_line, signal, macd_line - signal


def quant_analyse_candles(candles):
    # Exclude the currently forming candle.
    closed = candles[:-1]

    # EMA 200 needs at least 200 completed candles.
    if len(closed) < 200:
        raise ValueError(
            f"Not enough completed candles: received {len(closed)}, need 200"
        )

    closes = [float(c[4]) for c in closed]
    highs = [float(c[2]) for c in closed]
    lows = [float(c[3]) for c in closed]
    volumes = [float(c[5]) for c in closed]

    price = closes[-1]

    ema21 = quant_ema(closes, 21)
    ema50 = quant_ema(closes, 50)
    ema200 = quant_ema(closes, 200)

    rsi = quant_rsi(closes, 14)
    macd, signal, histogram = quant_macd(closes)

    atr_values = calculate_atr(closed, 14)
    atr = atr_values[-1]

    average_volume = (
        sum(volumes[-21:-1]) / 20
        if len(volumes) >= 21 else None
    )

    volume_ratio = (
        volumes[-1] / average_volume
        if average_volume and average_volume > 0 else None
    )

    atr_pct = (
        (atr / price) * 100
        if atr is not None and price > 0 else None
    )

    bullish_score = 0
    bearish_score = 0

    # EMA alignment: maximum 40 points.
    if price > ema21:
        bullish_score += 10
    else:
        bearish_score += 10

    if ema21 > ema50:
        bullish_score += 15
    else:
        bearish_score += 15

    if ema50 > ema200:
        bullish_score += 15
    else:
        bearish_score += 15

    # RSI: maximum 20 points.
    if rsi is not None:
        if 55 <= rsi <= 70:
            bullish_score += 20
        elif 50 <= rsi < 55:
            bullish_score += 10
        elif 30 <= rsi < 45:
            bearish_score += 20
        elif 45 <= rsi < 50:
            bearish_score += 10

    # MACD: maximum 20 points.
    if histogram is not None:
        if histogram > 0 and macd > signal:
            bullish_score += 20
        elif histogram < 0 and macd < signal:
            bearish_score += 20

    # Volume confirmation: maximum 20 points.
    if volume_ratio is not None and volume_ratio >= 1.2:
        if closes[-1] > closed[-1][1]:
            bullish_score += 20
        elif closes[-1] < closed[-1][1]:
            bearish_score += 20
    elif volume_ratio is not None and volume_ratio >= 1:
        if closes[-1] > closed[-1][1]:
            bullish_score += 10
        elif closes[-1] < closed[-1][1]:
            bearish_score += 10

    bullish_score = min(100, bullish_score)
    bearish_score = min(100, bearish_score)

    if bullish_score >= 65 and bullish_score > bearish_score:
        trend = "Bullish"
    elif bearish_score >= 65 and bearish_score > bullish_score:
        trend = "Bearish"
    else:
        trend = "Neutral"

    support = min(lows[-20:])
    resistance = max(highs[-20:])

    # ATR-based reference levels, not guaranteed entries.
    long_entry = price
    long_stop = price - (atr * 1.5) if atr else None
    long_target = price + (atr * 2) if atr else None

    short_entry = price
    short_stop = price + (atr * 1.5) if atr else None
    short_target = price - (atr * 2) if atr else None

    return {
        "price": price,
        "ema21": ema21,
        "ema50": ema50,
        "ema200": ema200,
        "rsi": rsi,
        "macd": macd,
        "macd_signal": signal,
        "macd_histogram": histogram,
        "atr": atr,
        "atr_pct": atr_pct,
        "volume": volumes[-1],
        "average_volume": average_volume,
        "volume_ratio": volume_ratio,
        "bullish_score": bullish_score,
        "bearish_score": bearish_score,
        "trend": trend,
        "support": support,
        "resistance": resistance,
        "long_entry": long_entry,
        "long_stop": long_stop,
        "long_target": long_target,
        "short_entry": short_entry,
        "short_stop": short_stop,
        "short_target": short_target,
        "updated": datetime.now(timezone.utc).strftime(
            "%Y-%m-%d %H:%M:%S UTC"
        )
    }


# ---------------------------------------------------------
# BTC SYMBOL AND BTC QUANT ANALYSIS
# ---------------------------------------------------------

def find_btc_symbol(exchange):
    markets = exchange.load_markets()

    preferred = [
        "BTC/USDT:USDT",
        "BTC/USDT"
    ]

    for symbol in preferred:
        market = markets.get(symbol)

        if (
            market
            and market.get("swap") is True
            and market.get("quote") == "USDT"
            and market.get("settle") == "USDT"
        ):
            return symbol

    for symbol, market in markets.items():
        if (
            market.get("base") == "BTC"
            and market.get("quote") == "USDT"
            and market.get("swap") is True
            and market.get("linear") is True
            and market.get("settle") == "USDT"
            and market.get("active") is not False
        ):
            return symbol

    raise ValueError("BTC USDT perpetual market not found on BINANCE")


@app.route("/api/quant/btc")
def quant_btc():
    now = time.time()

    if (
        QUANT_BTC_CACHE["data"]
        and now - QUANT_BTC_CACHE["time"] < QUANT_BTC_CACHE_SECONDS
    ):
        result = dict(QUANT_BTC_CACHE["data"])
        result["cached"] = True
        return jsonify(result)

    exchange = make_exchange()

    try:
        symbol = find_btc_symbol(exchange)

        analysis = {}
        timeframe_errors = {}

        for timeframe in QUANT_TIMEFRAMES:
            try:
                candles = exchange.fetch_ohlcv(
                    symbol,
                    timeframe=timeframe,
                    limit=300
                )

                if not candles:
                    raise ValueError("BINANCE returned no candles")

                analysis[timeframe] = quant_analyse_candles(candles)

            except Exception as exc:
                timeframe_errors[timeframe] = str(exc)[:180]

            time.sleep(0.2)

        if not analysis:
            return jsonify({
                "status": "error",
                "symbol": symbol,
                "error": "BTC candle analysis failed",
                "timeframe_errors": timeframe_errors
            }), 500

        result = {
            "status": "completed",
            "symbol": symbol,
            "analysis": analysis,
            "timeframe_errors": timeframe_errors,
            "updated": datetime.now(timezone.utc).strftime(
                "%Y-%m-%d %H:%M:%S UTC"
            ),
            "cached": False
        }

        QUANT_BTC_CACHE.update({
            "time": time.time(),
            "data": result
        })

        return jsonify(result)

    except Exception as exc:
        return jsonify({
            "status": "error",
            "error": str(exc)[:200]
        }), 500

    finally:
        try:
            exchange.close()
        except Exception:
            pass


# ---------------------------------------------------------
# QUANT ALTCOIN SCANNER
# ---------------------------------------------------------

def quant_cancel_requested(job_id):
    with QUANT_JOBS_LOCK:
        return bool(QUANT_JOBS.get(job_id, {}).get("cancel_requested"))


@app.route("/api/quant/stop/<job_id>", methods=["POST"])
def stop_quant_job(job_id):
    with QUANT_JOBS_LOCK:
        job = QUANT_JOBS.get(job_id)
        if not job:
            return jsonify({"error": "Quant scan job not found"}), 404
        if job.get("status") == "running":
            job["cancel_requested"] = True
            job["status"] = "stopping"
    return jsonify({"status": "stopping"})


def update_quant_job(job_id, **values):
    with QUANT_JOBS_LOCK:
        if job_id in QUANT_JOBS:
            QUANT_JOBS[job_id].update(values)


def run_quant_alt_scan(job_id, timeframe, limit):
    exchange = make_exchange()

    try:
        ranked = get_ranked_symbols(exchange, limit)

        if not ranked:
            raise ValueError("No BINANCE USDT perpetual pairs found")

        btc_symbol = find_btc_symbol(exchange)

        btc_candles = exchange.fetch_ohlcv(
            btc_symbol,
            timeframe=timeframe,
            limit=300
        )

        btc_analysis = quant_analyse_candles(btc_candles)
        btc_trend = btc_analysis["trend"]

        bullish = []
        bearish = []
        errors = []

        total = len(ranked)

        update_quant_job(
            job_id,
            total=total,
            scanned=0,
            percent=0
        )

        for index, (_, symbol, ticker_price) in enumerate(ranked, start=1):
            if quant_cancel_requested(job_id):
                update_quant_job(job_id, status="cancelled", eta_seconds=0,
                                 data={"bullish": bullish, "bearish": bearish,
                                       "scanned": index - 1})
                return
            try:
                candles, _retries_used = fetch_ohlcv_retry(
                    exchange, symbol, timeframe, 230
                )

                result = quant_analyse_candles(candles)

                price = float(ticker_price)

                result["price"] = price

                if result["atr"]:
                    result["long_entry"] = price
                    result["long_stop"] = price - (
                        result["atr"] * 1.5
                    )
                    result["long_target"] = price + (
                        result["atr"] * 2
                    )
                    result["short_entry"] = price
                    result["short_stop"] = price + (
                        result["atr"] * 1.5
                    )
                    result["short_target"] = price - (
                        result["atr"] * 2
                    )

                result["symbol"] = symbol
                result["timeframe"] = timeframe
                result["btc_trend"] = btc_trend
                result.update(btc_relationship(candles, btc_candles))

                if result["trend"] == "Bullish":
                    result["btc_alignment"] = (
                        "Aligned" if btc_trend == "Bullish"
                        else "Against" if btc_trend == "Bearish"
                        else "Neutral BTC"
                    )
                elif result["trend"] == "Bearish":
                    result["btc_alignment"] = (
                        "Aligned" if btc_trend == "Bearish"
                        else "Against" if btc_trend == "Bullish"
                        else "Neutral BTC"
                    )
                else:
                    result["btc_alignment"] = "Neutral"

                if (
                    result["bullish_score"] >= 50
                    and result["bullish_score"] > result["bearish_score"]
                ):
                    bullish.append(result)

                if (
                    result["bearish_score"] >= 50
                    and result["bearish_score"] > result["bullish_score"]
                ):
                    bearish.append(result)

                time.sleep(0.15)

            except Exception as exc:
                errors.append(f"{symbol}: {str(exc)[:90]}")
                time.sleep(0.3)

            finally:
                with QUANT_JOBS_LOCK:
                    started = QUANT_JOBS.get(
                        job_id, {}
                    ).get("started_at", time.time())

                elapsed = max(0, time.time() - started)

                eta = (
                    int((elapsed / index) * (total - index))
                    if index > 0 and total else 0
                )

                update_quant_job(
                    job_id,
                    scanned=index,
                    total=total,
                    percent=int(index / total * 100),
                    eta_seconds=eta
                )

        bullish.sort(
            key=lambda x: (
                x["bullish_score"],
                x["volume_ratio"] or 0
            ),
            reverse=True
        )

        bearish.sort(
            key=lambda x: (
                x["bearish_score"],
                x["volume_ratio"] or 0
            ),
            reverse=True
        )

        if quant_cancel_requested(job_id):
            update_quant_job(job_id, status="cancelled", eta_seconds=0,
                             data={"bullish": bullish[:30], "bearish": bearish[:30],
                                   "scanned": QUANT_JOBS.get(job_id, {}).get("scanned", 0)})
            return

        data = {
            "status": "completed",
            "timeframe": timeframe,
            "limit": limit,
            "scanned": total,
            "btc_trend": btc_trend,
            "bullish": bullish[:30],
            "bearish": bearish[:30],
            "bullish_count": len(bullish),
            "bearish_count": len(bearish),
            "errors": errors[:10],
            "updated": datetime.now(timezone.utc).strftime(
                "%Y-%m-%d %H:%M:%S UTC"
            )
        }

        update_quant_job(
            job_id,
            status="completed",
            percent=100,
            scanned=total,
            total=total,
            eta_seconds=0,
            data=data
        )

    except Exception as exc:
        update_quant_job(
            job_id,
            status="error",
            error=str(exc)[:200],
            eta_seconds=None
        )

    finally:
        try:
            exchange.close()
        except Exception:
            pass


@app.route("/api/quant/alts/start")
def start_quant_alt_scan():
    timeframe = request.args.get("timeframe", "1h")

    if timeframe not in QUANT_TIMEFRAMES:
        return jsonify({
            "error": "Choose 15m, 1h or 4h"
        }), 400

    try:
        limit = max(
            5,
            min(1000, int(request.args.get("limit", "25")))
        )
    except ValueError:
        limit = 25

    job_id = uuid.uuid4().hex

    with QUANT_JOBS_LOCK:
        QUANT_JOBS[job_id] = {
            "status": "running",
            "scanned": 0,
            "total": 0,
            "percent": 0,
            "eta_seconds": None,
            "started_at": time.time(),
            "data": None
        }

    thread = threading.Thread(
        target=run_quant_alt_scan,
        args=(job_id, timeframe, limit),
        daemon=True
    )
    thread.start()

    return jsonify({"job_id": job_id})


@app.route("/api/quant/status/<job_id>")
def quant_status(job_id):
    with QUANT_JOBS_LOCK:
        job = QUANT_JOBS.get(job_id)

        if not job:
            return jsonify({
                "error": "Quant scan job not found"
            }), 404

        result = {
            key: value
            for key, value in job.items()
            if key != "started_at"
        }

    return jsonify(result)




# ---------------------------------------------------------
# ADVANCED PATTERN RECOGNITION (1H / 4H / 1D)
# Heuristic, explainable pattern engine inspired by common
# technical-analysis workflows. Not a proprietary altFINS clone.
# ---------------------------------------------------------

PATTERN_TIMEFRAMES = ["1h", "4h", "1d"]
PATTERN_NAMES = [
    "Head & Shoulders", "Inverse Head & Shoulders",
    "Double Top", "Double Bottom", "Triple Top", "Triple Bottom",
    "Ascending Triangle", "Descending Triangle", "Symmetrical Triangle",
    "Rising Wedge", "Falling Wedge", "Channel Up", "Channel Down",
    "Bull Flag", "Bear Flag", "Bull Pennant", "Bear Pennant",
    "Bullish Rectangle", "Bearish Rectangle", "Cup & Handle",
    "Inverse Cup & Handle", "Broadening Top", "Broadening Bottom",
    "Horizontal Resistance", "Horizontal Support", "Rounding Bottom"
]


def _pivot_points(candles, kind, left=3, right=3):
    values = [float(c[2] if kind == "high" else c[3]) for c in candles]
    out = []
    for i in range(left, len(values) - right):
        window = values[i-left:i+right+1]
        value = values[i]
        if kind == "high" and value == max(window) and window.count(value) == 1:
            out.append((i, value))
        elif kind == "low" and value == min(window) and window.count(value) == 1:
            out.append((i, value))
    return out


def _pct_diff(a, b):
    base = (abs(a) + abs(b)) / 2
    return abs(a-b) / base * 100 if base else 999


def _fit_pivot_line(points):
    """Return slope, intercept and R-squared for (bar_index, price) pivots."""
    if len(points) < 2:
        return 0.0, 0.0, 0.0
    xs = [float(p[0]) for p in points]
    ys = [float(p[1]) for p in points]
    xm, ym = sum(xs)/len(xs), sum(ys)/len(ys)
    denom = sum((x-xm)**2 for x in xs)
    if denom <= 0:
        return 0.0, ym, 0.0
    slope = sum((x-xm)*(y-ym) for x, y in zip(xs, ys)) / denom
    intercept = ym - slope*xm
    ss_tot = sum((y-ym)**2 for y in ys)
    ss_res = sum((y-(slope*x+intercept))**2 for x, y in zip(xs, ys))
    r2 = max(0.0, min(1.0, 1-ss_res/ss_tot)) if ss_tot else 1.0
    return slope, intercept, r2


def detect_chart_patterns(candles, current_price):
    """Detect explainable chart formations from completed OHLC candles.

    Scores are geometric/volume/trend quality scores, not probabilities or
    claimed historical win rates. Only the most recent valid structure for
    each pattern family is returned.
    """
    closed = candles[:-1] if len(candles) > 1 else candles
    if len(closed) < 65:
        return []
    highs = _pivot_points(closed, "high", 3, 3)
    lows = _pivot_points(closed, "low", 3, 3)
    if len(highs) < 3 or len(lows) < 3:
        return []

    close = float(closed[-1][4])
    recent_highs, recent_lows = highs[-6:], lows[-6:]
    results = []
    chart_start = max(0, len(closed) - 90)

    def add(name, direction, status, levels, score, detail, points=None, height=None):
        if not name or score < 62:
            return
        clean_levels = {k: round(float(v), 12) for k, v in levels.items()
                        if isinstance(v, (int, float)) and math.isfinite(float(v))}
        segments = []
        for a, b, label, color in (points or []):
            ax, ay = a; bx, by = b
            segments.append({
                "x1": max(0, int(ax)-chart_start), "y1": round(float(ay), 12),
                "x2": max(0, int(bx)-chart_start), "y2": round(float(by), 12),
                "label": label, "color": color
            })
        stage = {"Forming":"Emerging", "Approaching":"Approaching",
                 "Confirmed":"Breakout", "Broken":"Invalidated"}.get(status, "Emerging")
        if direction == "Bullish":
            boundary = clean_levels.get("neckline") or clean_levels.get("resistance") or clean_levels.get("support")
        elif direction == "Bearish":
            boundary = clean_levels.get("neckline") or clean_levels.get("support") or clean_levels.get("resistance")
        else:
            boundary = None
        target = None
        if height and boundary:
            target = boundary + abs(height) if direction == "Bullish" else boundary - abs(height)
        elif "support" in clean_levels and "resistance" in clean_levels:
            h = clean_levels["resistance"] - clean_levels["support"]
            target = (clean_levels["resistance"] + h if direction == "Bullish"
                      else clean_levels["support"] - h) if direction != "Neutral" else None
        invalidation = clean_levels.get("support") if direction == "Bullish" else clean_levels.get("resistance")
        if direction == "Neutral":
            invalidation = None
        vols = [float(c[5]) for c in closed[-25:] if len(c) > 5 and float(c[5]) >= 0]
        recent_vol = sum(vols[-5:]) / max(1, len(vols[-5:])) if vols else 0.0
        prior_vols = vols[:-5]
        baseline_vol = sum(prior_vols) / max(1, len(prior_vols)) if prior_vols else 0.0
        volume_ratio = recent_vol / baseline_vol if baseline_vol > 0 else 0.0
        closes = [float(c[4]) for c in closed]
        sma20 = sum(closes[-20:]) / min(20, len(closes))
        sma50 = sum(closes[-50:]) / min(50, len(closes))
        trend_context = "Uptrend" if sma20 > sma50 * 1.002 else "Downtrend" if sma20 < sma50 * .998 else "Sideways"
        volume_bonus = min(5.0, max(0.0, (volume_ratio - 1.0) * 3.0)) if status == "Confirmed" else 0.0
        structure_indices = []
        for segment in (points or []):
            try:
                structure_indices.extend([int(segment[0][0]), int(segment[1][0])])
            except Exception:
                pass
        if not structure_indices:
            structure_indices = [p[0] for p in (recent_highs[-3:] + recent_lows[-3:])]
        pattern_age_bars = max(0, len(closed) - 1 - max(structure_indices))
        results.append({
            "pattern": name, "direction": direction, "status": status,
            "stage": stage, "pattern_age_bars": pattern_age_bars, "levels": clean_levels,
            "confidence": int(max(62, min(96, round(score + volume_bonus)))),
            "detail": detail, "segments": segments,
            "volume_ratio": round(volume_ratio, 2), "volume_confirmation": bool(volume_ratio >= 1.3),
            "trend_context": trend_context,
            "target_price": round(float(target), 12) if target else None,
            "invalidation": round(float(invalidation), 12) if invalidation else None,
            "target_method": "Measured-move estimate; not a forecast" if target else None
        })

    def breakout_status(direction, boundary, support=None, resistance=None):
        # A confirmed breakout requires a completed candle close beyond the level.
        if direction == "Bullish":
            if close > boundary * 1.002: return "Confirmed"
            if close >= boundary * 0.99: return "Approaching"
            if support and close < support * 0.985: return "Broken"
        elif direction == "Bearish":
            if close < boundary * 0.998: return "Confirmed"
            if close <= boundary * 1.01: return "Approaching"
            if resistance and close > resistance * 1.015: return "Broken"
        return "Forming"

    # 1-4: classic head-and-shoulders and inverse structures.
    if len(recent_highs) >= 3:
        a, head, b = recent_highs[-3:]
        neck_a = [p for p in lows if a[0] < p[0] < head[0]]
        neck_b = [p for p in lows if head[0] < p[0] < b[0]]
        symmetry = abs((head[0]-a[0]) - (b[0]-head[0])) / max(1, b[0]-a[0])
        shoulder = _pct_diff(a[1], b[1])
        if neck_a and neck_b and head[1] > max(a[1], b[1])*1.012 and shoulder <= 5 and symmetry <= .55:
            n1, n2 = neck_a[-1], neck_b[0]
            neck = (n1[1]+n2[1])/2
            score = 70 + max(0, 5-shoulder)*2 + max(0, .55-symmetry)*10
            add("Head & Shoulders", "Bearish", breakout_status("Bearish", neck),
                {"neckline":neck,"head":head[1],"left_shoulder":a[1],"right_shoulder":b[1]}, score,
                "Three swing highs; the middle peak is higher and shoulders are reasonably balanced",
                [((a[0],a[1]),(head[0],head[1]),"Left shoulder to head","#8eb8ff"),
                 ((head[0],head[1]),(b[0],b[1]),"Head to right shoulder","#8eb8ff"),
                 ((n1[0],n1[1]),(n2[0],n2[1]),"Neckline","#f5c451")], abs(head[1]-neck))
    if len(recent_lows) >= 3:
        a, head, b = recent_lows[-3:]
        neck_a = [p for p in highs if a[0] < p[0] < head[0]]
        neck_b = [p for p in highs if head[0] < p[0] < b[0]]
        symmetry = abs((head[0]-a[0]) - (b[0]-head[0])) / max(1, b[0]-a[0])
        shoulder = _pct_diff(a[1], b[1])
        if neck_a and neck_b and head[1] < min(a[1], b[1])*.988 and shoulder <= 5 and symmetry <= .55:
            n1, n2 = neck_a[-1], neck_b[0]
            neck = (n1[1]+n2[1])/2
            score = 70 + max(0, 5-shoulder)*2 + max(0, .55-symmetry)*10
            add("Inverse Head & Shoulders", "Bullish", breakout_status("Bullish", neck),
                {"neckline":neck,"head":head[1],"left_shoulder":a[1],"right_shoulder":b[1]}, score,
                "Three swing lows; the middle trough is lower and shoulders are reasonably balanced",
                [((a[0],a[1]),(head[0],head[1]),"Left shoulder to head","#8eb8ff"),
                 ((head[0],head[1]),(b[0],b[1]),"Head to right shoulder","#8eb8ff"),
                 ((n1[0],n1[1]),(n2[0],n2[1]),"Neckline","#f5c451")], abs(neck-head[1]))

    # 5-8: double/triple tops and bottoms with separated reaction swings.
    for kind, pivots, opposite, is_top in (
        ("Top", highs, lows, True), ("Bottom", lows, highs, False)):
        candidates = pivots[-3:]
        for count in (2, 3):
            if len(candidates) < count: continue
            group = candidates[-count:]
            prices = [p[1] for p in group]
            tolerance = max(_pct_diff(min(prices), max(prices)), 0)
            gaps = [group[i+1][0]-group[i][0] for i in range(len(group)-1)]
            between = [p for p in opposite if group[0][0] < p[0] < group[-1][0]]
            if min(gaps) < 5 or tolerance > (2.2 if count == 2 else 2.8) or not between:
                continue
            level = (sum(prices)/len(prices))
            reaction = min(between, key=lambda p:p[1]) if is_top else max(between, key=lambda p:p[1])
            direction = "Bearish" if is_top else "Bullish"
            name = ("Triple " if count == 3 else "Double ") + kind
            status = breakout_status(direction, reaction[1])
            score = 73 + (2.8-tolerance)*4 + (4 if count == 3 else 0)
            points = [((group[i][0],group[i][1]),(group[i+1][0],group[i+1][1]),"Repeated test","#ff647c" if is_top else "#21d6a0") for i in range(count-1)]
            add(name, direction, status,
                {"resistance" if is_top else "support":level,"neckline":reaction[1]}, score,
                f"{count} similar swing {'highs' if is_top else 'lows'} with a clear reaction between tests",
                points, abs(level-reaction[1]))

    # 9-19: classify triangles, wedges, channels, rectangles and broadening ranges.
    hs, ls = recent_highs[-4:], recent_lows[-4:]
    if len(hs) >= 3 and len(ls) >= 3:
        mh, bh, rh = _fit_pivot_line(hs)
        ml, bl, rl = _fit_pivot_line(ls)
        start_x, end_x = min(hs[0][0],ls[0][0]), max(hs[-1][0],ls[-1][0])
        upper_start, upper_end = mh*start_x+bh, mh*end_x+bh
        lower_start, lower_end = ml*start_x+bl, ml*end_x+bl
        width_start, width_end = upper_start-lower_start, upper_end-lower_end
        if width_start > 0 and width_end > 0:
            convergence = width_end/width_start
            slope_gap = abs(mh-ml)/max(1e-12, (abs(mh)+abs(ml))/2)
            h_pct = (upper_end-upper_start)/max(1e-12,abs(upper_start))*100
            l_pct = (lower_end-lower_start)/max(1e-12,abs(lower_start))*100
            upper_flat = abs(h_pct) <= 1.4
            lower_flat = abs(l_pct) <= 1.4
            upper_slope = mh / max(1e-12,abs(sum(p[1] for p in hs)/len(hs))) * 100
            lower_slope = ml / max(1e-12,abs(sum(p[1] for p in ls)/len(ls))) * 100
            trend_quality = (rh+rl)*50
            upper_now, lower_now = upper_end, lower_end
            pnts = [((hs[0][0],hs[0][1]),(hs[-1][0],hs[-1][1]),"Upper boundary","#ff647c"),
                    ((ls[0][0],ls[0][1]),(ls[-1][0],ls[-1][1]),"Lower boundary","#21d6a0")]
            if convergence < .82 and upper_flat and l_pct > 1.2:
                add("Ascending Triangle", "Bullish", breakout_status("Bullish", upper_now, lower_now),
                    {"resistance":upper_now,"support":lower_now}, 68+trend_quality*.20,
                    "Flat resistance with rising support; boundaries are narrowing", pnts, upper_now-lower_now)
            elif convergence < .82 and lower_flat and h_pct < -1.2:
                add("Descending Triangle", "Bearish", breakout_status("Bearish", lower_now, lower_now, upper_now),
                    {"resistance":upper_now,"support":lower_now}, 68+trend_quality*.20,
                    "Flat support with falling resistance; boundaries are narrowing", pnts, upper_now-lower_now)
            elif convergence < .78 and mh < 0 < ml:
                add("Symmetrical Triangle", "Neutral", "Forming", {"resistance":upper_now,"support":lower_now},
                    67+trend_quality*.20, "Lower highs and higher lows converge toward an apex", pnts)
            elif convergence < .82 and mh > 0 and ml > 0 and mh < ml:
                add("Rising Wedge", "Bearish", breakout_status("Bearish", lower_now, lower_now, upper_now),
                    {"resistance":upper_now,"support":lower_now}, 68+trend_quality*.20,
                    "Both boundaries rise, with support rising faster than resistance", pnts, upper_now-lower_now)
            elif convergence < .82 and mh < 0 and ml < 0 and abs(mh) > abs(ml):
                add("Falling Wedge", "Bullish", breakout_status("Bullish", upper_now, lower_now),
                    {"resistance":upper_now,"support":lower_now}, 68+trend_quality*.20,
                    "Both boundaries fall, with resistance falling faster than support", pnts, upper_now-lower_now)
            elif convergence > 1.18 and mh*ml >= 0:
                name, direction = ("Broadening Top","Bearish") if mh > 0 else ("Broadening Bottom","Bullish")
                add(name, direction, "Forming", {"resistance":upper_now,"support":lower_now},
                    67+trend_quality*.18, "Swing boundaries are expanding rather than converging", pnts)
            elif slope_gap <= .35 and abs(h_pct) > .7 and abs(l_pct) > .7:
                name, direction = ("Channel Up","Bullish") if mh > 0 else ("Channel Down","Bearish")
                boundary = upper_now if direction == "Bullish" else lower_now
                add(name, direction, breakout_status(direction,boundary,lower_now,upper_now),
                    {"resistance":upper_now,"support":lower_now}, 70+trend_quality*.18,
                    "Upper and lower swing boundaries move in a similar direction with near-parallel slopes", pnts, upper_now-lower_now)
            elif upper_flat and lower_flat:
                direction = "Bullish" if close > (upper_now+lower_now)/2 else "Bearish"
                add("Bullish Rectangle" if direction=="Bullish" else "Bearish Rectangle", direction,
                    breakout_status(direction, upper_now if direction=="Bullish" else lower_now, lower_now, upper_now),
                    {"resistance":upper_now,"support":lower_now}, 70+trend_quality*.15,
                    "Price is consolidating between repeated horizontal support and resistance", pnts, upper_now-lower_now)

    # 20-23: flags and pennants after a clear impulse move.
    window = closed[-36:]
    if len(window) >= 36:
        impulse_start = float(window[0][1]); impulse_end = float(window[17][4])
        impulse_pct = (impulse_end-impulse_start)/max(1e-12,abs(impulse_start))*100
        cons = window[18:]
        ch = max(float(c[2]) for c in cons); cl = min(float(c[3]) for c in cons)
        base = max(1e-12, abs(float(cons[0][4])))
        cons_range_pct = (ch-cl)/base*100
        cons_change = (float(cons[-1][4])-float(cons[0][1]))/max(1e-12,abs(float(cons[0][1])))*100
        con_highs = _pivot_points(cons,"high",2,2); con_lows = _pivot_points(cons,"low",2,2)
        flag_like = abs(impulse_pct) >= 5 and cons_range_pct <= max(6.0,abs(impulse_pct)*.72)
        if flag_like:
            is_bull = impulse_pct > 0
            countertrend = (cons_change <= 1.0) if is_bull else (cons_change >= -1.0)
            if countertrend:
                pennant = False; segs=[]
                if len(con_highs)>=2 and len(con_lows)>=2:
                    uh,buh,_ = _fit_pivot_line(con_highs[-3:]); lh,blh,_ = _fit_pivot_line(con_lows[-3:])
                    pennant = uh < 0 < lh if is_bull else uh < 0 < lh
                    segs=[((len(closed)-18+con_highs[-3][0],con_highs[-3][1]),(len(closed)-18+con_highs[-1][0],con_highs[-1][1]),"Pennant upper","#ff647c"),
                          ((len(closed)-18+con_lows[-3][0],con_lows[-3][1]),(len(closed)-18+con_lows[-1][0],con_lows[-1][1]),"Pennant lower","#21d6a0")]
                name = ("Bull " if is_bull else "Bear ") + ("Pennant" if pennant else "Flag")
                direction = "Bullish" if is_bull else "Bearish"
                boundary = ch if is_bull else cl
                score = 66 + min(15,abs(impulse_pct)*.8) + (4 if pennant else 0)
                if not segs:
                    segs=[((len(closed)-18, float(cons[0][2])),(len(closed)-1,ch),"Consolidation high","#ff647c"),
                          ((len(closed)-18, float(cons[0][3])),(len(closed)-1,cl),"Consolidation low","#21d6a0")]
                add(name,direction,breakout_status(direction,boundary,cl,ch),
                    {"resistance":ch,"support":cl},score,
                    f"{abs(impulse_pct):.1f}% impulse followed by a compact {'converging pennant' if pennant else 'counter-trend flag'}",segs,abs(impulse_end-impulse_start))

    # 24-25: cup and handle / inverse cup and handle from rounded swing structure.
    if len(hs) >= 3 and len(ls) >= 3:
        left, right = hs[-3], hs[-1]
        cup_lows = [p for p in ls if left[0] < p[0] < right[0]]
        if cup_lows and _pct_diff(left[1],right[1]) <= 5:
            cup = min(cup_lows,key=lambda p:p[1])
            handle_lows = [p for p in ls if cup[0] < p[0] < len(closed)-5]
            handle = handle_lows[-1] if handle_lows else None
            if handle and handle[1] > cup[1] and handle[1] < right[1] and (right[0]-left[0]) >= 18:
                neck=(left[1]+right[1])/2
                add("Cup & Handle","Bullish",breakout_status("Bullish",neck),
                    {"resistance":neck,"support":handle[1]},74,
                    "Rounded recovery toward prior resistance followed by a shallower handle pullback",
                    [((left[0],left[1]),(cup[0],cup[1]),"Cup left side","#8eb8ff"),
                     ((cup[0],cup[1]),(right[0],right[1]),"Cup recovery","#8eb8ff"),
                     ((right[0],right[1]),(handle[0],handle[1]),"Handle","#f5c451")],neck-cup[1])
    if len(ls) >= 3 and len(hs) >= 3:
        left, right = ls[-3], ls[-1]
        cup_highs = [p for p in hs if left[0] < p[0] < right[0]]
        if cup_highs and _pct_diff(left[1],right[1]) <= 5:
            cup = max(cup_highs,key=lambda p:p[1])
            handle_highs = [p for p in hs if cup[0] < p[0] < len(closed)-5]
            handle = handle_highs[-1] if handle_highs else None
            if handle and handle[1] < cup[1] and handle[1] > right[1] and (right[0]-left[0]) >= 18:
                neck=(left[1]+right[1])/2
                add("Inverse Cup & Handle","Bearish",breakout_status("Bearish",neck),
                    {"support":neck,"resistance":handle[1]},74,
                    "Rounded decline toward prior support followed by a shallower handle rebound",
                    [((left[0],left[1]),(cup[0],cup[1]),"Inverse cup","#8eb8ff"),
                     ((cup[0],cup[1]),(right[0],right[1]),"Recovery","#8eb8ff"),
                     ((right[0],right[1]),(handle[0],handle[1]),"Handle","#f5c451")],cup[1]-neck)

    # 26: rounding bottom; require a broad U-shaped low region and rising right edge.
    segment = closed[-48:]
    if len(segment) == 48:
        lows48 = [float(c[3]) for c in segment]
        low_i = min(range(len(lows48)),key=lows48.__getitem__)
        if 12 <= low_i <= 36:
            left_avg=sum(float(c[4]) for c in segment[:8])/8
            right_avg=sum(float(c[4]) for c in segment[-8:])/8
            trough=lows48[low_i]
            if right_avg > left_avg*1.015 and trough < min(left_avg,right_avg)*.94:
                resistance=max(float(c[2]) for c in segment[:10])
                add("Rounding Bottom","Bullish",breakout_status("Bullish",resistance),
                    {"resistance":resistance,"support":trough},70,
                    "Broad U-shaped base with recovery on the right side",[],resistance-trough)

    # Horizontal support/resistance: repeated pivot touches at a tight price band.
    for points, is_resistance in ((highs, True), (lows, False)):
        recent = points[-6:]
        best_group = []
        for anchor in recent:
            group = [p for p in recent if _pct_diff(p[1], anchor[1]) <= 0.9]
            if len(group) > len(best_group): best_group = group
        if len(best_group) >= 3 and all(best_group[i+1][0]-best_group[i][0] >= 4 for i in range(len(best_group)-1)):
            level = sum(p[1] for p in best_group) / len(best_group)
            reaction_prices = [float(c[3] if is_resistance else c[2]) for c in closed[best_group[0][0]:best_group[-1][0]+1]]
            reaction = min(reaction_prices) if is_resistance else max(reaction_prices)
            if _pct_diff(level, reaction) < 1.2:
                continue
            direction = "Bullish"
            if is_resistance:
                status = "Confirmed" if close > level*1.002 else "Approaching" if close >= level*.99 else "Forming"
            else:
                status = "Broken" if close < level*.985 else "Approaching" if close <= level*1.01 else "Forming"
            name = "Horizontal Resistance" if is_resistance else "Horizontal Support"
            segs = [((best_group[0][0],level),(best_group[-1][0],level),"Repeated horizontal level","#ff647c" if is_resistance else "#21d6a0")]
            add(name,direction,status,{"resistance" if is_resistance else "support":level},
                70+min(12,len(best_group)*2),
                f"At least three swing {'highs' if is_resistance else 'lows'} tested a similar horizontal level",
                segs)

    # LuxAlgo-style triangle engine: confirmed alternating pivots, boundary
    # touch counts, full-close containment, ATR-scaled tolerance and apex rules.
    # This replaces the older regression-only triangle classifications below.
    results = [r for r in results if r.get("pattern") not in
               ("Ascending Triangle", "Descending Triangle", "Symmetrical Triangle")]

    tri_swing_len = 5
    tri_atr_len = 14
    tr = []
    for i, candle in enumerate(closed):
        hi, lo = float(candle[2]), float(candle[3])
        prev_close = float(closed[i-1][4]) if i else float(candle[4])
        tr.append(max(hi-lo, abs(hi-prev_close), abs(lo-prev_close)))
    atr = sum(tr[-tri_atr_len:]) / min(tri_atr_len, len(tr)) if tr else 0.0
    swing_highs = _pivot_points(closed, "high", tri_swing_len, tri_swing_len)
    swing_lows = _pivot_points(closed, "low", tri_swing_len, tri_swing_len)
    swings = sorted([(b, v, 1) for b, v in swing_highs] +
                    [(b, v, -1) for b, v in swing_lows], key=lambda z: z[0])
    zig = []
    for b, price, direction in swings:
        if zig and zig[-1][2] == direction:
            if (direction == 1 and price >= zig[-1][1]) or (direction == -1 and price <= zig[-1][1]):
                zig[-1] = (b, price, direction)
        else:
            zig.append((b, price, direction))
    zig = zig[-40:]
    if atr > 0 and len(zig) >= 4:
        best_triangle = None
        tol = 0.30 * atr
        buffer = 0.10 * atr
        max_window = min(10, len(zig))
        # Scan shortest to longest; retain the largest valid swing window.
        for width in range(4, max_window + 1):
            window = zig[-width:]
            highs_w = [(b, v) for b, v, d in window if d == 1]
            lows_w = [(b, v) for b, v, d in window if d == -1]
            if len(highs_w) < 2 or len(lows_w) < 2:
                continue
            h0b, h0 = highs_w[0]; h1b, h1 = highs_w[-1]
            l0b, l0 = lows_w[0]; l1b, l1 = lows_w[-1]
            if h1b <= h0b or l1b <= l0b:
                continue
            us = (h1-h0)/(h1b-h0b); ls = (l1-l0)/(l1b-l0b)
            x0 = min(h0b, l0b); x1 = window[-1][0]
            u0 = h0 + us*(x0-h0b); low0 = l0 + ls*(x0-l0b)
            height = u0-low0
            end_height = (u0+us*(x1-x0))-(low0+ls*(x1-x0))
            if not (us < ls and height >= 2.0*atr and x1-x0 >= 15 and
                    end_height > 0 and end_height <= .70*height):
                continue
            apex = x0 + height/(ls-us)
            if not (len(closed)-1-x0 < .85*(apex-x0)):
                continue
            u_drift, l_drift = us*(x1-x0), ls*(x1-x0)
            flat_tol = .15*height
            u_flat, l_flat = abs(u_drift) <= flat_tol, abs(l_drift) <= flat_tol
            if u_flat and not l_flat and l_drift > 0:
                kind, direction = "Ascending Triangle", "Bullish"
            elif l_flat and not u_flat and u_drift < 0:
                kind, direction = "Descending Triangle", "Bearish"
            elif not u_flat and not l_flat and u_drift < 0 and l_drift > 0:
                kind, direction = "Symmetrical Triangle", "Neutral"
            else:
                continue
            # Every completed close must remain inside the two projected lines.
            contained = True
            for b in range(x0, len(closed)):
                upper = u0 + us*(b-x0); lower = low0 + ls*(b-x0)
                c = float(closed[b][4])
                if c > upper+buffer or c < lower-buffer:
                    contained = False; break
            if not contained:
                continue
            touches_up = touches_dn = 0
            for b, value, d in window:
                upper = u0+us*(b-x0); lower = low0+ls*(b-x0)
                if d == 1:
                    delta = value-upper
                    if delta > tol: contained = False; break
                    if delta >= -tol: touches_up += 1
                else:
                    delta = lower-value
                    if delta > tol: contained = False; break
                    if delta >= -tol: touches_dn += 1
            if not contained or touches_up < 2 or touches_dn < 2 or touches_up+touches_dn < 5:
                continue
            best_triangle = (kind, direction, x0, x1, u0, us, low0, ls,
                             height, apex, touches_up, touches_dn, highs_w[-1][1], lows_w[-1][1])
        if best_triangle:
            (kind, direction, x0, x1, u0, us, low0, ls, height, apex,
             touches_up, touches_dn, last_high, last_low) = best_triangle
            upper_now = u0+us*(len(closed)-1-x0)
            lower_now = low0+ls*(len(closed)-1-x0)
            if direction == "Neutral":
                if close > upper_now+buffer:
                    direction, status = "Bullish", "Confirmed"
                elif close < lower_now-buffer:
                    direction, status = "Bearish", "Confirmed"
                else:
                    status = "Forming"
            elif direction == "Bullish" and close > upper_now+buffer:
                status = "Confirmed"
            elif direction == "Bearish" and close < lower_now-buffer:
                status = "Confirmed"
            else:
                status = "Forming"
            mid = (x0+x1)//2
            vols = [float(c[5]) if len(c)>5 else 0.0 for c in closed]
            first_avg = sum(vols[x0:mid+1])/max(1, mid+1-x0)
            last_avg = sum(vols[mid+1:x1+1])/max(1, x1-mid)
            vol_ratio = last_avg/first_avg if first_avg > 0 else 0.0
            segs = [((x0,u0),(len(closed)-1,upper_now),"Upper boundary","#ff647c"),
                    ((x0,low0),(len(closed)-1,lower_now),"Lower boundary","#21d6a0")]
            score = 70 + min(10, (touches_up+touches_dn-4)*2) + min(8, max(0, (1-end_height/height)*10))
            boundary = upper_now if direction == "Bullish" else lower_now if direction == "Bearish" else None
            add(kind, direction, status,
                {"resistance":upper_now,"support":lower_now,
                 "apex_price":u0+us*(apex-x0)}, score,
                f"LuxAlgo-style confirmed swing structure · {touches_up} upper and {touches_dn} lower touches · "
                f"{100*(1-end_height/height):.1f}% contraction · volume contraction {vol_ratio:.2f}x",
                segs, height if direction != "Neutral" else None)
            tri = results[-1]
            tri["triangle_engine"] = "LuxAlgo Pine v6 logic translated to Python"
            tri["touches_upper"] = touches_up; tri["touches_lower"] = touches_dn
            tri["opening_height"] = round(height, 12)
            tri["apex_bars_remaining"] = max(0, int(round(apex-(len(closed)-1))))
            tri["volume_ratio"] = round(vol_ratio, 2)
            tri["volume_confirmation"] = bool(vol_ratio < 1.0)
            tri["invalidation"] = round(last_low if direction == "Bullish" else last_high, 12) if direction != "Neutral" else None
            if direction == "Bullish" and status == "Confirmed":
                tri["target_price"] = round(upper_now+height, 12)
            elif direction == "Bearish" and status == "Confirmed":
                tri["target_price"] = round(lower_now-height, 12)
            else:
                tri["target_price"] = None

    # Rank, deduplicate, and suppress stale/broken candidates.
    unique={}
    for item in results:
        if item["status"] == "Broken":
            continue
        key=item["pattern"]
        if key not in unique or item["confidence"] > unique[key]["confidence"]:
            unique[key]=item
    if "Triple Top" in unique:
        unique.pop("Double Top", None)
    if "Triple Bottom" in unique:
        unique.pop("Double Bottom", None)
    return sorted(unique.values(),key=lambda x:(x["confidence"], x["status"]=="Confirmed"),reverse=True)


def run_pattern_scan_job(job_id, timeframe, limit):
    exchange = make_exchange()
    output, errors = [], []
    retries_total = 0
    try:
        ranked = get_ranked_symbols(exchange, limit)
        total = len(ranked)
        update_job(job_id, total=total, scanned=0, percent=0)
        started = time.time()
        failed_symbols = []
        max_structure_age = {"1h": 30, "4h": 20, "1d": 12}.get(timeframe, 20)
        for index, (_, symbol, price) in enumerate(ranked, start=1):
            if job_cancel_requested(job_id):
                update_job(job_id, status="cancelled", eta_seconds=0,
                           results_partial=list(output))
                return
            try:
                candles, retries = fetch_ohlcv_retry(exchange, symbol, timeframe, 180)
                retries_total += retries
                patterns = detect_chart_patterns(candles, price)
                # Drop patterns whose measured target has already been reached,
                # whose invalidation level has failed, or whose structure is stale.
                fresh_patterns = []
                for p in patterns:
                    age = int(p.get("pattern_age_bars", 999))
                    if p.get("status") == "Confirmed" and age > 6:
                        continue
                    if p.get("status") != "Confirmed" and age > max_structure_age:
                        continue
                    target = p.get("target_price")
                    invalidation = p.get("invalidation")
                    direction = p.get("direction")
                    if target and ((direction == "Bullish" and price >= target) or
                                   (direction == "Bearish" and price <= target)):
                        continue
                    if invalidation and ((direction == "Bullish" and price <= invalidation) or
                                         (direction == "Bearish" and price >= invalidation)):
                        continue
                    p["pattern_age_bars"] = age
                    fresh_patterns.append(p)
                if fresh_patterns:
                    chart = make_chart_data(candles, points=90)
                    for p in fresh_patterns:
                        output.append({
                            "symbol": symbol, "timeframe": timeframe,
                            "price": float(price), "pattern": p["pattern"],
                            "direction": p["direction"], "status": p["status"],
                            "stage": p.get("stage", "Emerging"),
                            "pattern_age_bars": p.get("pattern_age_bars", 0),
                            "levels": p["levels"], "confidence": p["confidence"],
                            "detail": p["detail"], "segments": p.get("segments", []),
                            "volume_ratio": p.get("volume_ratio", 0),
                            "volume_confirmation": p.get("volume_confirmation", False),
                            "trend_context": p.get("trend_context", "Sideways"),
                            "target_price": p.get("target_price"),
                            "invalidation": p.get("invalidation"),
                            "target_method": p.get("target_method"),
                            "chart_candles": chart
                        })
            except Exception as exc:
                errors.append(f"{symbol}: {str(exc)[:100]}")
                failed_symbols.append((symbol, price))
            finally:
                elapsed = max(0.1, time.time()-started)
                eta = int(elapsed/index*(total-index)) if total else 0
                output.sort(key=lambda x:x["confidence"], reverse=True)
                update_job(job_id, scanned=index, total=total,
                           percent=int(index/total*100) if total else 100,
                           eta_seconds=eta, results_partial=list(output),
                           retry_count=retries_total, error_count=len(errors))
                time.sleep(0.15)
        if job_cancel_requested(job_id):
            update_job(job_id, status="cancelled", eta_seconds=0,
                       results_partial=list(output))
            return
        # A final recovery pass retries symbols that still failed after the
        # per-request retries. This keeps the scan moving while recovering misses.
        recovered = 0
        remaining_errors = []
        for retry_index, (symbol, price) in enumerate(failed_symbols, start=1):
            if job_cancel_requested(job_id):
                update_job(job_id, status="cancelled", eta_seconds=0,
                           results_partial=list(output))
                return
            try:
                candles, retries = fetch_ohlcv_retry(exchange, symbol, timeframe, 180, attempts=3)
                retries_total += retries + 1
                patterns = detect_chart_patterns(candles, price)
                fresh_patterns = []
                for p in patterns:
                    age = int(p.get("pattern_age_bars", 999))
                    if (p.get("status") == "Confirmed" and age > 6) or (p.get("status") != "Confirmed" and age > max_structure_age):
                        continue
                    target, invalidation, direction = p.get("target_price"), p.get("invalidation"), p.get("direction")
                    if target and ((direction == "Bullish" and price >= target) or (direction == "Bearish" and price <= target)):
                        continue
                    if invalidation and ((direction == "Bullish" and price <= invalidation) or (direction == "Bearish" and price >= invalidation)):
                        continue
                    fresh_patterns.append(p)
                if fresh_patterns:
                    chart = make_chart_data(candles, points=90)
                    for p in fresh_patterns:
                        output.append({"symbol": symbol, "timeframe": timeframe, "price": float(price),
                            "pattern": p["pattern"], "direction": p["direction"], "status": p["status"],
                            "stage": p.get("stage", "Emerging"), "pattern_age_bars": p.get("pattern_age_bars", 0),
                            "levels": p["levels"], "confidence": p["confidence"], "detail": p["detail"],
                            "segments": p.get("segments", []), "volume_ratio": p.get("volume_ratio", 0),
                            "volume_confirmation": p.get("volume_confirmation", False),
                            "trend_context": p.get("trend_context", "Sideways"),
                            "target_price": p.get("target_price"), "invalidation": p.get("invalidation"),
                            "target_method": p.get("target_method"), "chart_candles": chart})
                recovered += 1
            except Exception as exc:
                remaining_errors.append(f"{symbol}: {str(exc)[:100]}")
            time.sleep(1.0)
        errors = remaining_errors
        output.sort(key=lambda x: x["confidence"], reverse=True)
        data = {
            "results": output, "timeframe": timeframe, "scanned": total,
            "total": len(output), "retry_count": retries_total,
            "failed_count": len(errors), "recovered_count": recovered, "errors": errors[:20],
            "updated": datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC")
        }
        update_job(job_id, status="completed", percent=100, scanned=total,
                   total=total, eta_seconds=0, data=data, results_partial=output,
                   retry_count=retries_total, error_count=len(errors))
    except Exception as exc:
        update_job(job_id, status="error", error=str(exc)[:200])
    finally:
        try: exchange.close()
        except Exception: pass


@app.route("/api/patterns/start")
def start_pattern_scan():
    timeframe = request.args.get("timeframe", "1h")
    if timeframe not in PATTERN_TIMEFRAMES:
        return jsonify({"error":"Choose 1h, 4h or 1d"}), 400
    try:
        limit = max(5, min(1000, int(request.args.get("limit", "200"))))
    except ValueError:
        limit = 200
    job_id = uuid.uuid4().hex
    with JOBS_LOCK:
        JOBS[job_id] = {"status":"running", "scanned":0, "total":0,
                        "percent":0, "eta_seconds":None, "started_at":time.time(),
                        "data":None, "results_partial":[], "retry_count":0,
                        "error_count":0}
    threading.Thread(target=run_pattern_scan_job,
                     args=(job_id,timeframe,limit), daemon=True).start()
    return jsonify({"job_id":job_id})



# ---------------------------------------------------------
# LONG / SHORT ZONE SCANNER (independent manual scanner)
# ---------------------------------------------------------
ZONE_TIMEFRAMES = ["5m", "15m", "30m", "1h", "2h", "4h", "1d", "ANY TIME"]


def detect_price_action_order_blocks(candles, price, symbol, timeframe,
                                     construction_length=10, zone_count=5):
    """Python adaptation of the uploaded LuxAlgo Price Action Concepts swing OB logic.

    Uses completed OHLCV candles, confirmed swing-state changes, close-through-swing
    BOS creation, the extreme candle between the swing and BOS as the OB candle,
    ATR(10) size filtering, and wick-based invalidation (the source script default).
    It intentionally returns active, non-invalidated bullish and bearish blocks only.
    """
    try:
        swing_len = max(3, min(50, int(construction_length)))
        keep_count = max(1, min(30, int(zone_count)))
        current_price = float(price)
    except (TypeError, ValueError, OverflowError):
        return []
    if not candles or len(candles) < max(60, swing_len * 3 + 5) or not math.isfinite(current_price) or current_price <= 0:
        return []

    rows = []
    # The last OHLCV row is the still-forming candle and is deliberately excluded.
    for c in candles[:-1]:
        try:
            o, h, lo, cl, vol = (float(c[j]) for j in (1, 2, 3, 4, 5))
            ts = int(c[0])
            if not all(math.isfinite(v) for v in (o, h, lo, cl, vol)) or h < max(o, cl, lo) or lo > min(o, cl):
                continue
            rows.append({"ts": ts, "o": o, "h": h, "l": lo, "c": cl, "v": max(0.0, vol)})
        except (TypeError, ValueError, IndexError, OverflowError):
            continue
    if len(rows) < max(60, swing_len * 3 + 5):
        return []

    n = len(rows)
    # Pine ta.atr(10): true range followed by Wilder/RMA smoothing.
    trs = []
    for i, r in enumerate(rows):
        prev_close = rows[i - 1]["c"] if i else r["c"]
        trs.append(max(r["h"] - r["l"], abs(r["h"] - prev_close), abs(r["l"] - prev_close)))
    atrs = [None] * n
    atr_period = 10
    if n >= atr_period:
        atrs[atr_period - 1] = sum(trs[:atr_period]) / atr_period
        for i in range(atr_period, n):
            atrs[i] = (atrs[i - 1] * (atr_period - 1) + trs[i]) / atr_period
    seed_atr = sum(trs[:min(atr_period, n)]) / max(1, min(atr_period, n))
    for i in range(n):
        if atrs[i] is None:
            atrs[i] = seed_atr

    # Mirrors findOBSwings(): a swing is confirmed only after construction_length bars.
    swing_type = 0
    previous_swing_type = 0
    swing_top = None
    swing_bottom = None
    bullish = []
    bearish = []
    max_atr_multiple = 10.0  # source script maxATRMult

    for i in range(swing_len, n):
        candidate_i = i - swing_len
        trailing = rows[i - swing_len + 1:i + 1]
        trailing_high = max(x["h"] for x in trailing)
        trailing_low = min(x["l"] for x in trailing)
        previous_swing_type = swing_type
        if rows[candidate_i]["h"] > trailing_high:
            swing_type = 0
        elif rows[candidate_i]["l"] < trailing_low:
            swing_type = 1

        if swing_type == 0 and previous_swing_type != 0:
            swing_top = {"x": candidate_i, "y": rows[candidate_i]["h"], "crossed": False}
        if swing_type == 1 and previous_swing_type != 1:
            swing_bottom = {"x": candidate_i, "y": rows[candidate_i]["l"], "crossed": False}

        # Source default is Wick mitigation: any wick through the far edge invalidates.
        for block in bullish:
            if not block["breaker"] and rows[i]["l"] < block["bottom"]:
                block["breaker"] = True
                block["break_index"] = i
        for block in bearish:
            if not block["breaker"] and rows[i]["h"] > block["top"]:
                block["breaker"] = True
                block["break_index"] = i

        # A bullish OB is created when a completed candle closes above the latest swing high.
        if swing_top is not None and rows[i]["c"] > swing_top["y"] and not swing_top["crossed"]:
            swing_top["crossed"] = True
            first = max(0, swing_top["x"] + 1)
            last = i - 1
            if first <= last:
                ob_i = min(range(first, last + 1), key=lambda k: rows[k]["l"])
                # Match the supplied Pine source volumetric split: bullish high-volume
                # side = BOS + previous candle; low-volume side = two candles back.
                vol_low = rows[max(0, i - 2)]["v"]
                vol_high = rows[i]["v"] + rows[max(0, i - 1)]["v"]
                ob = {"top": rows[ob_i]["h"], "bottom": rows[ob_i]["l"],
                      "ob_index": ob_i, "bos_index": i,
                      "volume": vol_high + vol_low, "high_volume": vol_high,
                      "low_volume": vol_low,
                      "type": "Long", "breaker": False}
                if ob["top"] > ob["bottom"] and ob["top"] - ob["bottom"] <= atrs[i] * max_atr_multiple:
                    bullish.insert(0, ob)
                    del bullish[30:]

        # A bearish OB is created when a completed candle closes below the latest swing low.
        if swing_bottom is not None and rows[i]["c"] < swing_bottom["y"] and not swing_bottom["crossed"]:
            swing_bottom["crossed"] = True
            first = max(0, swing_bottom["x"] + 1)
            last = i - 1
            if first <= last:
                ob_i = max(range(first, last + 1), key=lambda k: rows[k]["h"])
                # Match the supplied Pine source bearish volumetric split:
                # low-volume side = BOS + previous candle; high-volume = two back.
                vol_low = rows[i]["v"] + rows[max(0, i - 1)]["v"]
                vol_high = rows[max(0, i - 2)]["v"]
                ob = {"top": rows[ob_i]["h"], "bottom": rows[ob_i]["l"],
                      "ob_index": ob_i, "bos_index": i,
                      "volume": vol_high + vol_low, "high_volume": vol_high,
                      "low_volume": vol_low,
                      "type": "Short", "breaker": False}
                if ob["top"] > ob["bottom"] and ob["top"] - ob["bottom"] <= atrs[i] * max_atr_multiple:
                    bearish.insert(0, ob)
                    del bearish[30:]

    chart_start = max(0, n - 100)
    chart = [[r["ts"], r["o"], r["h"], r["l"], r["c"], r["v"]] for r in rows[chart_start:]]
    found = []
    max_distance_pct = 8.0

    for side, blocks in (("Long", bullish), ("Short", bearish)):
        # Remove breaker blocks (the Pine script does not render invalidated OBs).
        active = [b.copy() for b in blocks if not b["breaker"]]
        # Source enables combining overlapping same-direction blocks. Merge their price bands.
        merged = []
        for block in sorted(active, key=lambda b: b["bos_index"], reverse=True):
            overlaps = [m for m in merged if max(m["bottom"], block["bottom"]) < min(m["top"], block["top"])]
            if overlaps:
                target = overlaps[0]
                target["top"] = max(target["top"], block["top"])
                target["bottom"] = min(target["bottom"], block["bottom"])
                target["volume"] += block["volume"]
                target["high_volume"] = target.get("high_volume", 0.0) + block.get("high_volume", 0.0)
                target["low_volume"] = target.get("low_volume", 0.0) + block.get("low_volume", 0.0)
                target["ob_index"] = min(target["ob_index"], block["ob_index"])
                target["bos_index"] = max(target["bos_index"], block["bos_index"])
            else:
                merged.append(block.copy())

        for block in merged[:keep_count]:
            lower, upper = float(block["bottom"]), float(block["top"])
            inside = lower <= current_price <= upper
            gap = 0.0 if inside else (lower - current_price if current_price < lower else current_price - upper)
            distance_pct = gap / current_price * 100.0
            if distance_pct > max_distance_pct:
                continue
            ob_i = int(block["ob_index"])
            bos_i = int(block["bos_index"])
            high_volume = float(block.get("high_volume", 0.0))
            low_volume = float(block.get("low_volume", 0.0))
            balance_pct = (min(high_volume, low_volume) / max(high_volume, low_volume) * 100.0) if max(high_volume, low_volume) > 0 else 0.0
            found.append({
                "symbol": symbol, "timeframe": timeframe, "direction": side,
                "price": current_price, "lower": round(lower, 12), "upper": round(upper, 12),
                "distance_pct": round(distance_pct, 4), "inside_zone": inside,
                "ob_volume": round(float(block["volume"]), 4),
                "ob_high_volume": round(high_volume, 4),
                "ob_low_volume": round(low_volume, 4),
                "ob_balance_pct": round(balance_pct, 1),
                "ob_time": rows[ob_i]["ts"], "bos_time": rows[bos_i]["ts"],
                "zone_age_bars": n - 1 - ob_i, "bos_age_bars": n - 1 - bos_i,
                "chart_candles": chart,
                "contact_indices": [ob_i - chart_start] if ob_i >= chart_start else [],
                "zone_start_index": max(0, ob_i - chart_start),
                "atr": round(float(atrs[-1]), 12),
            })

    found.sort(key=lambda z: (not z["inside_zone"], z["distance_pct"], z["bos_age_bars"], z["symbol"]))
    return found


def run_zone_scan_job(job_id, timeframe, limit, construction_length=10, zone_count=5):
    """Run the manual Long/Short zone scan on one timeframe or all five."""
    exchange = make_exchange()
    results = []
    retries_total = 0
    try:
        # Hard-cap the Long/Short Zone universe to the exact coin count selected
        # in the UI. ANY TIME multiplies timeframe tasks, not unique coins.
        ranked = list(get_ranked_symbols(exchange, limit))[:int(limit)]
        selected_coin_count = len({symbol for _, symbol, _ in ranked})
        scan_timeframes = ["15m", "30m", "1h", "4h", "1d"] if timeframe == "ANY TIME" else [timeframe]
        total = selected_coin_count * len(scan_timeframes)
        update_job(job_id, total=total, scanned=0, percent=0,
                   requested_coin_limit=int(limit), selected_coins=selected_coin_count,
                   timeframes=scan_timeframes)
        started = time.time()
        failed = []
        completed = 0

        # Keep the same ranked symbol universe, and scan every requested
        # timeframe independently so each result retains its own timeframe.
        for tf in scan_timeframes:
            for _, symbol, price in ranked:
                if job_cancel_requested(job_id):
                    update_job(job_id, status="cancelled", eta_seconds=0,
                               results_partial=list(results))
                    return
                try:
                    candles, retries = fetch_ohlcv_retry(exchange, symbol, tf, 180)
                    retries_total += retries
                    results.extend(detect_price_action_order_blocks(
                        candles, float(price), symbol, tf,
                        construction_length, zone_count
                    ))
                except Exception as exc:
                    failed.append((symbol, price, tf))

                completed += 1
                elapsed = max(.1, time.time() - started)
                eta = int(elapsed / completed * (total - completed)) if total else 0
                results.sort(key=lambda r: (
                    not r.get('inside_zone', False), r['distance_pct'],
                    r.get('bos_age_bars', 999999), r['symbol'], r['timeframe']
                ))
                update_job(
                    job_id, scanned=completed, total=total,
                    percent=int(completed / total * 100) if total else 100,
                    eta_seconds=eta, results_partial=list(results),
                    retry_count=retries_total, error_count=len(failed)
                )
                time.sleep(.12)

        recovered = 0
        remaining = []
        for symbol, price, tf in failed:
            if job_cancel_requested(job_id):
                update_job(job_id, status="cancelled", eta_seconds=0,
                           results_partial=list(results))
                return
            try:
                candles, retries = fetch_ohlcv_retry(exchange, symbol, tf, 180, attempts=3)
                retries_total += retries + 1
                results.extend(detect_price_action_order_blocks(
                    candles, float(price), symbol, tf,
                    construction_length, zone_count
                ))
                recovered += 1
            except Exception as exc:
                remaining.append(f"{symbol} ({tf}): {str(exc)[:90]}")
            time.sleep(.5)

        if job_cancel_requested(job_id):
            update_job(job_id, status="cancelled", eta_seconds=0,
                       results_partial=list(results))
            return
        results.sort(key=lambda r: (
            not r.get('inside_zone', False), r['distance_pct'],
            r.get('bos_age_bars', 999999), r['symbol'], r['timeframe']
        ))
        data = {
            "results": results,
            "timeframe": timeframe,
            "timeframes": scan_timeframes,
            "requested_coin_limit": int(limit),
            "selected_coin_count": selected_coin_count,
            "scanned": total,
            "total": len(results),
            "retry_count": retries_total,
            "recovered_count": recovered,
            "failed_count": len(remaining),
            "errors": remaining[:30],
            "updated": datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC")
        }
        update_job(
            job_id, status="completed", percent=100, scanned=total, total=total,
            eta_seconds=0, data=data, results_partial=results,
            retry_count=retries_total, error_count=len(remaining)
        )
    except Exception as exc:
        update_job(job_id, status="error", error=str(exc)[:200])
    finally:
        try:
            exchange.close()
        except Exception:
            pass


@app.route("/api/zones/start")
def start_zone_scan():
    timeframe=request.args.get("timeframe","1h")
    if timeframe not in ZONE_TIMEFRAMES: return jsonify({"error":"Choose a supported timeframe"}),400
    try: limit=int(request.args.get("limit","200"))
    except ValueError: limit=200
    if limit not in (200,400,600,800,1000): return jsonify({"error":"Choose 200, 400, 600, 800 or 1000 coins"}),400
    job_id=uuid.uuid4().hex
    with JOBS_LOCK:
        JOBS[job_id]={"status":"running","scanned":0,"total":0,"percent":0,"eta_seconds":None,
            "started_at":time.time(),"data":None,"results_partial":[],"retry_count":0,"error_count":0,
            "requested_coin_limit":limit,"selected_coins":0,"timeframes":[]}
    try:
        construction_length=max(3,min(50,int(request.args.get("construction","10"))))
        zone_count=max(1,min(30,int(request.args.get("zones","5"))))
    except ValueError:
        return jsonify({"error":"Invalid order-block settings"}),400
    threading.Thread(target=run_zone_scan_job,
        args=(job_id,timeframe,limit,construction_length,zone_count),daemon=True).start()
    return jsonify({"job_id":job_id})


# ---------------------------------------------------------
# TELEGRAM AUTOMATIC ALERT WORKER
# Run separately on Render as a Background Worker:
#     python app.py --alerts-worker
# Required environment variables: TELEGRAM_BOT_TOKEN, TELEGRAM_CHAT_ID
# Optional: ALERT_SCAN_INTERVAL_SECONDS (default 300), ALERT_SCAN_LIMIT (default 100),
#           ALERT_TIMEFRAME (default 1h), ALERT_STATE_FILE (default telegram_alert_state.json)
# ---------------------------------------------------------

def telegram_send_message(message):
    token = os.environ.get("TELEGRAM_BOT_TOKEN", "").strip()
    chat_id = os.environ.get("TELEGRAM_CHAT_ID", "").strip()
    if not token or not chat_id:
        raise RuntimeError("Set TELEGRAM_BOT_TOKEN and TELEGRAM_CHAT_ID in Render Environment.")
    payload = urllib.parse.urlencode({
        "chat_id": chat_id,
        "text": message,
        "disable_web_page_preview": "true",
    }).encode("utf-8")
    url = f"https://api.telegram.org/bot{token}/sendMessage"
    request_obj = urllib.request.Request(url, data=payload, method="POST")
    try:
        with urllib.request.urlopen(request_obj, timeout=20) as response:
            result = json.loads(response.read().decode("utf-8"))
    except Exception as exc:
        # Never include the token or full request URL in logs/errors.
        raise RuntimeError(f"Telegram request failed: {type(exc).__name__}") from None
    if not result.get("ok"):
        raise RuntimeError("Telegram rejected the message. Check the bot token and chat ID.")
    return True


def load_alert_state(path):
    try:
        with open(path, "r", encoding="utf-8") as handle:
            value = json.load(handle)
            return value if isinstance(value, dict) else {}
    except (OSError, ValueError, TypeError):
        return {}


def save_alert_state(path, state):
    temporary = path + ".tmp"
    with open(temporary, "w", encoding="utf-8") as handle:
        json.dump(state, handle)
    os.replace(temporary, path)


def make_alert_candidates(ob_rows, ema_rows, pattern_rows):
    candidates = []
    for row in ema_rows:
        candidates.append({
            "source": "OB + EMA 21", "symbol": row.get("symbol"),
            "direction": row.get("direction"), "timeframe": "1h",
            "price": row.get("price"), "detail": "Price is near an active order block and EMA 21",
            "key_extra": f"{row.get('zone_low')}:{row.get('zone_high')}"
        })
    for row in ob_rows:
        candidates.append({
            "source": "Order Block", "symbol": row.get("symbol"),
            "direction": row.get("direction"), "timeframe": row.get("timeframe"),
            "price": row.get("price"),
            "detail": f"Active order block · {row.get('position', 'near zone')} · {row.get('distance_pct', '?')}% away",
            "key_extra": f"{row.get('zone_low')}:{row.get('zone_high')}"
        })
    for row in pattern_rows:
        if row.get("status") == "Broken" or row.get("direction") not in ("Bullish", "Bearish"):
            continue
        # Forming and confirmed structures are reported; broken structures are excluded.
        candidates.append({
            "source": f"Pattern: {row.get('pattern', 'Chart pattern')}",
            "symbol": row.get("symbol"), "direction": row.get("direction"),
            "timeframe": row.get("timeframe"), "price": row.get("price"),
            "detail": f"{row.get('pattern', 'Pattern')} · {row.get('status', 'Forming')} · confidence {row.get('confidence', '?')}/100",
            "key_extra": str(row.get("pattern", ""))
        })
    return candidates


def run_telegram_alert_worker():
    interval = max(120, int(os.environ.get("ALERT_SCAN_INTERVAL_SECONDS", "300")))
    limit = max(10, min(1000, int(os.environ.get("ALERT_SCAN_LIMIT", "100"))))
    timeframe = os.environ.get("ALERT_TIMEFRAME", "1h").strip()
    if timeframe not in TIMEFRAMES:
        timeframe = "1h"
    state_path = os.environ.get("ALERT_STATE_FILE", "telegram_alert_state.json")
    state = load_alert_state(state_path)

    telegram_send_message(
        "✅ BINANCE Order Block Radar alert worker is online.\n"
        f"Automatic scan: every {interval // 60} minutes · {limit} top-volume USDT perpetuals · {timeframe}\n"
        "Alerts use Order Block, OB + EMA 21 and Pattern scanners."
    )
    print(f"Telegram alert worker started: interval={interval}s, limit={limit}, timeframe={timeframe}")

    while True:
        cycle_started = time.time()
        try:
            print("Starting automatic BINANCE alert scan...")
            ob_rows, ob_errors, ob_count = scan_binance(timeframe, limit)
            ema_rows, ema_errors, ema_count = scan_ob_ema(limit)

            # Pattern scanner uses its own job bookkeeping; call its scan routine
            # directly here so the worker does not depend on a browser session.
            pattern_job_id = "alert-worker-" + uuid.uuid4().hex
            with JOBS_LOCK:
                JOBS[pattern_job_id] = {"status": "running", "started_at": time.time(),
                                        "results_partial": [], "scanned": 0, "total": 0}
            run_pattern_scan_job(pattern_job_id, "1h" if timeframe == "15m" else timeframe, limit)
            with JOBS_LOCK:
                pattern_job = dict(JOBS.get(pattern_job_id, {}))
                JOBS.pop(pattern_job_id, None)
            pattern_rows = (pattern_job.get("data") or {}).get("results", [])

            candidates = make_alert_candidates(ob_rows, ema_rows, pattern_rows)
            now = time.time()
            # Keep a rolling 48-hour deduplication ledger.
            state = {key: stamp for key, stamp in state.items()
                     if isinstance(stamp, (int, float)) and now - stamp < 48 * 3600}
            fresh = []
            for item in candidates:
                symbol = item.get("symbol")
                direction = item.get("direction")
                if not symbol or direction not in ("Bullish", "Bearish"):
                    continue
                fingerprint = "|".join([
                    str(symbol), str(direction), str(item.get("source")),
                    str(item.get("timeframe")), str(item.get("key_extra", ""))
                ])
                if fingerprint not in state:
                    state[fingerprint] = now
                    fresh.append(item)

            # Limit one cycle to 10 messages to avoid Telegram spam.
            fresh = fresh[:10]
            if fresh:
                for item in fresh:
                    side = "LONG 🟢" if item["direction"] == "Bullish" else "SHORT 🔴"
                    price = item.get("price")
                    price_text = f"\nPrice: {price}" if price is not None else ""
                    message = (
                        f"📡 BINANCE RADAR — NEW SETUP\n\n"
                        f"{item['symbol']} · {side}\n"
                        f"Source: {item['source']}\n"
                        f"Timeframe: {item.get('timeframe') or '—'}"
                        f"{price_text}\n"
                        f"Setup: {item['detail']}\n\n"
                        "Check the chart and manage risk. This is a scanner alert, not a guaranteed trade."
                    )
                    telegram_send_message(message)
                    time.sleep(1.0)
                print(f"Sent {len(fresh)} new Telegram setup alert(s).")
            else:
                print("Scan completed: no new setups to alert.")
            save_alert_state(state_path, state)
            print(f"Scan totals: OB {ob_count}, OB+EMA {ema_count}, patterns {len(pattern_rows)}; "
                  f"reported errors {len(ob_errors) + len(ema_errors)}")
        except Exception as exc:
            print(f"Automatic alert cycle failed: {str(exc)[:180]}")
            # Keep the worker alive and report a short failure notice if Telegram is reachable.
            try:
                telegram_send_message(f"⚠️ BINANCE Radar automatic scan error: {type(exc).__name__}. The worker will retry.")
            except Exception:
                pass
        elapsed = time.time() - cycle_started
        time.sleep(max(5, interval - elapsed))


# ---------------------------------------------------------
# START APPLICATION
# ---------------------------------------------------------

if __name__ == "__main__":
    if "--alerts-worker" in sys.argv:
        run_telegram_alert_worker()
    else:
        app.run(
            host="0.0.0.0",
            port=int(os.environ.get("PORT", "5000")),
            debug=False
        )
