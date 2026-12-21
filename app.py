
from flask import Flask, jsonify
import requests

app = Flask(__name__)

@app.route("/")
def home():
    return """
    <h2>Binance Order Block Radar</h2>
    <p>Binance scanner server is running.</p>
    <p><a href="/api/test">Test Binance API</a></p>
    """

@app.route("/api/test")
def test_binance():
    results = {}

    endpoints = {
        "Spot API": "https://api.binance.com/api/v3/time",
        "USDT Futures API": "https://fapi.binance.com/fapi/v1/time"
    }

    for name, url in endpoints.items():
        try:
            response = requests.get(url, timeout=15)
            results[name] = {
                "status": response.status_code,
                "accessible": response.status_code == 200,
                "response": response.text[:300]
            }
        except Exception as e:
            results[name] = {
                "accessible": False,
                "error": str(e)
            }

    return jsonify(results)

if __name__ == "__main__":
    app.run(host="0.0.0.0", port=10000)
