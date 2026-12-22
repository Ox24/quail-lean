"""A trusted application-defined worker. Propose maps on a three-element chain."""
import json
import sys


def main():
    request = json.load(sys.stdin)
    n = request["payload"]["n"]
    if request["role"] == "bounds":
        values = [[0]*n, list(range(n)), [n-1]*n]
    elif request["role"] == "ceiling":
        values = [[max(x, a) for x in range(n)] for a in range(n)]
    else:
        raise ValueError("Unknown role")
    json.dump(values, sys.stdout)


if __name__ == "__main__":
    main()
