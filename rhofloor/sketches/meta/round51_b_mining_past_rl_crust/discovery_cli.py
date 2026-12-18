"""Common stdin protocol for the discovery tools."""
import argparse
import json
import sys


def main(name, help_text, examples, card, label):
    parser = argparse.ArgumentParser(prog="tools/" + name, description=help_text,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--examples", action="store_true", help="print runnable shell examples")
    if parser.parse_args().examples:
        for data in examples:
            print("echo '" + json.dumps(data, separators=(",", ":")) + "' | tools/" + name)
        return
    try:
        print(card(json.load(sys.stdin)))
    except (KeyError, TypeError, ValueError, ZeroDivisionError, RecursionError) as e:
        sys.exit(f"invalid {label} instance ({e})")
