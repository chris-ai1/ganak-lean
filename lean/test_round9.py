"""Reproducible smoke and extended checks for the round 9 source tree."""
import argparse
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent

def run(args):
    print("+", *args, flush=True)
    subprocess.run(args, cwd=ROOT, check=True)

def main(extended):
    run(["lake", "build", "direct", "Direct.Precheck"])
    scripts = [
        "test_examples9.py",
        "test_search9.py",
        "test_labels9.py --count 384" if extended else "test_labels9.py --count 12",
        "test_determined9.py --count 1024" if extended else "test_determined9.py --count 32",
        "test_cross9.py --count 2048 --seed 920000" if extended else
        "test_cross9.py --count 64 --seed 995000",
    ]
    if extended:
        scripts += [
            "test_words9.py",
            "test_relations9.py",
            "test_circuit9.py --random",
            "test_coverage9.py --count 128",
            "test_hulls9.py --count 256",
            "test_edges9.py --count 300 --fuel 5000000",
            "test_binary9.py",
            "test_routes9.py",
        ]
    for script in scripts:
        run([sys.executable, "-B", *script.split()])
    tests = ["TestLocalized.lean"]
    if extended:
        tests += ["TestComponents.lean 1024", "TestCofactors.lean 512", "TestLedger.lean 1000",
                  "TestAnchor.lean", "TestTransfer.lean", "TestDistance.lean", "TestWords.lean",
                  "TestQuadratic.lean", "TestQuadraticRank.lean", "TestSeparator.lean"]
    for test in tests:
        run(["lake", "env", "lean", "--run", *test.split()])
    print(f"Round 9 checks passed ({len(scripts)} Python, {len(tests)} Lean)")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extended", action="store_true", help="run the longer differential suites")
    main(parser.parse_args().extended)
