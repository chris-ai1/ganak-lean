#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Regression for repeated binary clauses and long projection records.
Run after lake build direct, e.g. python3 TestRepeated.py --count 300000.
"""
import argparse
from pathlib import Path
import subprocess
import tempfile
import time


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary', default='.lake/build/bin/direct')
    parser.add_argument('--count', type=int, default=300000)
    parser.add_argument('--shown', type=int, default=0,
                        help='Repeat projection variable 1 this many times')
    parser.add_argument('--fuel', type=int, default=20000000000)
    parser.add_argument('--timeout', type=float, default=120.0)
    parser.add_argument('--modes', nargs='+',
                        default=['remainder', 'hybrid', 'compact', 'shared', 'cut', 'plain'])
    args = parser.parse_args()
    if args.count < 1 or args.shown < 0:
        parser.error('count must be positive and shown nonnegative')
    projections = 2 if args.shown else 3
    expected = f'models 3 projections {projections} real {projections} imag 0'
    with tempfile.TemporaryDirectory(dir='.') as tmp:
        path = Path(tmp, 'repeated.cnf')
        with path.open('w') as f:
            if args.shown:
                f.write('c p show ' + '1 ' * args.shown + '0\n')
            f.write(f'p cnf 2 {args.count}\n')
            f.write('1 2 0\n' * args.count)
        for mode in args.modes:
            start = time.monotonic()
            cmd = [args.binary, str(path), str(args.fuel), mode]
            result = subprocess.run(cmd, capture_output=True, timeout=args.timeout, text=True)
            elapsed = time.monotonic() - start
            if result.returncode or result.stderr or result.stdout.strip() != expected:
                raise RuntimeError(f'{mode} expected {expected}, got {result!r}')
            print(f'{mode} passed {args.count} clauses, {args.shown} projection IDs, '
                  f'{elapsed:.3f}s', flush=True)


if __name__ == '__main__':
    main()

