"""Verify the unperturbed three-use crossing and the lower bound at its upper visibility endpoint."""
# version 0.10 - Integer polynomial signs checked against the exact transition using only standard Python.
import argparse
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import sys


def endpoint(num, den, sign):
    """Use the homogeneous forms at x = num**2 / den**2."""
    from tilted import certify
    top, bottom = num**2, den**2
    poly = sum(coeff * top**degree * bottom**(5-degree)
               for degree, coeff in enumerate((-81, -234, 195, 752, 776, 320)))
    divisor = 9 * bottom**2 * (bottom+3*top) * (16*top**2+23*top*bottom+9*bottom**2)
    assert sign*poly > 0 and divisor > 0
    probability = Fraction(3*(den-num), 4*den)
    base = [0,1,1,0,1,0,0,0]
    value = certify(probability, base, base[::-1])
    assert 2*value-1 == Fraction(poly, divisor)
    print("visibility", Fraction(num,den), "scaled polynomial", poly)
    return probability


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--test", action="store_true", required=True)
    parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    here = Path(__file__).resolve()
    sys.path.insert(0, str(here.parent))
    print("SHA256", sha256(here.read_bytes()).hexdigest())
    print("tilted.py SHA256", sha256(here.with_name("tilted.py").read_bytes()).hexdigest())
    above = endpoint(70481340058505, 10**14, -1)
    below = endpoint(70481340058506, 10**14, 1)
    assert above > below == Fraction(221389949561205, 10**15)
    print("PASS")


if __name__ == "__main__":
    main()
