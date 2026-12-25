"""Reproduce the two-variable part of HUNDRED_BOUND.md with python-flint."""
from check_strict_bound import verify

if __name__ == '__main__':
    verify(100,13,5352)
