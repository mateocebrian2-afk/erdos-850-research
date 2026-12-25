"""Run the new polynomial checks for FULL_ORDERS.md with python-flint."""
from check_odd import verify as roots
from check_strict_bound import verify as large


if __name__ == '__main__':
    roots(3)
    roots(5)
    large(169,22,4056)
    large(269,35,6456)
