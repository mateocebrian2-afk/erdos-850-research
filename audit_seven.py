"""Re-use the integer root audit of CROSS_ORDERS.md on the new ranges."""
from audit_cross import verify

if __name__ == '__main__':
    verify(36, 2, 3)
    verify(60, 4, 5)
    verify(133, 6, 12)
    verify(273, 13, 272)
    verify(650, 0, 649)
