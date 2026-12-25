"""Finite ranges of THIRD_SUPPORT.md, checking both distances separately."""
from audit_cross import verify

if __name__=='__main__':
    verify(168,8,8)
    verify(189,9,9)
    verify(210,10,209)
    verify(1000,0,999)
