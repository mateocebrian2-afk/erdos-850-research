"""Reproduce the four polynomial checks in SECANT_BOUND.md."""
from check_equality import verify

if __name__=='__main__':
    verify(23,3,38,5,1596,0,29000,90000)
    verify(23,3,15,2,920,0,29000,44000,'secant_left')
    verify(23,3,15,2,920,0,49500,50500,'secant_middle')
    verify(23,3,15,2,920,0,55000,90000,'secant_right')
