"""Finite ranges for HALF_BOUND.md. Run with python-flint and assertions."""
from audit_quarter_bound import check
from flint import fmpz


def even():
    count=0
    for a in range(2498,12000):
        r=1<<a
        for b in range(1,8):
            floor=int(fmpz(r).root(b))
            assert floor**b<=r<(floor+1)**b
            count+=1
            for q in range(max(3,(floor-6)|1),floor+7,2):
                if (r-1)%q:
                    continue
                u=q**b
                h=abs(r-u)
                if h<2 or u>=3*r or r>=3*u:
                    continue
                # Both positions multiplied by 2/|j-i|.
                assert (u-1)%h or (2*(r-1))%(h*q)
    print('Even base, root intervals',count,'survivors 0',flush=True)


if __name__=='__main__':
    even()
    check(315,15,50)
    check(918,51,83)
    check(1344,84,1343)
