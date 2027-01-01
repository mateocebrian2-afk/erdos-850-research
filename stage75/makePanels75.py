"""Generate adaptive covers for b=6m. The integer interval proof is in Lean.
Run with 'large' for m>=3, or 'small' for m=1,2. Outputs Lean source.
"""
import sys
from math import comb, gcd
from functools import lru_cache
from make75 import polynomials

P = 970000000000000
U = range(3, 16, 2)

@lru_cache(None)
def witness(u,j,k,small):
    A,B = polynomials(j,k,u)
    v = (B[0] & -B[0]).bit_length()-1
    norm = max(sum(map(abs,A)),sum(map(abs,B)))
    if not (0 < (B[0] >> v) < P and norm <= P**2 and 2*v <= 5*(j+k)):
        return None
    if not all((32**i*x) % 2**(v+1)==0 for i,x in enumerate(B) if i):
        return None
    if small and (2*norm>P*2**v or not all(32**i*x % 2**v==0 for i,x in enumerate(A))):
        return None
    for m in range(j+k+1):
        assert sum(x*y*comb(u,m-i-l) for i,x in enumerate(A) for l,y in enumerate(A)
                   if i+l<=m)==sum(x*B[m-i] for i,x in enumerate(B) if 0<=m-i<len(B))
    return v,A,B

def cover(u,m,cap):
    # m=0 denotes the continuous cover for every m>=3, scaled by m.
    b,e = 6*(m or 1),4*(m or 1)
    h = b+e
    z = h*u-1 if m else b*u+e*(u-1)
    lo,hi = (u+2)*b+int(bool(m)),cap-int(bool(m))
    pts = {d for d in range(lo,hi+1) if not m or gcd(d,6)==1}
    intervals = []
    for j in range(hi//h+1):
        for k in range((u-1)//2+int(bool(m)),hi//h+1):
            n = b*(j+k+1)
            if h*j+1>n:
                continue
            L = max(h*j+1, 2*(h*k+1)-z)
            R = 2*n+z-2*(h*k+1)
            if R>=L and R>=lo and L<=hi:
                intervals.append((L,R,j,k))
    pos,picks = lo,[]
    while pos<=hi:
        choices = sorted([(min(R,hi),-(j+k),L,R,j,k) for L,R,j,k in intervals
                          if L<=pos<=R and (m or R>pos)],reverse=True)
        for _,_,L,R,j,k in choices:
            if witness(u,j,k,bool(m)):
                picks.append((L,R,j,k))
                pts.difference_update(range(L,R+1))
                if R>=hi:
                    return sorted(pts),picks
                pos=R+int(bool(m))
                break
        else:
            assert m, "Gap in a continuous interval"
            pos+=1
    return sorted(pts),picks

def emit(u,m,cap):
    bad,picks = cover(u,m,cap)
    assert not bad or (m==1 and u==3)
    b,e = (str(6*m),str(4*m)) if m else ('(6*m)','(4*m)')
    mid = '' if m else 'm '
    limit = str(cap) if m else str(cap)+'*m'
    conclusion = 'False' if not bad else str(min(bad))+' ≤ d'
    print(f'\ntheorem panel{m}u{u} {{p q a c d t {mid}r : ℕ}}')
    print(f'    (h : (p,q,a,{b},c,d,t,{u},r) ∈ Family850)')
    print(f'    (hpmin : 970000000000000<p) (hca : c<a) (hh : 2^a≤p^{e})')
    if not m:
        print('    (hm : 3≤m)')
    print(f'    (hl : ({u}+2)*{b}<d) (hu : d<{limit})',end='')
    if m:
        print(' (_hres : d%6=1 ∨ d%6=5)',end='')
    print(f' : {conclusion} := by')
    for i,(L,R,j,k) in enumerate(picks):
        v,A,B = witness(u,j,k,bool(m))
        scale = '' if m else '*m'
        print(f'  have cut{i} : d<{L}{scale} ∨ {R}{scale}<d := by')
        print('    by_contra! hblock')
        name='light75' if m else 'weighted75'
        print(f'    apply {name} (j:={j}) (k:={k}) (v:={v}) h hpmin hca (by decide) hh')
        print('      '+str(A))
        print('      '+str(B))
        print('      (by decide +kernel) <;> omega')
    print('  omega')

def main(small):
    print('import '+('Light75' if small else 'Weighted75'))
    print('namespace Stage75\nopen Cubic850\nset_option maxHeartbeats 0\nset_option maxRecDepth 8192')
    for m in ([1,2] if small else [0]):
        for u in U:
            S = 10*(m or 1)*u
            cap = max(150 if m else 50,S)+S
            cap = {(2,3):193,(1,3):153,(1,5):179,(1,7):205}.get((m,u),cap)
            emit(u,m,cap)
    print('\nend Stage75')

if __name__ == '__main__':
    assert len(sys.argv)==2 and sys.argv[1] in ('small','large')
    main(sys.argv[1]=='small')
