"""Feed known realizable starts through C++ and compare to Python Pell solutions."""
from math import prod
import subprocess
import sys
import verify_smaller as v
from odd_candidates import generate

N=10000
spf=v.sieve(N+2)
actual=[]
other=[]
for x in range(3,N,2):
    a,b=prod(v.sf(x,spf)),prod(v.sf(x+2,spf))
    actual.append((x,a,b,prod(v.support(x,spf))*prod(v.support(x+2,spf))))
    other.extend(generate(x,spf))
def execute(rows):
    data=''.join('%d %d %d %d\n'%t for t in rows)+f'0 {N} 0 0\n'
    r=subprocess.run([sys.argv[1],str(N)],input=data,text=True,capture_output=True,check=True)
    records=[tuple(map(int,t.split())) for t in r.stdout.splitlines()]
    assert records.pop()==(0,N,len(rows),len(records))
    return records
assert execute(actual)==actual
print('C++ positive controls retained',len(actual))
expected=[]
for x,F,G,R in other:
    A,B=v.fundamental(F*G,10000000)
    if A%2==0 and v.strip_smooth(A-1,v.support(x,spf)) and v.strip_smooth(A+1,v.support(x+2,spf)):
        expected.append((x,F,G,R))
assert execute(other)==expected
print('Python vs C++ candidate decisions',len(other),'retained',len(expected))
