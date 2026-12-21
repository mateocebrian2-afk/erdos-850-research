"""Verify contiguous extension using fixed-support residue filter and
Mateo's exact Pell tests. Asserts full coverage and zero unresolved."""
import argparse
from collections import Counter
import multiprocessing as mp
import support_residue_sieve as s
import verify_smaller as v

def block(interval):
    lo,hi=interval
    counts=s.run(lo,hi,pell=True,spf=spf,verbose=False)
    return lo,hi,counts

if __name__=='__main__':
    assert __debug__
    a=argparse.ArgumentParser()
    a.add_argument('--lo',type=int,default=10000001)
    a.add_argument('--hi',type=int,default=11000000)
    a.add_argument('--workers',type=int,default=6)
    a.add_argument('--block-size',type=int,default=100000)
    o=a.parse_args()
    assert 1<=o.lo<=o.hi and o.workers>0 and o.block_size>0
    spf=v.sieve(o.hi+2)
    tasks=[(lo,min(lo+o.block_size-1,o.hi)) for lo in range(o.lo,o.hi+1,o.block_size)]
    totals=Counter()
    last=o.lo-1
    with mp.get_context('fork').Pool(o.workers) as pool:
        for lo,hi,counts in pool.imap(block,tasks):
            assert lo==last+1 and counts['starts']==hi-lo+1
            last=hi
            totals.update(counts)
            print(lo,hi,sorted((k,n) for k,n in counts.items() if not k.startswith('modulus_')),flush=True)
    assert last==o.hi and totals['starts']==o.hi-o.lo+1
    print('TOTALS',sorted(totals.items()),flush=True)
    assert totals['final_unresolved']==0
    print('Verified all starts',o.lo,'through',o.hi,'without a partner height cutoff.',flush=True)
