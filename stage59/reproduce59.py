"""Reproduce the exact deterministic tables. No heuristic result is called EXCLUDED."""
import csv, subprocess, concurrent.futures, pathlib
def run(bin,args,out,task=None):
    with open(out,'w') as f:
        subprocess.run(['./'+bin,*map(str,args)],stdin=open(task) if task else None,stdout=f,check=True)
def many(xs):
    with concurrent.futures.ThreadPoolExecutor(8) as pool:list(pool.map(lambda x:run(*x),xs))
def main():
    for bin in ['sieve59','retry59']:
        subprocess.run(['g++','-O3','-std=c++17',bin+'.cpp','-o',bin],check=True)
    many([('sieve59',[300000,u,a,b,0,0],f'root_{u}_{a}.csv') for u in (3,9) for a,b in [(6,20),(21,60),(61,200),(201,60480)]])
    many([('sieve59',[500000,u,a,b,1,0],f'filtered_{u}_{a}.csv') for u in (3,9) for a,b in [(6,20),(21,60),(61,200),(201,60480)]])
    import glob
    front=[x for f in glob.glob('filtered_*.csv') for x in csv.DictReader(open(f)) if x['result']!='EXCLUDED']
    for u in (3,9):
        # Original case order for equal A is unimportant for mathematical coverage.
        # The shipped task files preserve the original deterministic order.
        if not all(pathlib.Path(f'task_{u}_{i}.txt').exists() for i in range(4)):
            xs=sorted((x for x in front if int(x['u'])==u),key=lambda x:int(x['A']))
            for i in range(4):
                with open(f'task_{u}_{i}.txt','w') as f:
                    for x in xs[i::4]:f.write(f"{u} {x['A']} {x['z']}\n")
    many([('sieve59',[300000,0,0,60480,1,0,11],f'ref11_{u}_{i}.csv',f'task_{u}_{i}.txt') for u in (3,9) for i in range(4)])
    subprocess.run(['python','audit59.py'],check=True)
    rows=list(csv.DictReader(open('frontier59.csv')))
    for i in range(8):
        with open(f'retrytask{i}.txt','w') as f:
            for x in rows[i::8]:f.write(f"{x['u']} {x['A']} {x['z']}\n")
    many([('retry59',[1000000,0,0,60480,1,0,1],f'retry_{i}.csv',f'retrytask{i}.txt') for i in range(8)])
    subprocess.run(['python','audit_retry59.py'],check=True)
if __name__=='__main__':main()
