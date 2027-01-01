from itertools import product
odd=(1,3,5,7)
pairs=[]
for s,t in product(odd,repeat=2):
    vals={(a,b):pow(s,a,8)*pow(t,b,8)%8 for a,b in product((0,1), repeat=2)}
    if 7 in vals.values() and any(v==1 and k!=(0,0) for k,v in vals.items()):
        pairs.append((s,t))
assert pairs==[(1,7),(7,1),(7,7)],pairs
assert 24+1==5**2 and 48+1==7**2
assert 2**5*7+2==2*113
assert all(113%i for i in range(2,11))
assert 2**7*31+2==3970 and 3970%5==0
assert all((2*(pow(31,a,5)+1))%5==4 for a in range(1,21))
print("Modulo-8 exact residue pairs:", pairs)
print("All finite exceptions rejected.")
