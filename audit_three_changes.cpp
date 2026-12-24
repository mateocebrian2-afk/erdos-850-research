// Second implementation. Arithmetic progressions of inverses and discrete logs.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using V=vector<int>;
using I=int64_t;
const int periods[]={2,4,12,60,120,240,720};
const int depth=size(periods);
V primes;
constexpr int cutoff=100000;
// For each modulus, store only the indices of prime bases.
vector<V> idx,ord;
int inv[1442][1442];
bool prime(int p){
    for(int q=2;q*q<=p;++q) if(p%q==0) return false;
    return p>=2;
}
void init() {
    for(int p=2;p<=cutoff;++p) if(prime(p)) primes.push_back(p);
    for(int p:primes) {
        if(p<=1441) {
            inv[p][1]=1;
            for(int i=2;i<p;++i) inv[p][i]=p-(p/i)*inv[p][p%i]%p;
        }
        V pos(p);
        for(int g=1;g<p;++g) {
            int v=1,k=0;
            do {pos[v]=k++; v=I(v)*g%p;} while(v!=1);
            if(k==p-1) break;
        }
        V logs,orders;
        for(int a:primes){
            int t=pos[a%p];
            logs.push_back(t);
            orders.push_back((p-1)/gcd(p-1,t));
        }
        idx.push_back(move(logs));
        ord.push_back(move(orders));
    }
}
int indexOf(int p) {return lower_bound(primes.begin(),primes.end(),p)-primes.begin();}
struct Results {
    I sets=0, assignments=0, pass[depth]={}, remains=0;
};
struct Level {
    V external, linear;
};
struct Group {
    V p;
    vector<V> coeff;
    V mod;
    void impose(int q) {
        V logs;
        for(int b:p) logs.push_back(idx[indexOf(q)][indexOf(b)]);
        coeff.push_back(logs);
        mod.push_back(q-1);
    }
    bool check(int M,const V& x)const{
        for(size_t i=0;i<mod.size();++i)
            if(inner_product(x.begin(),x.end(),coeff[i].begin(),I(0))%gcd(M,mod[i]))return false;
        return true;
    }
    int residue(const V& x,int q)const{
        int r=1;
        for(size_t i=0;i<p.size();++i) {
            I u=p[i]%q;
            for(int j=x[i];j>0;j>>=1) {
                if(j&1) r=r*u%q;
                u=u*u%q;
            }
        }
        return r;
    }
};
struct Choice {
    V e,reciprocal,slopes;
    bool sq;
};
using Triple=array<V,3>;
struct Audit {
    V P;
    Results total;
    Level stage[depth];
    Group col[3];
    int two;
    void enumerate(int l,int j,const V& prior,V& digits,vector<Choice>& out)const{
        if(digits.size()<prior.size()){
            int k=digits.size();
            for(int e=prior[k]; e<periods[l]; e+=l?periods[l-1]:1) {
                digits.push_back(e);
                enumerate(l,j,prior,digits,out);
                digits.pop_back();
            }
            return;
        }
        auto& g=col[j];
        if(!g.check(periods[l],digits)) return;
        if(j==1 && two>=0 && two!=1 && g.residue(digits,4)!=(two==3?3:1)) return;
        Choice a{digits,{},{},true};
        for(int e:digits) if(e&1) a.sq=false;
        for(int p:stage[l].external) a.reciprocal.push_back(inv[p][g.residue(digits,p)-1]);
        for(int p:stage[l].linear) {
            int h=0;
            while(!count(col[h].p.begin(),col[h].p.end(),p)) ++h;
            a.slopes.push_back((p+j-h)*((g.residue(digits,p*p)-1)/p)%p);
        }
        out.push_back(move(a));
    }
    bool valid(int l,const Choice& a,const Choice& b,const Choice& c)const{
        for(size_t i=0;i<stage[l].external.size();++i) {
            int p=stage[l].external[i];
            int x=a.reciprocal[i],y=b.reciprocal[i],z=c.reciprocal[i];
            int ones=(x==0)+(y==0)+(z==0);
            if(ones==1) return false;
            if(ones==0 && (x==y || (x+z-2*y)%p)) return false;
        }
        for(size_t i=0;i<a.slopes.size();++i) {
            // The owner supplies a zero. The other two residues must coincide.
            int x=a.slopes[i], y=b.slopes[i], z=c.slopes[i];
            if((x^y^z)!=0) return false;
        }
        return true;
    }
    void descend(int l,const Triple& prev) {
        if(l==depth){++total.remains;return;}
        vector<Choice> options[3];
        for(int j=0;j<3;++j) {
            V prefix;
            enumerate(l,j,prev[j],prefix,options[j]);
            if(options[j].empty()) return;
        }
        for(auto& x:options[0]) for(auto& y:options[1]) for(auto& z:options[2]) {
            if(x.sq+y.sq+z.sq>=2 || !valid(l,x,y,z)) continue;
            ++total.pass[l];
            descend(l+1,{x.e,y.e,z.e});
        }
    }
    void process(int a,int b,int c,bool mixed){
        P={a,b,c};
        for(int l=0;l<depth;++l) {
            stage[l].external.clear(); stage[l].linear.clear();
            for(int p:primes) {
                if(p>1441) break;
                if(p==2) continue;
                bool owner=count(P.begin(),P.end(),p);
                int period=owner ? p*(p-1) : p-1;
                if(periods[l]%period==0 && (l==0 || periods[l-1]%period))
                    (owner?stage[l].linear:stage[l].external).push_back(p);
            }
        }
        ++total.assignments;
        two=mixed ? 3 : (a==2 ? 0 : (b==2 ? 1 : (c==2 ? 2 : -1)));
        for(int j=0;j<3;++j) {
            col[j]=Group{};
            col[j].p={P[j]};
        }
        if(mixed) col[0].p.push_back(2);
        Triple prev;
        for(int j=0;j<3;++j) {
            prev[j].resize(col[j].p.size());
            for(int p:P) if(p>2&&!count(col[j].p.begin(),col[j].p.end(),p))
                col[j].impose(p);
        }
        descend(0,prev);
    }
};
int main(){
    init();
    Audit pure,mixed;
    I pairs=0;
    int n=primes.size();
    for(int k=2;k<n;++k) {
        // Split k-th prime minus one into all ordered coprime factors.
        // Put the first order's prime-power blocks on the left,
        // and all unused blocks on the right, for a unique split.
        int r=primes[k], rest=r-1;
        V blocks;
        for(int d=2;d<=rest;++d) if(rest%d==0){
            int t=1;
            while(rest%d==0){rest/=d; t*=d;}
            blocks.push_back(t);
        }
        vector<V> masks(1<<blocks.size());
        for(int i=0;i<k;++i) {
            int mask=0;
            for(size_t h=0;h<blocks.size();++h)
                if(gcd(ord[k][i],blocks[h])>1) mask|=1<<h;
            masks[mask].push_back(i);
        }
        for(size_t m=0;m<masks.size();++m) for(size_t t=0;t<m;++t)
        if(!(m&t)) for(int i:masks[m]) for(int j:masks[t]){
            ++pairs;
            int id[]={i,j,k};
            bool good=true;
            for(int u:id) for(int v:id) if(v!=u)
                for(int w:id) if(w!=u) for(int z:id) if(z!=v)
                    if(gcd(ord[w][u],ord[z][v])>1) good=false;
            if(!good) continue;
            ++pure.total.sets;
            for(int center:id) {
                V ends;
                for(int h:id) if(h!=center) ends.push_back(primes[h]);
                pure.process(ends[1],primes[center],ends[0],false);
            }
        }
    }
    for(int j=1;j<n;++j) for(int i=1;i<n;++i) if(j!=i) {
        int b=ord[j][i];
        if(!(b&1) || primes[i]%4!=3 || gcd(b,ord[i][0])>1 || gcd(b,ord[j][0])>1) continue;
        ++mixed.total.sets;
        mixed.process(primes[j],primes[i],2,true);
    }
    cout<<"limit "<<cutoff<<" primes "<<n<<" triples "<<I(n)*(n-1)*(n-2)/6
        <<" coprime_at_largest "<<pairs<<endl;
    cout<<"type candidates assignments";
    for(int m:periods) cout<<" M"<<m;
    cout<<" unresolved"<<endl;
    for(auto* s:{&pure,&mixed}){
        auto& c=s->total;
        cout<<(s==&pure?"pure":"mixed")<<" "<<c.sets<<" "<<c.assignments;
        for(auto v:c.pass) cout<<" "<<v;
        cout<<" "<<c.remains<<endl;
    }
    return pure.total.remains || mixed.total.remains;
}
