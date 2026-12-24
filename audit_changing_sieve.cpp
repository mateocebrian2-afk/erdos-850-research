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
const int periods[]={2,4,12,60,120,240,720,1440,15840};
const int depth=size(periods);
V primes;
constexpr int cutoff=100000;
V dlog[cutoff/6+1];
int inv[1442][1442];
bool prime(int p){
    for(int q=2;q*q<=p;++q) if(p%q==0) return false;
    return p>=2;
}
void init() {
    for(int p=2;p<=cutoff/6;++p) if(prime(p)) {
        dlog[p].resize(p);
        if(p<=1441) primes.push_back(p);
        if(p<=1441) {
            inv[p][1]=1;
            for(int i=2;i<p;++i) inv[p][i]=p-(p/i)*inv[p][p%i]%p;
        }
        for(int g=1;g<p;++g) {
            int v=1,k=0;
            do {dlog[p][v]=k++; v=v*g%p;} while(v!=1);
            if(k==p-1) break;
        }
    }
}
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
        for(int b:p) logs.push_back(dlog[q][b%q]);
        coeff.push_back(logs);
        mod.push_back(q-1);
    }
    bool check(int M,const V& x)const{
        for(size_t i=0;i<mod.size();++i)
            if(inner_product(x.begin(),x.end(),coeff[i].begin(),0)%gcd(M,mod[i]))return false;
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
    void process(){
        ++total.sets;
        for(int l=0;l<depth;++l) {
            stage[l].external.clear(); stage[l].linear.clear();
            for(int p:primes) if(p!=2) {
                bool owner=count(P.begin(),P.end(),p);
                int period=owner ? p*(p-1) : p-1;
                if(periods[l]%period==0 && (l==0 || periods[l-1]%period))
                    (owner?stage[l].linear:stage[l].external).push_back(p);
            }
        }
        int countLabels=P.front()==2?4:3;
        for(size_t i=1;i<P.size();++i) countLabels*=3;
        for(int code=0;code<countLabels;++code) {
            int k=code;
            for(auto& g:col) g=Group{};
            two=-1;
            for(int p:P){
                int n=p==2?4:3, j=k%n;
                k/=n;
                if(p==2) two=j;
                if(j==3) {col[0].p.push_back(2); col[2].p.push_back(2);}
                else col[j].p.push_back(p);
            }
            if(col[0].p.empty()||col[1].p.empty()||col[2].p.empty()) continue;
            ++total.assignments;
            Triple prev;
            for(int j=0;j<3;++j) {
                prev[j].resize(col[j].p.size());
                for(int p:P) if(p>2&&!count(col[j].p.begin(),col[j].p.end(),p))
                    col[j].impose(p);
            }
            descend(0,prev);
        }
    }
};
int main(){
    init();
    cout<<"size limit sets assignments";
    for(int m:periods) cout<<" M"<<m;
    cout<<" unresolved"<<endl;
    for(auto [sizeS,limit]:vector<pair<int,int>>{{3,251},{4,47},{5,23},{6,17},{7,17}}) {
        Audit a;
        int n=upper_bound(primes.begin(),primes.end(),limit)-primes.begin();
        V bits(n); fill(bits.end()-sizeS,bits.end(),1);
        do {
            a.P.clear();
            for(int j=0;j<n;++j) if(bits[j]) a.P.push_back(primes[j]);
            a.process();
        } while(next_permutation(bits.begin(),bits.end()));
        auto& r=a.total;
        cout<<sizeS<<" "<<limit<<" "<<r.sets<<" "<<r.assignments;
        for(I x:r.pass) cout<<" "<<x;
        cout<<" "<<r.remains<<endl;
        if(r.remains) return 1;
    }
    cout<<"size product sets assignments";
    for(int m:periods) cout<<" M"<<m;
    cout<<" unresolved"<<endl;
    array<Audit,7> cases;
    for(int n=30;n<=cutoff;++n) {
        V p;
        int rest=n;
        for(int d=2;d*d<=rest;++d) if(rest%d==0) {
            rest/=d;
            if(rest%d==0) {rest=0;break;}
            p.push_back(d);
        }
        if(!rest) continue;
        if(rest>1) p.push_back(rest);
        if(p.size()<3) continue;
        if(p.size()>6 || p.back()>cutoff/6) return 2;
        auto& current=cases[p.size()];
        current.P=p;
        current.process();
    }
    for(int j=3;j<=6;++j) {
        auto& r=cases[j].total;
        cout<<j<<" "<<cutoff<<" "<<r.sets<<" "<<r.assignments;
        for(I x:r.pass) cout<<" "<<x;
        cout<<" "<<r.remains<<endl;
        if(r.remains) return 1;
    }
}
