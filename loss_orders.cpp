// Exact search over compressed exponents. Compile as in LOSS_ORDERS.md.
#include <cstdint>
#include <cassert>
#include <iostream>
#include <vector>
#include <algorithm>
#include <numeric>
#include <map>
#include <array>
#ifdef NDEBUG
#error Keep assertions enabled
#endif
using namespace std;
using Z=int64_t;
constexpr Z N=1000000000000LL;
int nu(Z x){assert(x>0);return __builtin_ctzll(x);}
Z mul(Z a,Z b,Z l){return (__int128)a*b%l;}
Z power(Z a,Z n,Z l){
    Z b=1;a%=l;
    while(n){if(n&1)b=mul(a,b,l);a=mul(a,a,l);n/=2;}
    return b;
}
vector<int> primes;
vector<Z> factors(Z n){
    vector<Z> ret;
    for(Z l:primes){
        if(l*l>n)break;
        if(n%l==0){
            ret.push_back(l);
            do{n/=l;}while(n%l==0);
        }
    }
    if(n>1)ret.push_back(n);
    return ret;
}
struct Local{
    int l;
    vector<bool> sq;
    vector<int> log; int period;
    Local(int n,Z z):l(n),sq(n),log(n,-1){
        for(int i=1;i<l;i++){
            sq[i*i%l]=true;
        }
        assert(z%l);
        int a=z%l;
        for(period=0;log[a]<0;period++){
            log[a]=period;
            a=a*(z%l)%l*(z%l)%l;
        }
    }
    int test(Z x,Z y,bool side)const{
        int k=(y-x+l)%l;
        if(!k){
            if(x!=1)return -1;
            if(side?(l%8!=1 && l%8!=7):(l%8!=1 && l%8!=3))return -1;
            return log[side?(l+1)/2:(l-1)/2];
        }
        Z inv=power(k,l-3,l); // k^(-2), including l=3
        int q=(x+y-2)*inv%l,p=(2*x*y-x-y)*inv%l;
        return side?(sq[p]?log[q]:-1):(sq[q]?log[p]:-1);
    }
};
struct Check{
    Z l,order;
    bool left;
};
struct Level{
    int M;
    vector<Check> checks;
    vector<Local> mods;
};
struct Side{
    vector<Z> g;
    Z base;
    vector<Z> exp;
    Z eval(Z l)const{
        Z x=base;
        for(size_t i=0;i<g.size();i++)x=mul(x,power(g[i],exp[i],l),l);
        return x;
    }
    Z order(Z l,int M)const{
        Z ord=l-1;
        for(Z a:factors(l-1))while(ord%a==0){
            bool ok=true;
            for(Z x:g)if(power(x,ord/a*M,l)!=1){ok=false;break;}
            if(!ok)break;
            ord/=a;
        }
        return ord;
    }
};
struct Stats{
    Z bases=0,pools=0,parities=0,sol=0;
    map<int,Z> tested;
    void print()const{
        cout<<"bases "<<bases<<" pools with c>=4 and >=2 odd primes "<<pools
            <<" parity assignments tested "<<parities<<" unresolved "<<sol<<endl;
        for(auto [m,n]:tested)cout<<"M "<<m<<" tested "<<n<<endl;
    }
} stats[2];
const int steps[]={2,4,12,36,72,360,720,1440,4320};
constexpr int depth=sizeof(steps)/sizeof(int);
struct Case{
    Z b,z; int j,w;
    bool side;
    vector<Z> pool;
    Side X{{},1,{}},Y{{},2,{}};
    array<Level,depth> stage;
    int built=0;
    void build(int idx){
        int M=steps[idx],m=steps[idx-1];
        Level &L=stage[idx];L.M=M;L.checks.clear();L.mods.clear();
        for(bool left:{true,false}){
            const auto &own=left?X:Y;
            auto others=(left?Y:X).g;
            others.push_back(b);
            for(Z l:others)L.checks.push_back({l,own.order(l,M),left});
        }
        for(int l:primes){
            if(l>M+1)break;
            if(M%(l-1)||(m%(l-1)==0 && !(l==3 && idx==1))||l==b)continue;
            if(find(X.g.begin(),X.g.end(),l)!=X.g.end())continue;
            if(find(Y.g.begin(),Y.g.end(),l)!=Y.g.end())continue;
            L.mods.emplace_back(l,z);
        }
        built=idx;
    }
    array<Z,depth> rem{},per{};
    array<bool,depth> hit{};
    bool test(int idx){
        auto &L=stage[idx];
        Z mod=1LL<<min(w,nu(L.M)+2);
        if(X.eval(mod)!=1 || Y.eval(mod)!=2)return false;
        if(nu(L.M)+2>w && (X.eval(2*mod)+Y.eval(2*mod))%(2*mod)!=3+mod)return false;
        for(auto c:L.checks)if(power((c.left?X:Y).eval(c.l),c.order,c.l)!=1)return false;
        Z r=rem[idx-1],s=per[idx-1];
        bool seen=hit[idx-1];
        for(auto &t:L.mods){
            Z x=X.eval(t.l),y=Y.eval(t.l);
            if(x==y){
                if(seen)return false;
                seen=true;
            }
            int a=t.test(x,y,side);
            if(a<0)return false;
            if((a-r)%gcd(s,Z(t.period)))return false;
            while(r%t.period!=a)r+=s;
            s=lcm(s,Z(t.period));
            assert(r<s && L.M%s==0);
        }
        rem[idx]=r;per[idx]=s;hit[idx]=seen;
        return true;
    }
    bool lift(int idx,size_t pos){
        if(idx==depth)return true;
        if(idx>built)build(idx);
        if(pos==0)stats[side].tested[steps[idx]]++;
        if(pos==X.exp.size()){
            if(X.eval(1LL<<min(w,nu(steps[idx])+2))!=1)return false;
            for(auto c:stage[idx].checks)if(c.left && power(X.eval(c.l),c.order,c.l)!=1)return false;
        }
        if(pos==X.exp.size()+Y.exp.size())return test(idx)&&lift(idx+1,0);
        auto &e=pos<X.exp.size()?X.exp[pos]:Y.exp[pos-X.exp.size()];
        Z save=e;
        for(e=save;e<steps[idx];e+=steps[idx-1])
            if(lift(idx,pos+1)){e=save;return true;}
        e=save;return false;
    }
    void assign(size_t i){
        if(i<pool.size()){
            assign(i+1);
            for(Side* s:{&X,&Y}){
                s->g.push_back(pool[i]);
                for(int e:{0,1}){
                    s->exp.push_back(e);
                    assign(i+1);
                    s->exp.pop_back();
                }
                s->g.pop_back();
            }
            return;
        }
        if(Y.g.empty()||find(X.exp.begin(),X.exp.end(),1)==X.exp.end())return;
        stats[side].parities++;
        for(bool left:{false,true}){
            const auto &own=left?X:Y;
            const auto &other=left?Y:X;
            if(power(own.eval(b),(b-1)/2,b)!=1)return;
            for(Z l:other.g)if(power(own.eval(l),(l-1)/2,l)!=1)return;
        }
        built=0;per[0]=1;
        if(lift(1,0)){
            stats[side].sol++;
            cout<<"OPEN "<<side<<" "<<b<<" "<<j;
            for(auto s:{X,Y}){
                cout<<" |";
                for(size_t i=0;i<s.g.size();i++)cout<<" "<<s.g[i]<<"^"<<s.exp[i];
            }
            cout<<endl;
        }
    }
};
int main(){
    vector<bool>sieve(1000002,true);
    for(int i=2;i<=1000001;i++)if(sieve[i]){
        primes.push_back(i);
        if(i<=1000)for(int j=i*i;j<=1000001;j+=i)sieve[j]=false;
    }

    for(Z b:primes){
        if(b==2||b%8==5)continue;
        Z z=b*b;
        for(int j=2;z<=N;j+=2){
            auto pool=factors(z+1);assert(pool[0]==2);pool.erase(pool.begin());
            for(int side=0;side<=1;side++){
                if(b%8==(side?7:3))continue;
                auto &st=stats[side];st.bases++;
                if(nu(z-1)<4)continue;
                if(pool.size()<2)continue;
                st.pools++;
                Case c{};c.b=b;c.j=j;c.z=z;c.w=nu(z-1);c.side=side;c.pool=pool;c.assign(0);
            }
            if(z>N/(b*b))break;
            z*=b*b;
        }
    }
    cout<<"bound "<<N<<endl;
    for(int side=0;side<=1;side++){
        cout<<(side?"q":"p")<<endl;stats[side].print();
    }
    assert(!stats[0].sol&&!stats[1].sol);
}
