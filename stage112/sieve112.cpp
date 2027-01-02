// Finite sieve for normalized differences in Erdos #850. C++17.
// All modular tests are necessary conditions. H bounds u,v only.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <map>
#include <tuple>
#include <vector>
using namespace std;
using i64 = int64_t;
using vec = vector<int>;
using triple = array<int,3>;
struct Level {int period; vec moduli;};
vector<Level> levels = {
    {2,{2,3}}, {4,{5}}, {12,{7,13}}, {60,{11,31,61}},
    {180,{19,37,181}}, {360,{41,73}}, {720,{17,241}}, {5040,{29,43,71,113,127,211,281,337,421}}, {5040,{}}
};
struct Totals {
    i64 eligible=0, finite=0, pairs=0, central=0, outer=0, patterns=0, survivors=0, capped=0;
    vector<i64> trials=vector<i64>(levels.size()), passed=trials;
} cnt;
int power(int a,int e,int m){
    int b=1;
    for(a%=m;e;e/=2,a=a*a%m) if(e%2) b=b*a%m;
    return b;
}
vector<pair<int,int>> factor(i64 n){
    vector<pair<int,int>> f;
    for(int p=2;i64(p)*p<=n;++p) if(n%p==0){
        int e=0;
        do{n/=p;++e;}while(n%p==0);
        f.emplace_back(p,e);
    }
    if(n>1) f.emplace_back(n,1);
    return f;
}
bool same(i64 x,i64 y){
    for(auto [p,e]:factor(x)){
        if(y%p) return false;
        while(y%p==0)y/=p;
    }
    return y==1;
}
bool finite_case(int u,int v){
    // From globalThree112, X^2=k(v-u)/(4v-ku).
    for(int k=124;k*u<4*v;++k){
        if(k%4 && k<1159)continue;
        ++cnt.finite;
        i64 a=i64(k)*(v-u), b=4*v-k*u;
        if(a%b) continue;
        i64 x=sqrt(a/b);
        if(x<2 || x*x!=a/b || 4*x*x*x%k)continue;
        i64 y=4*x*x*x/k;
        if(y<=x)continue;
        ++cnt.pairs;
        if(same(x-1,y-1)&&same(x,y)&&same(x+1,y+1))return true;
    }
    return false;
}
bool local(int u,int v,int p,int e){
    if(e%2) return false;
    int a=u-v;
    for(int i=0;i<e;++i)a/=p;
    if(p==2)return (u-a)%8==0;
    return power((u%p)*((a%p+p)%p)%p,(p-1)/2,p)==1;
}
bool three(int u,int v){
    if((2*u+v)%9) return false;
    for(int z=0;z<729;++z)if((z*z+4LL*u*v-1LL*u*u)%729==0)return true;
    return false;
}
// Positive exponents are represented by 1,...,m, including m for zero mod m.
// A prime base that vanishes mod the test prime stays zero for every lift.
struct Sieve {
    int u,v;
    bool use3;
    map<int,int> active;
    vector<pair<int,vec>> choices;
    vector<pair<int,int>> bases; // (prime,position)
    vec exps;
    triple s={1,1,1}, d={1,1,1}, w{};
    i64 fuel=5000000;
    // Congruences n_i=d_i at primes dividing u, or active on another row.
    // The t-th power of an unknown unit vanishes from the comparison
    // after raising to phi(m)/gcd(phi(m),t).
    struct Test {int m,phi;};
    array<vector<Test>,3> checks;
    array<vec,3> rows;
    array<vector<pair<int,int>>,3> forced;
    bool prepare(){
        for(auto& row:rows) row.clear();
        for(size_t j=0;j<bases.size();++j)rows[bases[j].second].push_back(j);
        for(int i=0;i<3;++i){
            checks[i].clear();
            forced[i].clear();
            for(auto [p,e]:factor(u)){
                int m=1;
                for(int l=0;l<e;++l)m*=p;
                checks[i].push_back({m,m/p*(p-1)});
            }
            for(int j=0;j<3;++j)if(j!=i){
                for(auto [p,e]:factor(i64(s[j])*d[j]))if(p!=2)checks[i].push_back({p,p-1});
            }
            if(rows[i].size()==1){
                int b=bases[rows[i][0]].first;
                for(auto [m,phi]:checks[i]){
                    int z=1,a=0,len=0;
                    do{
                        z=z*b%m;++len;
                        if(z==d[i]%m)a=len;
                    }while(z!=1 && len<=phi);
                    assert(len<=phi);
                    if(!a)return false;
                    for(auto [r,t]:forced[i])if((r-a)%gcd(len,t))return false;
                    forced[i].push_back({a,len});
                }
            }
        }
        return true;
    }
    bool row_ok(int i,int t){
        if(rows[i].size()==1){
            int e=exps[rows[i][0]];
            for(auto [r,h]:forced[i]) if((r-e)%gcd(h,t))return false;
        }else for(auto [m,phi]:checks[i]){
            int k=phi/gcd(phi,t);
            if(k==phi)continue;
            int n=1;
            for(int j:rows[i])n=n*power(bases[j].first,exps[j],m)%m;
            if(power(n,k,m)!=power(d[i],k,m))return false;
        }
        if(i!=1){
            // A central witness q has exact order a=e/2 in X.
            // Therefore Z_i - v is divisible by q^a but not q^(a+1).
            bool survives=false;
            for(auto [q,e]:active)if(s[1]%q==0){
                int h=1;
                for(int l=0;l<e/2;++l)h*=q;
                int m=h*q;
                int n=w[i]%m;
                bool fixed=true;
                int f=(q-1)/gcd(q-1,t);
                for(int j:rows[i]){
                    int b=bases[j].first;
                    n=n*power(b,exps[j],m)%m;
                    if(power(b,t*f,m)!=1)fixed=false;
                }
                int diff=power(n,f,m)-power(v,f,m);
                if(!fixed || (diff%h==0 && diff%m!=0))survives=true;
            }
            if(!survives)return false;
        }
        return true;
    }
    bool mod_test(int p){
        triple n={1,1,1},z{};
        for(size_t j=0;j<bases.size();++j){
            auto [q,i]=bases[j];
            n[i]=n[i]*power(q,exps[j],p)%p;
        }
        for(int i=0;i<3;++i){
            if(u%p==0 && n[i]!=d[i]%p)return false;
            z[i]=w[i]%p*n[i]%p;
        }
        if((z[0]+z[2]-2*z[1]-2*u)%p)return false;
        // Common X from Z0-Z2 = 2uX. At a degenerate prime try all X.
        auto ok=[&](int X){
            if((z[1]-v-i64(u)*(X*X-1))%p || (z[0]-v-i64(u)*X*(X+1))%p ||
               (z[2]-v-i64(u)*X*(X-1))%p)return false;
            int Y=-1;
            for(int i=0;i<3;++i){
                int a=(X+i+p-1)%p, b;
                if(!a) b=0;
                else{
                    if(!n[i] || d[i]%p==0)return false;
                    b=a*n[i]%p*power(d[i],p-2,p)%p;
                }
                int t=(b+p+1-i)%p;
                if(Y>=0 && t!=Y)return false;
                Y=t;
            }
            return true;
        };
        if(2*u%p) return ok((z[0]-z[2]+p)*power(2*u,p-2,p)%p);
        if(v%p==0 || p==2) {
            for(int X=0;X<p;++X) if(ok(X))return true;
            return false;
        }
        // p|u, so any X with Y=X works once n_i = d_i mod p.
        return true;
    }
    // When two rows are ready, eliminate X before branching on the third.
    bool pair_ok(size_t stage,size_t j){
        int missing=bases.back().second;
        for(int p:levels[stage].moduli){
            triple z=w;
            for(size_t k=0;k<=j;++k){
                auto [b,i]=bases[k];
                z[i]=z[i]*power(b,exps[k],p)%p;
            }
            if(missing==1){
                i64 a=z[0]-z[2];
                if((a*a-2LL*u*(z[0]+z[2]-2*v))%p)return false;
            }else{
                i64 a=z[2-missing]-z[1]-u;
                if((a*a-1LL*u*(z[1]+u-v))%p)return false;
            }
        }
        return true;
    }
    bool lift(size_t stage,size_t j){
        if(stage==levels.size() || fuel<0)return true;
        int old=stage?levels[stage-1].period:1;
        if(j<bases.size()){
            int r=exps[j];
            for(int e=r;e<=levels[stage].period;e+=old){
                exps[j]=e;
                int i=bases[j].second;
                if((j+1==bases.size() || bases[j+1].second!=i) && !row_ok(i,levels[stage].period))continue;
                if(j+1<bases.size() && bases[j+1].second==bases.back().second &&
                   i!=bases.back().second && !pair_ok(stage,j))continue;
                if(lift(stage,j+1))return true;
            }
            exps[j]=r;
            return false;
        }
        --fuel;
        ++cnt.trials[stage];
        for(int p:levels[stage].moduli) if(!mod_test(p))return false;
        ++cnt.passed[stage];
        if(stage+2==levels.size()){
            vec saved=exps;
            // Each active prime is tried separately at a period divisible
            // by the associated prime power h. Only one witness is needed.
            auto all=active;
            bool possible=false;
            for(auto [q,e]:all)if(s[1]%q==0){
                int h=1;
                for(int l=0;l<e/2;++l)h*=q;
                active={{q,e}};
                Level &last=levels.back();
                last.period=lcm(h,levels[stage].period);
                last.moduli.clear();
                for(int l=2;l<=80;l+=2){
                    int p=l*q+1;
                    if(last.period%(p-1)==0 && factor(p)[0].second==1 && factor(p).size()==1)
                        last.moduli.push_back(p);
                }
                if(lift(stage+1,0)){possible=true;break;}
                exps=saved;
            }
            active=all;
            return possible;
        }
        return lift(stage+1,0);
    }
    bool den(const vector<pair<int,int>>& f,size_t j){
        if(j<f.size()){
            auto [p,e]=f[j];
            int b=1;
            for(int t=0;t<e;++t)b*=p;
            for(int i=0;i<3;++i){
                if(s[i]%p==0)continue;
                if(p==2 && ((i==1 && (s[0]*s[2])%2==0) || (i!=1 && s[1]%2==0)))continue;
                d[i]*=b;
                if(den(f,j+1))return true;
                d[i]/=b;
            }
            return false;
        }
        for(int i=0;i<3;++i)w[i]=v/d[i];
        ++cnt.patterns;
        exps.assign(bases.size(),1);
        return prepare() && lift(0,0);
    }
    bool allocate(size_t j){
        if(j<choices.size()){
            auto &[p,where]=choices[j];
            if(allocate(j+1))return true; // this prime is unused
            for(int i:where){
                s[i]*=p;
                bases.emplace_back(p,i);
                if(allocate(j+1))return true;
                bases.pop_back();
                s[i]/=p;
            }
            return false;
        }
        if(s[1]==1 || s[0]==1 || s[2]==1 || s[0]>s[2])return false;
        // Reflect X,Y simultaneously to interchange the endpoints.
        if(!use3 && (s[0]==3 || s[2]==3))return false;
        bool a=false;
        for(auto [q,e]:active)if(s[1]%q==0)a=true;
        if(!a)return false;
        auto saved=bases;
        triple count{};
        for(auto b:bases)++count[b.second];
        sort(bases.begin(),bases.end(),[&](auto a,auto b){
            return make_pair(count[a.second],a.second)<make_pair(count[b.second],b.second);
        });
        bool ans=den(factor(v),0) || (!(v%2) && den(factor(v/2),0));
        bases=saved;
        return ans;
    }
    bool test(int U,int V){
        u=U;v=V;
        for(auto [p,e]:factor(abs(u-v))) if(local(u,v,p,e))active[p]=e;
        if(active.empty())return false;
        ++cnt.central;
        use3=three(u,v);
        auto E=factor(2*u+v);
        if(count_if(E.begin(),E.end(),[&](auto f){return f.first!=3||use3;})<2)return false;
        ++cnt.outer;
        for(auto [p,e]:E) choices.emplace_back(p,vec{0,2});
        for(auto [p,e]:factor(abs(u-v))){
            if(p==3) {
                for(auto &c:choices)if(c.first==3)c.second.push_back(1);
            } else choices.emplace_back(p,vec{1});
        }
        bool ans=allocate(0);
        if(fuel<0)++cnt.capped;
        return ans;
    }
};
int main(int argc,char**argv){
    int H=argc>1?stoi(argv[1]):128;
    if(H<2 || H>4096) return 2;
    for(auto &stage:levels) for(int p:stage.moduli){
        assert(stage.period%(p-1)==0 && factor(p).size()==1 && factor(p)[0].second==1);
    }
    for(int v=1;v<=H;++v)for(int u=1;u<=H;++u)if(u!=v && gcd(u,v)==1){
        ++cnt.eligible;
        if(finite_case(u,v)){cerr<<"Possible match "<<u<<'/'<<v<<'\n';return 1;}
        Sieve s;
        if(s.test(u,v)){
            ++cnt.survivors;
            if(cnt.survivors<=36)cout<<"Kept "<<u<<'/'<<v<<" fuel "<<s.fuel<<'\n';
        }
    }
    cout<<"H "<<H<<" eligible "<<cnt.eligible<<" finite "<<cnt.finite<<" integral "<<cnt.pairs
        <<" central "<<cnt.central<<" outer "<<cnt.outer<<" patterns "<<cnt.patterns
        <<" survivors "<<cnt.survivors<<" capped "<<cnt.capped<<"\n";
    for(size_t j=0;j<levels.size();++j)
        cout<<(j+1==levels.size() ? string("adaptive") : to_string(levels[j].period))<<" "<<cnt.trials[j]<<" "<<cnt.passed[j]<<"\n";
}
