// Changing prime obstruction. Enumerate signed exponent CLASSES only.
// Compile with a C++17 compiler. No floating point and no external dependencies.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using List = vector<int>;
using State = array<List,3>;
constexpr int M[] = {2,4,12,60,120,240,720,1440,15840};
constexpr int levels=size(M);
List primes, field[levels];
int power(int64_t a,int e,int p) {
    int b=1;
    while(e) {
        if(e%2) b=b*a%p;
        a=a*a%p;
        e/=2;
    }
    return b;
}

struct Counts {
    int64_t sets=0, assignments=0, survivors=0;
    int64_t lifted[levels]={};
};
struct Candidate {
    List digits, value;
    bool square;
};
struct Sieve {
    Counts stats;
    List S;
    State base;
    List aux[levels], shared[levels];

    bool possible(int j, int m, const List& e, List& values, int l) const {
        auto evaluate = [&](int p) {
            int v=1;
            for(size_t h=0;h<e.size();++h)
                v=int64_t(v)*power(base[j][h],e[h],p)%p;
            return v;
        };
        for(int p:S) {
            if(p==2 || count(base[j].begin(),base[j].end(),p)) continue;
            // A correction by m-th powers has exponent dividing (p-1)/gcd(m,p-1).
            if(power(evaluate(p),(p-1)/gcd(m,p-1),p)!=1) return false;
        }
        if(j==1 && S.front()==2 && base[1].front()!=2) {
            bool both=base[0].front()==2 && base[2].front()==2;
            if(evaluate(4)!=(both?3:1)) return false;
        }
        for(int p:aux[l]) values.push_back(evaluate(p));
        for(int p:shared[l]) {
            bool own=count(base[j].begin(),base[j].end(),p);
            values.push_back(own ? 0 : evaluate(p*p));
        }
        return true;
    }

    bool compatible(int l,const List& a,const List& b,const List& c) const {
        size_t i=0;
        for(int p:aux[l]) {
            int u=a[i],v=b[i],w=c[i];
            ++i;
            if((u==v && u!=1)||(u==w && u!=1)||(v==w && v!=1)) return false;
            if((2*u*w-u*v-w*v-u-w+2*v)%p) return false;
        }
        for(int p:shared[l]) {
            int u=a[i],v=b[i],w=c[i];
            ++i;
            // 0 is a marker for the unique owner of p.
            int error = !u ? v-1-2*(w-1) : (!v ? u+w-2 : 2*(u-1)-(v-1));
            if(error%(p*p)) return false;
        }
        return true;
    }
    bool visit(int l,const State& previous) {
        if(l==levels) return true;
        int m=M[l],step=l?M[l-1]:1;
        array<vector<Candidate>,3> table;
        for(int j=0;j<3;++j) {
            int choices=1;
            for(size_t h=0;h<base[j].size();++h) choices*=m/step;
            for(int code=0;code<choices;++code) {
                Candidate r{previous[j],{},true};
                int k=code;
                for(int& e:r.digits) {
                    e+=step*(k%(m/step));
                    k/=m/step;
                    if(e%2) r.square=false;
                }
                if(possible(j,m,r.digits,r.value,l)) table[j].push_back(move(r));
            }
            if(table[j].empty()) return false;
        }
        for(const auto& a:table[0]) for(const auto& b:table[1]) for(const auto& c:table[2]) {
            if(a.square+b.square+c.square>1) continue;
            if(!compatible(l,a.value,b.value,c.value)) continue;
            ++stats.lifted[l];
            if(visit(l+1,{a.digits,b.digits,c.digits})) return true;
        }
        return false;
    }
    void assign(size_t i) {
        if(i<S.size()) {
            for(int t=0;t<(S[i]==2?4:3);++t) {
                for(int j=0;j<3;++j) if(t==j||(t==3 && j!=1)) base[j].push_back(S[i]);
                assign(i+1);
                for(int j=0;j<3;++j) if(t==j||(t==3 && j!=1)) base[j].pop_back();
            }
            return;
        }
        State initial;
        for(int j=0;j<3;++j) {
            if(base[j].empty()) return;
            initial[j].resize(base[j].size());
        }
        ++stats.assignments;
        if(visit(0,initial)) {
            ++stats.survivors;
            cout<<"unresolved";
            for(const auto& g:base) {cout<<" |"; for(int p:g) cout<<" "<<p;}
            cout<<'\n';
        }
    }
    void choose(int start,int remaining,int limit,bool product) {
        if(remaining>0) {
            for(int i=start;i<int(primes.size()) && primes[i]<=limit;++i) {
                S.push_back(primes[i]);
                choose(i+1,remaining-1,product ? limit/primes[i] : limit,product);
                S.pop_back();
            }
            return;
        }
        ++stats.sets;
        for(int l=0;l<levels;l++) {
            aux[l].clear();
            shared[l].clear();
            for(int p:field[l]) if(!count(S.begin(),S.end(),p)) aux[l].push_back(p);
            for(int p:S) if(p>2 && M[l]%(int64_t(p)*(p-1))==0 &&
                           (l==0 || M[l-1]%(int64_t(p)*(p-1)))) shared[l].push_back(p);
        }
        assign(0);
    }
};
int main() {
    const int top=100000;
    vector<bool> ok(top+1,true);
    for(int p=2;p<=top/6;++p) if(ok[p]) {
        primes.push_back(p);
        for(int i=p+p;i<=top/6;i+=p)ok[i]=false;
        if(p>2 && p<=1441) for(int l=0;l<levels;l++) if(M[l]%(p-1)==0) {
            field[l].push_back(p);
            break;
        }
    }
    int64_t left=0;
    for(bool product : {false,true}) {
        cout<<(product ? "size product" : "size limit")<<" sets assignments";
        for(int m:M) cout<<" M"<<m;
        cout<<" unresolved"<<endl;
        vector<pair<int,int>> ranges={{3,251},{4,47},{5,23},{6,17},{7,17}};
        if(product) ranges={{3,top},{4,top},{5,top},{6,top}};
        for(auto [f,limit]:ranges) {
            Sieve v;
            v.choose(0,f,limit,product);
            const auto& c=v.stats;
            cout<<f<<" "<<limit<<" "<<c.sets<<" "<<c.assignments;
            for(auto n:c.lifted) cout<<" "<<n;
            cout<<" "<<c.survivors<<endl;
            left+=c.survivors;
        }
    }
    return left!=0;
}
