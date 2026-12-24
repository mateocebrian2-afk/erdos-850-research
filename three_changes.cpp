// Changing prime obstruction. Enumerate signed exponent CLASSES only.
// Compile with a C++17 compiler. No floating point and no external dependencies.
#include <algorithm>
#include <array>
#include <map>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using List = vector<int>;
using State = array<List,3>;
constexpr int M[] = {2,4,12,60,120,240,720};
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
        if(j==1 && count(S.begin(),S.end(),2) && base[1].front()!=2) {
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
    void run(const List& labels, bool mixed) {
        S=labels;
        for(int j=0;j<3;++j) base[j]={S[j]};
        if(mixed) base[2].insert(base[2].begin(),2);
        for(int l=0;l<levels;l++) {
            aux[l].clear();
            shared[l].clear();
            for(int p:field[l]) if(!count(S.begin(),S.end(),p)) aux[l].push_back(p);
            for(int p:S) if(p>2 && M[l]%(int64_t(p)*(p-1))==0 &&
                           (l==0 || M[l-1]%(int64_t(p)*(p-1)))) shared[l].push_back(p);
        }
        State initial;
        for(int j=0;j<3;++j) initial[j].resize(base[j].size());
        ++stats.assignments;
        if(visit(0,initial)) {
            ++stats.survivors;
            cout<<"unresolved";
            for(const auto& g:base) {cout<<" |"; for(int p:g) cout<<" "<<p;}
            cout<<endl;
        }
    }
};
int order(int a,int p){
    int u=p-1, n=u;
    auto reduce=[&](int t){
        while(u%t==0 && power(a,u/t,p)==1) u/=t;
        while(n%t==0) n/=t;
    };
    for(int t=2;t*t<=n;++t) if(n%t==0) reduce(t);
    if(n>1) reduce(n);
    return u;
}
constexpr int top=100000;
int main() {
    vector<bool> ok(top+1,true);
    for(int p=2;p<=top;++p) if(ok[p]) {
        primes.push_back(p);
        for(int i=p+p;i<=top;i+=p) ok[i]=false;
        if(p>2 && p<=1441) for(int l=0;l<levels;l++) if(M[l]%(p-1)==0) {
            field[l].push_back(p);
            break;
        }
    }
    int n=primes.size();
    vector<List> ord(n,List(n));
    for(int i=0;i<n;++i) for(int j=0;j<n;++j)
        if(i!=j) ord[i][j]=order(primes[i],primes[j]);
    Sieve pure, mixed;
    int64_t pairs=0;
    for(int k=2;k<n;++k) {
        map<int,List> groups;
        for(int i=0;i<k;++i) groups[ord[i][k]].push_back(i);
        for(auto& [a,A]:groups) for(auto& [b,B]:groups) if(a<b && gcd(a,b)==1)
        for(int i:A) for(int j:B){
            ++pairs;
            int64_t u=lcm(int64_t(a),ord[i][j]),v=lcm(int64_t(b),ord[j][i]),w=lcm(int64_t(ord[k][i]),ord[k][j]);
            if(gcd(u,v)>1 || gcd(v,w)>1 || gcd(w,u)>1) continue;
            ++pure.stats.sets;
            List s={primes[i],primes[j],primes[k]};
            for(int t=0;t<3;++t){
                pure.run(s,false);
                rotate(s.begin(),s.begin()+1,s.end());
            }
        }
    }
    for(int i=1;i<n;++i) for(int j=1;j<n;++j) if(i!=j){
        if(primes[i]%4!=3 || ord[i][j]%2==0) continue;
        if(gcd(lcm(int64_t(ord[0][i]),ord[0][j]),ord[i][j])!=1) continue;
        ++mixed.stats.sets;
        mixed.run({2,primes[i],primes[j]},true);
    }
    cout<<"limit "<<top<<" primes "<<n<<" triples "<<int64_t(n)*(n-1)*(n-2)/6
        <<" coprime_at_largest "<<pairs<<endl;
    cout<<"type candidates assignments";
    for(int m:M) cout<<" M"<<m;
    cout<<" unresolved"<<endl;
    for(auto* s:{&pure,&mixed}){
        auto& c=s->stats;
        cout<<(s==&pure?"pure":"mixed")<<" "<<c.sets<<" "<<c.assignments;
        for(auto v:c.lifted) cout<<" "<<v;
        cout<<" "<<c.survivors<<endl;
    }
    return pure.stats.survivors || mixed.stats.survivors;
}
