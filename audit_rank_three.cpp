// Independent check using factor tables, explicit orders and Cartesian products.
#include <cstdint>
#include <cstdio>
#include <algorithm>
#include <vector>
#include <numeric>
using namespace std;
using Long = int64_t;
const int N=1000000;
const int moduli[]={2,4,12,36,72,360,720,1440,4320,21600,43200,302400};
constexpr int L=size(moduli);
int factor[N+2];
vector<int> fields[L];
vector<unsigned char> square[N+2];
Long examined[L], inputs, partitions, remains;
using V=vector<int>;

int mpow(int a,int e,int p) {
    if (!e) return 1;
    Long h=mpow(a,e/2,p);
    return int(h*h%p*(e%2?a:1)%p);
}
V support(int n) {
    V a;
    while(n!=1) {
        int f=factor[n];
        a.push_back(f);
        while(n%f==0) n/=f;
    }
    return a;
}
int order(int a,int p) {
    int t=p-1;
    for(int q:support(t))
        while(t%q==0 && mpow(a,t/q,p)==1) t/=q;
    return t;
}

struct Row { V digits, values; };
struct Product {
    V primes, check, orders;
    int start;
    void init(V generators,V conditions,int multiplier) {
        primes=generators;
        check=conditions;
        start=multiplier;
        for(int p:check) {
            int o=1;
            for(int q:primes) o=lcm(o,order(q,p));
            orders.push_back(o);
        }
    }
    int value(const V& e,int p) const {
        Long z=start;
        for(size_t j=0;j<e.size();++j)
            z=z*mpow(primes[j],e[j],p)%p;
        return int(z);
    }
    vector<Row> expand(const V& old,int l,const V& local,bool forbidSquare) const {
        int M=moduli[l], step=l ? moduli[l-1]:1, base=M/step;
        int count=1;
        for(size_t j=0;j<old.size();++j) count*=base;
        vector<Row> possible;
        for(int code=0;code<count;++code) {
            V e=old;
            int k=code;
            for(int& x:e) { x+=step*(k%base); k/=base; }
            if(forbidSquare && none_of(e.begin(),e.end(),[](int j){return j%2;})) continue;
            if(value(e,8)!=start) continue;
            bool ok=true;
            for(size_t j=0;j<check.size() && ok;++j) {
                int p=check[j], t=orders[j]/gcd(orders[j],M);
                ok=mpow(value(e,p),t,p)==1;
            }
            if(!ok) continue;
            Row r{e,{}};
            for(int p:local) r.values.push_back(value(e,p));
            possible.push_back(move(r));
        }
        return possible;
    }
};
struct Verify {
    Product odd,even;
    int u;
    bool exact;
    V local[L];
    bool good(int l,const V& x,const V& y) const {
        for(size_t i=0;i<local[l].size();++i) {
            int p=local[l][i];
            // Reconstruct k^2 Q and k^2 Z via the *product* of X-1 and Y-1.
            Long a=x[i]-1,b=y[i]-1;
            if(a==b) {
                if(a!=0) return false;
            } else {
                int q=int((a+b)%p), z=int((q+2*a*b)%p);
                if(!q||!z||!square[p][z]||square[p][q]!=square[p][u%p]) return false;
            }
        }
        return true;
    }
    bool visit(int l,const V& a,const V& b) const {
        if(l==L) return true;
        auto left=odd.expand(a,l,local[l],exact);
        if(left.empty()) return false;
        auto right=even.expand(b,l,local[l],false);
        examined[l]+=Long(left.size())*right.size();
        for(auto& x:left) for(auto& y:right)
            if(good(l,x.values,y.values) && visit(l+1,x.digits,y.digits)) return true;
        return false;
    }
    void run(int U,bool sq,const V& a,const V& b) {
        ++partitions;
        u=U;
        exact=sq;
        auto ca=support(U),cb=ca;
        ca.insert(ca.end(),b.begin(),b.end());
        cb.insert(cb.end(),a.begin(),a.end());
        odd.init(a,ca,1);
        even.init(b,cb,2);
        for(int l=0;l<L;l++) for(int p:fields[l])
            if(U%p && count(a.begin(),a.end(),p)==0 && count(b.begin(),b.end(),p)==0)
                local[l].push_back(p);
        if(visit(0,V(a.size()),V(b.size()))) { ++remains; printf("open %d\n",U); }
    }
};

int main() {
    for(int p=2;p<=N+1;++p)
        if(!factor[p]) for(int i=p;i<=N+1;i+=p) factor[i]=p;
    for(int l=0;l<L;++l) for(int d=2;d<=moduli[l];d+=2) {
        int p=d+1;
        if(moduli[l]%d || factor[p]!=p || !square[p].empty()) continue;
        fields[l].push_back(p);
        square[p].resize(p);
        for(Long i=1;i<=p/2;++i) square[p][i*i%p]=1;
    }
    vector<bool> ok(N+1,true), sq(N+1,false);
    for(int p=2;p<=N;++p) {
        if(factor[p]==p && p%8!=1 && p%8!=3)
            for(int j=p;j<=N;j+=p) ok[j]=false;
        if(Long(p)*p<=N) sq[p*p]=true;
    }
    for(int u=2;u<=N;++u) if(ok[u] && u%8==1) {
        ++inputs;
        for(int n:{u+1,u-1}) {
            V gen;
            for(int p:support(n)) if(p%4==1) gen.push_back(p);
            int limit=1<<gen.size();
            for(int left=1;left<limit;++left)
                for(int right=limit-1-left;right;right=(right-1)&(limit-1-left)) {
                    V a,b;
                    for(size_t j=0;j<gen.size();++j) {
                        if(left>>j&1) a.push_back(gen[j]);
                        if(right>>j&1) b.push_back(gen[j]);
                    }
                    Verify v;
                    v.run(u,sq[u],a,b);
                }
        }
    }
    printf("bound %d candidates %lld assignments %lld\n",N,(long long)inputs,(long long)partitions);
    for(int l=0;l<L;++l)
        printf("period %d before auxiliary tests %lld\n",moduli[l],(long long)examined[l]);
    printf("unresolved %lld\n",(long long)remains);
    return remains!=0;
}
