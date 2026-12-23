// Odd two-prime multipliers at the endpoints. See TWO_ODD_POWERS.md.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
using Z=int64_t;
constexpr int limit=100000000;
vector<uint16_t> factor(limit+1); // odd n at index n/2, up to 2*limit+1
int v(Z n){assert(n>0);return __builtin_ctzll(n);}
int sg(Z n){assert(n%2);return n%4==1?1:-1;}
int u(Z n){return v(n-sg(n));}
Z power(Z a,Z b,Z l){
    Z x=1; a%=l;
    while(b){if(b%2)x=x*a%l; a=a*a%l; b/=2;}
    return x;
}
vector<int> aux;
bool prime(int n){return n>=3 && n%2 && !factor[n/2];}
vector<int> oddFactors(int n){
    vector<int> out;
    n>>=v(n);
    while(n>1){
        int l=factor[n/2]?factor[n/2]:n;
        out.push_back(l);
        do{n/=l;}while(n%l==0);
    }
    return out;
}
int orderV(int a,int l){
    Z x=power(a,(l-1)>>v(l-1),l);
    int h=0;
    while(x!=1){x=x*x%l;h++;assert(h<=v(l-1));}
    return h;
}
vector<int> orbit(int z,int start,int l){
    vector<int> a;
    int x=start;
    do{a.push_back(x);x=x*z%l;}while(x!=start);
    return a;
}
vector<bool> pool(vector<int> g,int base,int l){
    vector<bool> seen(l);
    vector<int> values={base};
    seen[base]=true;
    for(size_t i=0;i<values.size();i++)for(int x:g){
        int y=values[i]*(x%l)%l;
        if(!seen[y]){seen[y]=true;values.push_back(y);}
    }
    return seen;
}
map<int,Z> fixedK,lossQ,gainQ;
int byK(int p,int a,int q,int b,int K){
    if(u(p)<3 || (q%8!=1 && q%8!=3))return -1;
    int U=u(p)+v(a);
    if(u(q)+v(b)!=U)return -2;
    int s=u(K)-U;
    assert(s>0);
    int T=s+v(a),R=s+v(b);
    vector<int> C,D;
    for(int i:{1,-1}){
        auto &F=(i==1?C:D);
        for(int z:oddFactors(K+i))
            if(orderV(p,z)==T+1 && orderV(q,z)==R+1)F.push_back(z);
        if(F.empty())return -3;
    }
    for(int l:aux){
        if(K%l==0)continue;
        int x=power(p,1LL<<T,l),y=power(q,1LL<<R,l);
        vector<bool> pt(l);
        for(int z:orbit(x*x%l,x,l))pt[2*z%l]=true;
        auto left=pool(C,sg(K)==1?2:1,l),right=pool(D,sg(K)==1?1:2,l);
        bool ok=false;
        for(int z:orbit(y*y%l,y,l)){
            int m=K%l*z%l;
            if(!pt[(m*m+2*z-1)%l])continue;
            int k=K%l*((l+1)/2)%l;
            if(left[(1+k*(m+1))%l] && right[(1+k*(m-1))%l]){
                ok=true;break;
            }
        }
        if(!ok)return l;
    }
    cout<<"unresolved K "<<p<<" "<<a<<" "<<q<<" "<<b<<endl;
    return 0;
}
int byQ(int p,int a,int q,int r,int Q,bool gain){
    int A=v(a),U=u(p)+A, D=U-u(q);
    if(D<0 || (!gain && (u(p)<3 || (q%8!=1 && q%8!=3) || D>=v(r))))return -1;
    int sign=(sg(p)==-1 && a%2?-1:1)*(sg(q)==-1 && D==0?-1:1);
    vector<int> C,Dpool;
    for(int z:oddFactors(Q+1)){
        if(z==p)continue;
        int val=power(p,a,z);
        for(int i=0;i<2*r;i++){
            if((i%2)==(D==0)){
                if(val==1)C.push_back(z);
                if(val==z-1)Dpool.push_back(z);
            }
            val=Z(val)*q%z;
        }
    }
    if((sign==1?Dpool:C).empty())return -2;
    if(Q%4==1 && (sign==1?C:Dpool).empty())return -3;
    if(Q%4==3)(sign==1?C:Dpool).push_back(2);
    int T=gain?A+1:A+v(r)-D;
    Z step=1LL<<T;
    for(int l:aux){
        if(l==q || l==p)continue;
        int x=power(p,step,l), y=power(q,1LL<<D,l),pa=power(p,a,l);
        vector<bool> pt(l);
        for(int z:orbit(gain?x:x*x%l,gain?1:x,l))pt[2*z%l]=true;
        auto left=pool(C,sign==1?2:1,l);
        auto right=pool(Dpool,sign==1?1:2,l);
        bool ok=false;
        int ratio=gain?Q%l:power(Q,l-2,l);
        for(int z:orbit(y*y%l,y,l)){
            int m=pa*z%l;
            int k=m*ratio%l*((l+1)/2)%l;
            int val=gain?(2+(Q%l)*((m*m-1)%l))%l:(m*m-1+2*(Q%l))%l;
            if(!pt[val])continue;
            int c=(1+k*(m+1))%l, d=(1+k*(m-1))%l;
            if((c==0 && m!=1)||(d==0 && m!=l-1))continue;
            if(left[c] && right[d]){ok=true;break;}
        }
        if(!ok)return l;
    }
    cout<<"unresolved Q "<<p<<" "<<a<<" "<<q<<" "<<r<<" "<<gain<<endl;
    return 0;
}
void report(const char* label,map<int,Z> &m){
    Z total=0;
    cout<<label<<endl;
    for(auto [key,num]:m){cout<<key<<" "<<num<<endl;total+=num;}
    cout<<"total "<<total<<", unresolved "<<m[0]<<endl;
}
int main(){
    for(int i=3;i*i<=2*limit+1;i+=2)if(prime(i))
        for(int j=i*i;j<=2*limit+1;j+=2*i)
            if(!factor[j/2])factor[j/2]=i;
    for(int i=3;i<=499;i+=2)if(prime(i))aux.push_back(i);
    cout<<"Limit "<<limit<<endl;
    for(int q=3;q<=limit;q+=2)if(prime(q)){
        int r=1;
        for(Z Q=q;Q<=limit;Q*=q,r++){
            for(bool gain:{false,true}){
                if(!gain && r%2)continue;
                int n=gain?Q-2:2*Q-1;
                for(int p:oddFactors(n)){
                    int e=0;
                    while(n%p==0){n/=p;e++;}
                    if(e%2==0)(gain?gainQ:lossQ)[byQ(p,e/2,q,r,Q,gain)]++;
                }
            }
        }
    }
    report("gain Q",gainQ);report("loss Q",lossQ);
    // Enumerate the smaller prime first, both assignments.
    for(int p=3;p*p<=limit;p+=2)if(prime(p)){
        int a=1;
        for(Z P=p;P*p<=limit;P*=p,a++){
            for(int q=p+2;q*P<=limit;q+=2)if(prime(q)){
                int b=1;
                for(Z k=P*q;k<=limit;k*=q,b++){
                    fixedK[byK(p,a,q,b,k)]++;
                    fixedK[byK(q,b,p,a,k)]++;
                }
            }
        }
    }
    report("loss K",fixedK);
    assert(!fixedK[0] && !lossQ[0] && !gainQ[0]);
}
