// Primary search, C++17 and GMP
#include <gmpxx.h>
#include <vector>
#include <fstream>
#include <iostream>
#include <algorithm>
#include <numeric>
#include <cassert>
#ifdef NDEBUG
#error Keep assertions enabled
#endif
using namespace std;
using Z=mpz_class;
const unsigned long B=1UL<<24;
const Z start=Z(1)<<64;
vector<int> primes;
vector<int> factors(int n){
    vector<int> p;
    for(int l=2;l*l<=n;l++)if(n%l==0){
        p.push_back(l);
        while(n%l==0)n/=l;
    }
    if(n>1)p.push_back(n);
    return p;
}
struct Count{
    long long skip=0,lo=0,small=0,both=0,up=0,hits=0;
    void add(Count c){
        skip+=c.skip;lo+=c.lo;small+=c.small;
        both+=c.both;up+=c.up;hits+=c.hits;
    }
};
struct Input{int g,q,H;};
struct Row{
    int g,q,C,L;
    Z cap;
    Count cnt;
    vector<int> P;
    Z repeat(const Z& x,int limit){
        Z a=1;
        for(int p:primes){
            if(p>limit)break;
            if(!mpz_divisible_ui_p(x.get_mpz_t(),p*p))continue;
            Z w=x/p;
            while(mpz_divisible_ui_p(w.get_mpz_t(),p)){
                a*=p;w/=p;
            }
        }
        return a;
    }
    void upper(int j,const Z& n,int k,Z m,const Z& hi){
        if(j<(int)P.size()){
            Z a=n/g;
            if(mpz_divisible_ui_p(a.get_mpz_t(),P[j])){
                upper(j+1,n,k,m,hi);
            }else{
                for(;m<=hi;m*=P[j])upper(j+1,n,k,m,hi);
            }
            return;
        }
        for(;m<=hi;m*=q){
            if(m<=n||m-k<start||m-k>=cap||m-k>=8*B*(n-k))continue;
            ++cnt.up;
            Z z=1;
            for(int h=-1;h<=1;h++)if(h!=k){
                Z y=m+(h-k),x=n+(h-k);
                z*=y/gcd(y,x*x);
            }
            #pragma omp critical(detail)
            cerr<<"upper test n="<<n<<" m="<<m<<" k="<<k<<" Z="<<z<<"\n";
            if(z<=B){
                ++cnt.hits;
                cerr<<"Surviving test "<<n<<" "<<m<<" "<<k<<"\n";
            }
        }
    }
    void test(const Z& n){
        if(n<(1UL<<37))return;
        ++cnt.lo;
        bool ok=(n<32*B*C);
        if(!ok)for(int p:primes){
            if(p>C)break;
            int w=p*p,r=mpz_fdiv_ui(n.get_mpz_t(),w);
            if(r==1||r==2||r==w-1||r==w-2){ok=true;break;}
        }
        if(!ok)return;
        bool pass[5]={};
        for(int d:{-2,-1,1,2}){
            Z A=repeat(n+d,C);
            if(n<32*B*C*A*A)pass[2+d]=true;
        }
        if(!pass[0]&&!pass[1]&&!pass[3]&&!pass[4])return;
        ++cnt.small;
        for(int k=-1;k<=1;++k){
            int d=(k==1?-2:(k==0?-1:1)),e=(k==1?-1:(k==0?1:2));
            if(!pass[d+2]&&!pass[e+2])continue;
            if(g*n>=32*B*repeat(n+d,L)*repeat(n+e,L))continue;
            ++cnt.both;
            #pragma omp critical(detail)
            cerr<<"lower survivor g="<<g<<" q="<<q<<" n="<<n<<" k="<<k<<"\n";
            Z hi=8*B*(n+1)+1;
            if(hi>cap)hi=cap;
            upper(0,n,k,Z(g*q),hi);
        }
    }
    void walk(int j,Z n){
        if(j==(int)P.size())test(n);
        else for(;n<=cap;n*=P[j])walk(j+1,n);
    }
    Count run(Input in){
        g=in.g;q=in.q;
        C=8192/g;L=2*B/(g*g);
        int odd=3;
        while(gcd(odd,g)!=1)odd+=2;
        if(in.H<=64||(g%2==0&&2UL*odd*g*g>=4*B)){
            cnt.skip++;return cnt;
        }
        cap=Z(1)<<in.H;
        for(int p:factors(g))if(p!=q)P.push_back(p);
        reverse(P.begin(),P.end());
        walk(0,Z(g));
        return cnt;
    }
};
int main(){
    static_assert(sizeof(unsigned long)>=8);
    vector<bool> sieve(2*B/36+1,true);
    for(int p=2;p<(int)sieve.size();p++)if(sieve[p]){
        primes.push_back(p);
        if(p<1000)for(int a=p*p;a<(int)sieve.size();a+=p)sieve[a]=false;
    }
    ifstream f("caps.txt");
    vector<Input> rows;
    for(int g=2;g<4096;g++){
        auto pp=factors(g);
        if(pp.size()<2)continue;
        for(int q:pp){
            Input row;
            assert((f>>row.g>>row.q>>row.H)&&row.g==g&&row.q==q&&row.H>0);
            rows.push_back(row);
        }
    }
    assert(rows.size()==8911);
    Count c;
    #pragma omp parallel for schedule(dynamic)
    for(int j=0;j<(int)rows.size();j++){
        auto a=Row().run(rows[j]);
        #pragma omp critical
        c.add(a);
    }
    cout<<"rows "<<rows.size()<<" omitted "<<c.skip<<" lower "<<c.lo<<"\n";
    cout<<"one-position filter "<<c.small<<" two-position tests kept "<<c.both<<"\n";
    cout<<"upper tests "<<c.up<<" small products "<<c.hits<<"\n";
    assert(c.hits==0);
}
