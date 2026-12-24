// Second computation. C++17 with GMP. Run with assertions enabled.
#include <gmpxx.h>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
#include <algorithm>
using namespace std;
using I=unsigned long;
using Z=mpz_class;
using W=__uint128_t;
static_assert(sizeof(I)==8);
#ifdef NDEBUG
#error Enable assertions
#endif
const Z S=Z(1)<<320;
const Z span=2*S/140000000+(Z(1)<<64);
Z logratio(I x,I y){
    // x >= y. Iterate upper approximations of powers of (x-y)/(x+y).
    Z a=x-y,b=x+y,h=S<<40,sum=0;
    for(I i=1;i<257;i+=2){
        h=(h*a+b-1)/b;
        sum+=(h+i-1)/i;
        h=(h*a+b-1)/b;
    }
    return 2*sum;
}
Z approx(I p){
    static const Z L=logratio(2,1);
    I k=1;while((1UL<<k)<p)++k;
    return (k*L-logratio(1UL<<k,p)+(Z(1)<<39))>>40;
}
// Compute order as a product of its primary parts.
I ord(I a,I p){
    I rem=p-1,answer=1;
    auto part=[&](I f){
        while(rem%f==0)rem/=f;
        I m=p-1;
        while(m%f==0)m/=f;
        Z v;
        mpz_powm_ui(v.get_mpz_t(),Z(a).get_mpz_t(),m,Z(p).get_mpz_t());
        while(v!=1){
            mpz_powm_ui(v.get_mpz_t(),v.get_mpz_t(),f,Z(p).get_mpz_t());
            answer*=f;
        }
    };
    for(I f=2;f*f<=rem;++f)if(rem%f==0)part(f);
    if(rem>1)part(rem);
    return answer;
}
// Sum floor((a*i+b)/m) for 0 <= i < n.
Z sumfloor(Z n,Z m,Z a,Z b){
    Z ans=0;
    for(;;){
        ans+=n*(n-1)/2*(a/m)+n*(b/m);
        a%=m;b%=m;
        Z h=n*a+b;
        if(h<m)return ans;
        n=h/m;b=h%m;swap(a,m);
    }
}
Z count_strip(const Z& n,const Z& a,const Z& b,const Z& w){
    return sumfloor(n,b,a,a+w)-sumfloor(n,b,a,a-w-1);
}
struct Count{
    I pairs=0,pass=0,points=0,close=0;
    void print(I p,I q){cout<<p<<" "<<q<<" "<<pairs<<" "<<pass<<" "<<points<<" "<<close<<endl;}
};
void test(const Z& err, Count& c){
    ++c.points;
    // Reject if 4/delta cannot be within 2^-22 of an integer.
    Z v=err>>208;
    if(v>=(Z(1)<<72)){
        W w=(W(mpz_getlimbn(v.get_mpz_t(),1))<<64)+v.get_ui();
        W r=(W(1)<<114)%w;
        if(min(r,w-r)>(w>>21))return;
    }
    ++c.close;
    // Exact distance test, no truncated bits.
    Z den=3*S*err,num=12*S*S+err*err;
    Z nearest=(2*num+den)/(2*den);
    assert((abs(nearest*den-num)<<60)>den);
}
void paircheck(I p,I q,const Z& P,const Z& Q,Count& c){
    ++c.pairs;
    I d=ord(p,q),e=ord(q,p);
    if(gcd(d,e)!=1)return;
    ++c.pass;
    const Z D=d*P,E=e*Q;
    assert(count_strip((Z(1)<<120)/d,D,E,(S>>160)+(Z(1)<<121))==0);
    assert(count_strip((Z(1)<<60)/d,D,E,(S>>80)+(Z(1)<<61))==0);
    Z M=(368000000000000UL*(Q+1)/S+10)/d;
    Z expected=count_strip(M,D,E,span);
    I before=c.points;
    // Last convergent h/k of D/E with k <= M.
    Z h0=0,k0=1,h=1,k=0,r=D,s=E;
    while(true){
        assert(s>0);
        Z a=r/s;
        if(k0+a*k>M)break;
        h0+=a*h;k0+=a*k;
        swap(h,h0);swap(k,k0);
        r%=s;swap(r,s);
    }
    Z drift=k*D-h*E;
    assert(M*abs(drift)<E);
    Z R=k*span/E+1;
    assert(R<(Z(1)<<31));
    Z rec;
    if(k>1)assert(mpz_invert(rec.get_mpz_t(),h.get_mpz_t(),k.get_mpz_t()));
    Z start=(-R*rec)%k;
    if(start<0)start+=k;
    for(long t=-R.get_si();t<=R.get_si();++t){
        Z i=start==0?k:start;
        start+=rec;
        if(start>=k)start-=k;
        Z j=(i*h-t)/k;
        Z gap=i*D-j*E;
        for(;i<=M;i+=k,j+=h,gap+=drift)if(abs(gap)<=span){
            assert(i*d>=200 && j*e>=200 && j*e<(Z(1)<<60));
            test(abs(gap),c);
        }
    }
    assert(expected==c.points-before);
}
int main(int argc,char** argv){
    I n=argc>1?stoul(argv[1]):1000,m=argc>2?stoul(argv[2]):1000000;
    assert(n>=3 && n<=m && m<=1000000);
    vector<I> primes;vector<Z> L;
    Count odd,dyadic;
    Z l2=approx(2);
    cout<<"p_max q_max pairs eligible points close"<<endl;
    for(I q=3;q<=m;q+=2){
        bool prime=true;
        for(I t=3;t*t<=q;t+=2)if(q%t==0){prime=false;break;}
        if(!prime)continue;
        Z l=approx(q);
        paircheck(2,q,l2,l,dyadic);
        if(q<=n){
            for(size_t i=0;i<primes.size();++i)paircheck(primes[i],q,L[i],l,odd);
            primes.push_back(q);L.push_back(l);
        }
    }
    odd.print(n,n);dyadic.print(2,m);
}
