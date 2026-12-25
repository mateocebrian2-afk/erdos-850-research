// Lattice points near rational powers. See SECANT_BOUND.md.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#ifdef NDEBUG
#error Assertions required
#endif
using U = uint64_t;
using I = int64_t;
using W = __uint128_t;
using Z = mpz_class;
static_assert(sizeof(unsigned long)==8);
constexpr int degree=6;
constexpr I Q=I(1)<<42;
constexpr U radius=U(1)<<38; // 2^-26 at scale 2^64
Z power(const Z& x, int n) {
    Z y;
    mpz_pow_ui(y.get_mpz_t(),x.get_mpz_t(),n);
    return y;
}
Z root(const Z& x, int n) {
    Z y;
    mpz_root(y.get_mpz_t(),x.get_mpz_t(),n);
    return y;
}
W low128(const Z& z) {
    Z t;
    mpz_fdiv_r_2exp(t.get_mpz_t(),z.get_mpz_t(),128);
    U low=t.get_ui();
    t >>= 64;
    return W(t.get_ui())<<64 | low;
}
struct Range {
    int a,b,s,k;
    U M,K,begin,end,B,T;
    Range(int aa,int bb,int bin,U step,U mod,int shrink=0):
        a(aa),b(bb),s(bin),M(step),K(mod) {
        assert(b<a && a<2*b && 34<=s && s<=58);
        U X=U(1)<<s;
        begin=X+(M+1-X%M)%M;
        end=2*X;
        if(b==22 || a==30) {
            Z top=root(Z(1)<<(b==22 ? 1044 : 1332),a);
            end=std::min(end,top.get_ui()+1);
        }
        if(a==38) {
            B=1;k=0;T=32768;
            int top=(a*(s+1)+b-1)/b;
            assert(2*M*T<=X && (power(Z(M*T),7)<<(top+36))<=power(Z(X),7));
            return;
        }
        assert(begin<end && M<=46 && K<=46);
        // F''/8 <= 1/B, checked at the left endpoint of the bin.
        Z scale=power(Z(X),2*b-a);
        auto curvature_ok=[&](U size) {
            return power(Z(a)*(a-b)*M*M*power(Z(size),3),b)<=scale*power(Z(8)*b*b*K,b);
        };
        k=0;
        while(k<15 && curvature_ok(U(2)<<k)) ++k;
        k-=shrink;
        assert(4<=k && k<=15);
        B=U(1)<<k;
        assert(curvature_ok(B));
        Z h=M*B;
        // |F'''|/3 <= 2^-28.
        assert(power((Z(a)*(a-b)*(2*b-a)*power(h,3))<<28,b)
               <=power(Z(3)*b*b*b*K,b)*power(Z(X),3*b-a));
        // |Taylor tail| <= 2^-34 on [0,T+1].
        int top=(a*(s+1)+b-1)/b;
        auto tail_ok=[&](U count) {
            Z span=h*(count+1);
            return 2*span<=X && (power(span,7)<<(top+36))<=power(Z(X),7);
        };
        T=4096;
        while(T>1 && !tail_ok(T)) T/=2;
        assert(tail_ok(T) && T>=8);
    }
};
struct Differences {
    std::array<W,degree+1> f;
    Differences(const Range& r,U x) {
        int bits=128-r.k;
        Z v=root(power(Z(x),r.a)<<(bits*r.b),r.b);
        Z c=v/r.K;
        std::array<W,degree+1> coefficients;
        coefficients[0]=low128((v-(Z(1)<<bits))/r.K);
        for(int j=1;j<=degree;++j) {
            c*=r.a-(j-1)*r.b;
            c*=r.M*r.B;
            c/=x*(j*r.b);
            coefficients[j]=low128(c);
        }
        // All operations on W are modulo 2^128.
        std::array<W,degree+1> values{};
        for(int i=0;i<=degree;++i)
            for(int j=degree;j>=0;--j) values[i]=values[i]*i+coefficients[j];
        for(int j=0;j<=degree;++j) {
            f[j]=values[0];
            for(int i=0;i<degree-j;++i) values[i]=values[i+1]-values[i];
        }
    }
    void advance() {
        for(int j=0;j<degree;++j) f[j]+=f[j+1];
    }
};
struct Counts {
    U blocks=0,visited=0,exact=0,close=0,hits=0;
#ifdef SECANT_AUDIT
    U target=0;
    bool found=false;
    void check(const Range&,U p) { if(p==target) found=true; }
#else
    void check(const Range& r,U p) {
        if(p>=r.end) return;
        ++exact;
        Z R=power(Z(p),r.a),q=root(R,r.b);
        for(int i=0;i<=1;++i,++q) {
            // Check even the weaker proximity condition without primality.
            if(mpz_fdiv_ui(q.get_mpz_t(),r.K)!=1) continue;
            Z gap=abs(power(q,r.b)-R);
            if((gap<<96)<R) {
                ++close;
                Z u=power(q,r.b);
                if(gap>=2 && (R-1)%q==0 && (u-1)%p==0) ++hits;
                #pragma omp critical
                std::cerr<<r.a<<" "<<r.b<<" "<<p<<" "<<q<<" "<<(R-1)%q<<" "<<(u-1)%p<<std::endl;
            }
        }
    }
#endif
    void scan(const Range& r,U x,const Differences& delta) {
        const auto& f=delta.f;
        const U base=U(f[0]>>(64-r.k));
        const U slope=U(f[1]>>64);
        const U curve=U(f[2]>>(65+r.k));
        const I H=base>>22, R=slope>>22, B=r.B;
        I prev=Q,rem=R,inv=0,den=1;
        while(rem>Q/B) {
            I q=prev/rem;
            I next=prev-q*rem, nextden=inv-q*den;
            prev=rem;rem=next;inv=den;den=nextden;
        }
        const I d=std::abs(den), c=den<0 ? -rem : rem;
        if(d==1) inv=0;
        assert(d>0 && d<=B && -d<inv && inv<d);
        // d*R = r0*Q + c. inv is the inverse of r0 modulo d.
        const I guard=d*(Q>>22);
        const I lower=d*H+std::min(I(0),c*B)-d*(Q/B)-guard;
        const I upper=d*H+std::max(I(0),c*B)+guard;
        const I first=(lower+3*Q-1)/Q-2, last=upper/Q;
        ++blocks;
        if(first>last) return;
        I offset=(-first*inv)%d;
        if(offset<0) offset+=d;
        for(I z=first;z<=last;++z) {
            for(I n=offset;n<B;n+=d) {
                ++visited;
                U y=base+slope*U(n)-curve*U(n*(B-n));
                if(y+radius<=2*radius) check(r,x+r.M*n);
            }
            offset-=inv;
            if(offset<0) offset+=d;
            if(offset>=d) offset-=d;
        }
    }
};
#ifndef SECANT_AUDIT
int main(int argc,char** argv) {
    assert(argc==2);
    int code=std::stoi(argv[1]);
    int a=(code==6 || code==10) ? 23 : code;
    assert(a==23 || a==30 || a==38);
    int b=a==23 ? (code==23 ? 22 : 15) : 23;
    U M=a==23 ? (code==23 ? 22 : code) : 46;
    U K=a==23 ? 46 : (a==38 ? 38 : 2);
    int stop=b==22 ? 46 : (b==15 ? 40 : (a==30 ? 45 : 42));
    std::cout<<"a b bin k T blocks visits exact close hits\n";
    for(int s=(a==23?34:36);s<stop;++s) {
        Range r(a,b,s,M,K);
        U steps=(r.end-r.begin+r.M-1)/r.M;
        U count=(steps+r.B-1)/r.B;
        U chunks=(count+r.T-1)/r.T;
        U blocks=0,visited=0,exact=0,close=0,hits=0;
        #pragma omp parallel for reduction(+:blocks,visited,exact,close,hits) schedule(static)
        for(U j=0;j<chunks;++j) {
            U x=r.begin+j*r.M*r.B*r.T;
            Differences delta(r,x);
            Counts cnt;
            U limit=std::min(r.T,count-j*r.T);
            if(a==38) {
                cnt.blocks=cnt.visited=limit;
                for(U i=0;i<limit;++i) {
                    U y=U(delta.f[0]>>64);
                    if(y+radius<=2*radius) cnt.check(r,x+i*r.M);
                    delta.advance();
                }
            } else for(U i=0;i<limit;++i) {
                cnt.scan(r,x+i*r.M*r.B,delta);
                delta.advance();
            }
            blocks+=cnt.blocks; visited+=cnt.visited; exact+=cnt.exact; close+=cnt.close; hits+=cnt.hits;
        }
        assert(blocks==count);
        std::cout<<a<<" "<<b<<" "<<s<<" "<<r.k<<" "<<r.T<<" "<<blocks<<" "<<visited<<" "<<exact<<" "<<close<<" "<<hits<<std::endl;
        assert(!hits);
    }
}
#endif
