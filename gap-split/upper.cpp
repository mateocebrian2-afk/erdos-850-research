// g++ -O3 -march=native -std=c++17 -fopenmp upper.cpp -lgmpxx -lgmp -o upper
#include <gmpxx.h>
#include <bits/stdc++.h>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
using I=uint64_t;
using Z=__uint128_t;
struct Prime {I p,inv,top;};
vector<Prime> primes;
void init(){
 const I n=1<<22;
 vector<bool> seen(n);
 for(I p=2;p<n;p++)if(!seen[p]){
    I inv=1;
    if(p&1)for(int j=0;j<6;j++)inv*=2-p*inv;
    assert(p==2 || inv*p==1);
    primes.push_back({p,inv,~I(0)/p});
    for(I i=p*p;i<n;i+=p)seen[i]=1;
 }
}
I isqrt64(I n){
 I s=sqrt(double(n));
 while(Z(s)*s>n)--s;
 while(Z(s+1)*(s+1)<=n)++s;
 return s;
}
I radical(I x){
 I r=1;
 for(auto [p,inv,top]:primes){
    if(p>2642245 || p*p*p>x){
       I a=isqrt64(x);
       return r*(a*a==x?a:x);
    }
    if(p==2? x%2==0 : x*inv<=top){
       r*=p;
       do{x/=p;}while(x%p==0);
    }
 }
 abort();
}
using B=mpz_class;
static_assert(sizeof(unsigned long)==8);
B extract(B y, I d) {
    auto e=mpz_scan1(y.get_mpz_t(),0);
    y>>=e;
    I c=mpz_gcd_ui(nullptr,y.get_mpz_t(),d);
    y/=c;
    B t;
    assert(mpz_root(t.get_mpz_t(),y.get_mpz_t(),2) && mpz_fits_ulong_p(t.get_mpz_t()));
    I r=radical(t.get_ui());
    return B(c)*(r/std::gcd(c,r))*(e?2:1);
}
struct Stats{
    I solutions=0,records=0,alone=0,n1=0,n2=0,miss=0,checksum=0;
};
constexpr I mod=1000000007;
void test(const B& m,int h,int k,I d,Stats& st) {
    if(m<3 || mpz_sizeinbase(m.get_mpz_t(),2)>128)return;
    ++st.records;
    st.checksum=(st.checksum+mpz_fdiv_ui(m.get_mpz_t(),mod))%mod;
    B a=extract(m+h,d),b=extract(m+k,d),c=m-h-k;
    B r;
    mpz_lcm(r.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());
    if(r>=m){st.alone++;return;}
    if(mpz_even_p(c.get_mpz_t())){
        if(mpz_odd_p(r.get_mpz_t()))r*=2;
        c>>=mpz_scan1(c.get_mpz_t(),0);
    }
    bool power=false;
    for(size_t j=1;j<primes.size();j++){
        I p=primes[j].p;
        if(r>=m || (c>1 && r*p>=m)){++st.n1;return;}
        if(c==1)break;
        if(mpz_divisible_ui_p(c.get_mpz_t(),p)){
            r*=p;
            do c/=p; while(mpz_divisible_ui_p(c.get_mpz_t(),p));
            power=false;
        }
        if(!power && c>1 && r*p*p>=m){
            if(!mpz_perfect_power_p(c.get_mpz_t()) && r*c>=m){++st.n2;return;}
            power=true;
        }
    }
    ++st.miss;
    #pragma omp critical
    cerr<<"miss "<<m<<" "<<h<<" "<<k<<" "<<d<<" "<<r<<" "<<c<<endl;
}
void visit(unsigned d,unsigned root,Stats& st) {
    // At convergent u/v, u^2-dv^2 is the signed next complete denominator.
    unsigned m=0,den=1,a=root;
    bool positive=false;
    // For d>=5, a solution with u<2^129 has v<2^128.
    // It suffices to compute denominators until one overflows.
    Z v0=1,v1=0;
    B u,v,oldv=1;
    for(;;){
        if(d<5){
            oldv+=a*v; swap(oldv,v);
        } else {
            Z next;
            if(__builtin_mul_overflow(v1,Z(a),&next) ||
               __builtin_add_overflow(next,v0,&next))return;
            v0=v1; v1=next;
        }
        m=a*den-m;
        assert(m*m<d && (d-m*m)%den==0);
        den=(d-m*m)/den;
        if(positive && den==1)break;
        a=(root+m)/den;
        positive=!positive;
    }
    if(d>=5) v=(B(I(v1>>64))<<64)+I(v1);
    B square=1+d*v*v;
    assert(mpz_root(u.get_mpz_t(),square.get_mpz_t(),2) && v>0);
    const B twice=2*u;
    B before=1;
    while(mpz_sizeinbase(u.get_mpz_t(),2)<=129) {
        st.solutions++;
        test(u,-1,1,d,st);
        if(mpz_odd_p(u.get_mpz_t())) {
            B t=(u-1)/2;
            test(t,0,1,d,st); test(t+1,-1,0,d,st);
        }
        B next=twice*u-before;
        assert(next>u);
        swap(before,u); swap(next,u);
    }
}
int main(int argc,char** argv){
    unsigned n=argc>1?stoul(argv[1]):268435456;
    assert(n>=2 && n<=268435456);
    init();
    vector<bool> ok(n+1,true);
    for(I i=2;i*i<=n;i++)
        for(I j=i*i;j<=n;j+=i*i)ok[j]=false;
    constexpr unsigned block=128;
    vector<Stats> results(n/block+1);
    #pragma omp parallel for schedule(dynamic,1)
    for(unsigned j=0;j<=n/block;j++)
    for(unsigned d=max(2u,j*block);d<=n && d<(j+1)*block;d++)if(ok[d]){
        unsigned t=sqrt(double(d));
        assert(t*t<d && (t+1)*(t+1)>d);
        visit(d,t,results[j]);
    }
    Stats st;
    for(auto s:results){
        st.solutions+=s.solutions;st.records+=s.records;st.alone+=s.alone;
        st.n1+=s.n1;st.n2+=s.n2;st.miss+=s.miss;st.checksum=(st.checksum+s.checksum)%mod;
    }
    cout<<"D <= "<<n<<" | M < 2^128 | u < 2^129\n";
    cout<<"solutions "<<st.solutions<<" | records "<<st.records<<" | sum mod "<<mod<<" = "<<st.checksum<<"\n";
    cout<<"pair "<<st.alone<<" | third (one prime or direct) "<<st.n1<<" | third (cofactor bound) "<<st.n2<<" | unresolved "<<st.miss<<endl;
    assert(st.records==st.alone+st.n1+st.n2+st.miss);
    return st.miss!=0;
}
