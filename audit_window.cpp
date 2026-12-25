// Compare the modular fixed-point shortcut with exact roots on sampled blocks.
#define main sieve_driver
#include "window_sieve.cpp"
#undef main
int main() {
    int a,b,N;
    U tests=0;
    while(std::cin>>a>>b>>N) {
        Pair row(a,b,N);
        for(int s=std::max(16,row.start);s<row.stop;++s) {
            int k=std::min(16,(s+1)/2);
            U span=U(1)<<k;
            for(U x:{U(1)<<s, U(3)<<(s-1), (U(2)<<s)-span}) {
                Expansion e(x,s,k,a,b);
                for(U d:{U(0),U(1),span/3,span/2,span-1}) {
                    Z r=power(x+d,a)<<(64*b),y;
                    mpz_root(y.get_mpz_t(),r.get_mpz_t(),b);
                    U f=y.get_ui()>>48;
                    // At most one unit at this precision, including wraparound.
                    if(f==0 || f==65535) {
                        Z z;
                        mpz_fdiv_r_2exp(z.get_mpz_t(),y.get_mpz_t(),64);
                        if(z<(Z(1)<<47) || z>=(Z(1)<<64)-(Z(1)<<47))
                            assert(e.test(d));
                    }
                    if(f>=2 && f<=65533) assert(!e.test(d));
                    ++tests;
                }
            }
        }
    }
    assert(tests);
    std::cout<<"checked points "<<tests<<"\n";
}
