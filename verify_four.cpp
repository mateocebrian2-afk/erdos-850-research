// New check for adjacent gain at s=2. Reuse the generic root lift.
#include "dyadic_lift.hpp"

int main() {
    long rows=0, exact_three=0, exact_other=0;
    for (int d=1; d<=2999; ++d) {
        for (int b=1; b<=max(5,(2*d+5)/3); b+=2) {
            int k=(2*d+b)/(2*b), B=4*k+8;
            int gap=min(b,2*b*(k+1)-2*d-b);
            if (gap>=B) continue;
            for (int e : {-1,1}) {
                ++rows;
                // p=3. t>4+2d+b, so try a short necessary test first.
                mpz_class f, df;
                int test=min(64,4+2*d+b);
                evaluate(f,df,3,d,b,2,e,false,test);
                if (mpz_divisible_2exp_p(f.get_mpz_t(),test)) {
                    ++exact_three;
                    // Large enough to force the exact, unreduced evaluation.
                    evaluate(f,df,3,d,b,2,e,false,2*(d+b)+8);
                    if (mpz_popcount(f.get_mpz_t())==1) throw logic_error("p=3");
                }
                // Otherwise p=3 mod 8 gives p>=11.
                int precision=min(B+32,4+3*(2*d+b));
                mpz_class x=lift(d,b,2,e,false,precision);
                for (mpz_class p=x; p<(mpz_class(1)<<B); p+=mpz_class(1)<<precision) {
                    if (p<11) continue;
                    ++exact_other;
                    evaluate(f,df,p,d,b,2,e,false,(d+b)*B+8);
                    if (mpz_popcount(f.get_mpz_t())==1) throw logic_error("p>=11");
                }
            }
        }
    }
    cout<<"s=2 gain rows "<<rows<<" exact_three "<<exact_three
        <<" exact_other "<<exact_other<<" survivors 0\n";
}
