#include "dyadic_lift.hpp"

int main(int argc, char **argv){
    if(argc!=4) return 1;
    const bool loss=stoi(argv[1])==1;
    int low=stoi(argv[2]),high=stoi(argv[3]);
    long pairs=0,rows=0,small=0;
    int highest=0,largest=0;
    #pragma omp parallel for schedule(dynamic) reduction(+:pairs,rows,small) reduction(max:highest,largest)
#ifdef UNIT_GAP
    for(int d=2999;d>=1;d--){
        if(d%100==0)cerr<<"d "<<d<<endl;
#else
    for(int d=1;d<=2999;d++){
#endif
        if(loss && d%2)continue;
        for(int b=low;b<=high && b<=(loss?d-1:max(5,(2*d+5)/3));b+=2){
            ++pairs;
            int k=loss?d/b:(2*d+b)/(2*b);
            // Delta is used only in the gain row.
            int gap=min(b,2*b*(k+1)-2*d-b);
            int H=log_up(32LL*(d+b+1)*b*b);
            for(int s=loss?4:3; ;s+=loss?4:1){
                int B=loss?s+2*k+2:2*s+4*k+4;
                if(loss && s>max(16,2*k+3+log_up(b)))break;
                if(!loss && (s-1)*gap>=B)break;
                // A fixed successful j excludes the entire tail of s.
                int j=(s-3)/H;
                if(j>=3 && B+2<j*(s-2*log_up(b)))break;
                int lb=2*s+2*d*(s-1);
                int bits=min(lb,B+32);
                if(bits<B) bits=B;
                if(bits>lb) {
                    // In this small range use every extension below 2^B.
                    if(B-lb>15) throw logic_error("extension range");
                    bits=lb;
                }
                for(int e=-1;e<=(loss?-1:1);e+=2){
                    ++rows;
                    highest=max(highest,s);
                    largest=max(largest,bits);
                    mpz_class x=lift(d,b,s,e,loss,bits);
                    for(mpz_class p=x;mpz_sizeinbase(p.get_mpz_t(),2)<=size_t(B);p+=mpz_class(1)<<bits){
                        if(p<3)continue;
#ifdef UNIT_GAP
                        mpz_class fv,dv;
                        evaluate(fv,dv,p,d,b,s,e,loss,min(2*s+2*d*(int(mpz_sizeinbase(p.get_mpz_t(),2))-1),2*B));
                        if(!mpz_divisible_2exp_p(fv.get_mpz_t(),min(2*s+2*d*(int(mpz_sizeinbase(p.get_mpz_t(),2))-1),2*B))) continue;
#endif
                        ++small;
                        mpz_class T,q,r;
                        mpz_pow_ui(T.get_mpz_t(),p.get_mpz_t(),d);
                        mpz_pow_ui(q.get_mpz_t(),p.get_mpz_t(),b);
                        T<<=s;
                        r=(2*T+e)*(T+e);
                        if(loss)r+=q;else r=r*q+1;
                        if(mpz_popcount(r.get_mpz_t())==1){
                            cerr<<"survivor "<<s<<" "<<d<<" "<<b<<" "<<e<<" "<<p<<"\n";
                            throw logic_error("power of two");
                        }
                    }
                }
            }
        }
    }
    cout<<(loss?"loss":"gain")<<" b "<<low<<".."<<high<<" pairs "<<pairs<<" rows "<<rows
        <<" max_s "<<highest<<" max_bits "<<largest<<" direct "<<small<<" survivors 0\n";
}
