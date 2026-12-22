// Independent scan of R(n)=rad(n(n+1)(n+2)) against n, for 1<=n<=X.
//
// Reduction (Arana, erdos850-criterion, criterion (2)): in any #850 pair x<y,
// every prime of y+i divides x+i, hence R(y) | y-x and R(y) <= y-x < y.
// So if R(n) >= n for all n <= X, every solution has y > X.
//
// Method (different from Arana's exact radical sieve): for each integer m
// accumulate w(m)=log(m/rad(m)) = sum over prime powers p^k | m, k>=2, of log p,
// using only primes p <= sqrt(X+2). Then
//   log(R(n)/n) = log((n+1)(n+2)) - w(n)-w(n+1)-w(n+2) - [n even] log 2.
// Every n with this estimate below log(C)+EPS is FLAGGED and decided exactly by
// trial division in 64/128-bit integers (EPS=1e-3 dominates the float error,
// which is < 2.5e-4 here: 3 accumulators, <=40 float additions each, sums <28). Output: all n with R(n) < C n, exactly.
//
// Build: g++ -O3 -march=native -fopenmp -o radical_ratio_scan radical_ratio_scan.cpp
// Run:   ./radical_ratio_scan X [C=5] [LO=1]   (scans LO<=n<=X; LO>1 allows resumable segments)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cmath>
#include <vector>
#include <algorithm>
#include <omp.h>
typedef uint64_t u64; typedef unsigned __int128 u128;

static std::vector<uint32_t> primes;

static u64 rad_trial(u64 m){
  u64 r=1;
  for(uint32_t p:primes){ if((u64)p*p>m) break; if(m%p==0){ r*=p; while(m%p==0) m/=p; } }
  if(m>1) r*=m;
  return r;
}

int main(int argc,char**argv){
  if(argc<2){fprintf(stderr,"usage: radical_ratio_scan X [C]\n");return 1;}
  u64 X=strtoull(argv[1],0,10); double C=argc>2?atof(argv[2]):5.0; u64 LO=argc>3?strtoull(argv[3],0,10):1; if(LO<1) LO=1;
  u64 top=X+2, lim=(u64)std::sqrt((double)top); while(lim*lim>top) lim--; while((lim+1)*(lim+1)<=top) lim++;
  { std::vector<char> c(lim+2,0); for(u64 i=2;i<=lim+1;i++) if(!c[i]){ primes.push_back(i); for(u64 j=i*i;j<=lim+1;j+=i) c[j]=1; } }
  std::vector<float> lp(primes.size()); for(size_t i=0;i<primes.size();i++) lp[i]=(float)std::log((double)primes[i]);
  const u64 SEG=1ULL<<21;
  const u64 SAMPLE=std::max<u64>(1000003,(X/10000)|1);
  const double EPS=1e-3, LC=std::log(C), L2=std::log(2.0);
  u64 nseg=(X-LO+1+SEG-1)/SEG, flagged=0, sampled=0; double minratio=1e300; u64 minn=0;
  std::vector<u64> hits;
  #pragma omp parallel
  {
    std::vector<float> w(SEG+2); u64 fl=0; std::vector<u64> h; double mr=1e300; u64 mn=0;
    #pragma omp for schedule(dynamic,4)
    for(u64 s=0;s<nseg;s++){
      u64 lo=LO+s*SEG, hi=std::min(lo+SEG-1,X), hiw=hi+2; // need w on [lo,hi+2]
      std::fill(w.begin(),w.begin()+(hiw-lo+1),0.f);
      for(size_t i=0;i<primes.size();i++){
        u64 p=primes[i]; if(p*p>hiw) break; float l=lp[i];
        for(u64 q=p*p;q<=hiw;){
          u64 j=(lo+q-1)/q*q; for(;j<=hiw;j+=q) w[j-lo]+=l;
          if(q>hiw/p) break;
          q*=p;
        }
      }
      for(u64 n=lo;n<=hi;n++){
        double est=std::log((double)(n+1)*(double)(n+2)) - (double)w[n-lo]-(double)w[n+1-lo]-(double)w[n+2-lo] - ((n&1)?0.0:L2);
        // est = log(R(n)/n) up to float error
        if(n%SAMPLE==0){ // audit the estimate on a deterministic sample of unflagged n
          u128 R=(u128)rad_trial(n)*rad_trial(n+1)*rad_trial(n+2); if(!(n&1)) R/=2;
          if(std::fabs(std::log((double)R/(double)n)-est)>1e-4){ fprintf(stderr,"sample mismatch at %llu\n",(unsigned long long)n); exit(2);}
          #pragma omp atomic
          sampled++;
        }
        if(est<LC+EPS){
          fl++;
          u128 R=(u128)rad_trial(n)*rad_trial(n+1)*rad_trial(n+2); if(!(n&1)) R/=2;
          double ratio=(double)R/(double)n;
          if(n>=3 && ratio<mr){mr=ratio;mn=n;}
          if(R<(u128)(C*n)) h.push_back(n);
          // sanity: the float estimate must agree with the exact value
          if(std::fabs(std::log(ratio)-est)>1e-4){ fprintf(stderr,"estimate mismatch at %llu\n",(unsigned long long)n); exit(2);}
        }
      }
    }
    #pragma omp critical
    { flagged+=fl; hits.insert(hits.end(),h.begin(),h.end()); if(mr<minratio){minratio=mr;minn=mn;} }
  }
  std::sort(hits.begin(),hits.end());
  printf("X=%llu C=%g primes_used=%zu segments=%llu flagged=%llu sampled_exact=%llu\n",(unsigned long long)X,C,primes.size(),(unsigned long long)nseg,(unsigned long long)flagged,(unsigned long long)sampled);
  printf("n<=X with R(n)<%g*n:",C); for(u64 n:hits){ printf(" %llu",(unsigned long long)n); } printf("\n");
  printf("count=%zu; among flagged n>=3, min R(n)/n=%.9f at n=%llu\n",hits.size(),minratio,(unsigned long long)minn);
  u64 below1=0; for(u64 n:hits){ u128 R=(u128)rad_trial(n)*rad_trial(n+1)*rad_trial(n+2); if(!(n&1)) R/=2; if(R<n) below1++; }
  printf("count R(n)<n: %llu\n",(unsigned long long)below1);
  if(below1) return 10;
  printf("RESULT: R(n)>=n for all %llu<=n<=%llu\n",(unsigned long long)LO,(unsigned long long)X);
  return 0;
}
