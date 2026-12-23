// Fast modular pre-filter for the Bennett enumeration of all t>0 with
// D(t)=sf(t(t+1)(t+2)) <= N (see QUARTIC_SQUAREFREE_BOUND.md, section 1-2).
//
// For every coprime squarefree pair (b,d), d>1, bd<=N, Bennett's Theorem 2.2
// leaves at most two candidates (b=1: T_1,T_2) or one (b>1: T_alpha(b)).
// This program discards a candidate only when it is PROVABLY impossible:
//   * b>1 and some prime of b has no rank, or the ranks have different
//     2-adic valuations (then alpha(b) does not exist), or
//   * X/b is a quadratic non-residue modulo a prime q not dividing b
//     (or not a square modulo 16, for odd b), where X is reduced modulo M1, M2.
// Every other candidate is printed as "C d b alpha" and decided EXACTLY by
// bennett_finish.py with arbitrary-precision arithmetic. The program never
// computes T_k exactly and uses no height bound.
//
// Build: g++ -O3 -march=native -fopenmp -o bennett_enum bennett_enum.cpp
// Run:   ./bennett_enum N > out.txt
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cmath>
#include <vector>
#include <algorithm>
#include <omp.h>
typedef uint64_t u64; typedef unsigned __int128 u128; typedef int64_t i64;

static u64 N;
static std::vector<uint32_t> spf;      // smallest prime factor up to N/2+2
static std::vector<uint8_t> sqfree;    // squarefree flag up to N
static std::vector<uint32_t> primes;   // primes up to N/2

// Test moduli: M1 = 16*prod(odd primes 3..43), M2 = prod(primes 47..89).
static const u64 P1[] = {3,5,7,11,13,17,19,23,29,31,37,41,43};
static const u64 P2[] = {47,53,59,61,67,71,73,79,83,89};
static u64 M1, M2;
static std::vector<std::vector<uint8_t>> isq; // isq[q][r]: r square mod q, q<=89; index 16 used for mod 16

static inline u64 mulm(u64 a,u64 b,u64 m){return (u64)((u128)a*b%m);}

struct Q2 {u64 x,y;}; // x + y s, s^2=d
static inline Q2 qmul(Q2 a,Q2 b,u64 dm,u64 m){
  return { (u64)(((u128)a.x*b.x + (u128)mulm(dm,a.y,m)*b.y)%m), (u64)(((u128)a.x*b.y+(u128)a.y*b.x)%m) };
}
static inline Q2 qpow(Q2 g,u64 k,u64 dm,u64 m){
  Q2 r={1%m,0};
  while(k){ if(k&1) r=qmul(r,g,dm,m); k>>=1; if(k) g=qmul(g,g,dm,m);} return r;
}
static u64 powm(u64 a,u64 e,u64 m){u64 r=1%m;a%=m;while(e){if(e&1)r=mulm(r,a,m);a=mulm(a,a,m);e>>=1;}return r;}

static void distinct_primes(u64 n,std::vector<u64>&out){
  out.clear();
  while(n>1){u64 p=spf[n];out.push_back(p);while(n%p==0)n/=p;}
}

// rank of odd prime p (p does not divide d), given unit (T,U) mod p; 0 if none
static u64 rank_odd(u64 T,u64 U,u64 d,u64 p,std::vector<u64>&tmp){
  u64 dm=d%p;
  Q2 g=qmul({T,U},{T,U},dm,p);
  u64 h = (powm(dm,(p-1)/2,p)==1) ? p-1 : p+1; // order of norm-one group
  Q2 c=qpow(g,h,dm,p); if(!(c.x==1&&c.y==0)){fprintf(stderr,"order bug d=%llu p=%llu\n",(unsigned long long)d,(unsigned long long)p);exit(2);}
  distinct_primes(h,tmp);
  for(u64 l:tmp){ while(h%l==0){Q2 z=qpow(g,h/l,dm,p); if(z.x==1&&z.y==0) h/=l; else break;} }
  if(h&1) return 0;
  u64 a=h/2; Q2 z=qpow(g,a,dm,p);
  if(!(z.x==p-1&&z.y==0)) return 0;
  return a;
}

// Does X (given mod M1, M2) divided by b pass all square tests at moduli coprime to b?
static bool passes(u64 x1,u64 x2,u64 b){
  if(b&1){ u64 r=x1%16, bi=b%16, inv=1; for(u64 i=1;i<16;i+=2) if(i*bi%16==1) inv=i; if(!isq[16][r*inv%16]) return false; }
  for(u64 q:P1){ u64 bq=b%q; if(!bq) continue; u64 r=x1%q*powm(bq,q-2,q)%q; if(!isq[q][r]) return false; }
  for(u64 q:P2){ u64 bq=b%q; if(!bq) continue; u64 r=x2%q*powm(bq,q-2,q)%q; if(!isq[q][r]) return false; }
  return true;
}

struct Counts { u64 sqd=0,b1=0,b1_pass=0,ranked_b=0,b_pass=0,rank_primes=0,cfsteps=0; };

static u64 gcdu(u64 a,u64 b){while(b){u64 t=a%b;a=b;b=t;}return a;}
static u64 lcmu(u64 a,u64 b){u128 l=(u128)a/gcdu(a,b)*b; if(l>((u128)1<<62)){fprintf(stderr,"lcm overflow\n");exit(3);} return (u64)l;}

int main(int argc,char**argv){
  if(argc<2){fprintf(stderr,"usage: bennett_enum N [dlo dhi]\n");return 1;}
  N=strtoull(argv[1],0,10);
  u64 dlo=2,dhi=N; if(argc>=4){dlo=strtoull(argv[2],0,10);dhi=strtoull(argv[3],0,10);}
  M1=16; for(u64 q:P1) M1*=q; M2=1; for(u64 q:P2) M2*=q;
  isq.assign(90,{});
  for(u64 q=2;q<90;q++){ isq[q].assign(q,0); for(u64 z=0;z<q;z++) isq[q][z*z%q]=1; }
  u64 S=N/2+2; spf.assign(S+1,0);
  for(u64 i=2;i<=S;i++) if(!spf[i]){ for(u64 j=i;j<=S;j+=i) if(!spf[j]) spf[j]=i; }
  for(u64 i=2;i<=N/2;i++) if(spf[i]==i) primes.push_back(i);
  sqfree.assign(N+1,1); sqfree[0]=0;
  for(u64 p=2;p*p<=N;p++) if(spf[p]==p) for(u64 j=p*p;j<=N;j+=p*p) sqfree[j]=0;
  fprintf(stderr,"sieves done, %zu primes\n",primes.size());
  Counts tot;
  const i64 CH=2000;
  #pragma omp parallel
  {
    Counts c; std::vector<u64> as, tmp, rk, pr, P, P0, Qv, Q0; std::vector<char> buf;
    #pragma omp for schedule(dynamic,1)
    for(i64 blk=(i64)dlo; blk<=(i64)dhi; blk+=CH){
      std::vector<char> out;
      for(u64 d=blk; d<=std::min((u64)blk+CH-1,dhi); d++){
        if(!sqfree[d]) continue;
        c.sqd++;
        // continued fraction of sqrt(d)
        u64 a0=(u64)std::sqrt((double)d); while(a0*a0>d)a0--; while((a0+1)*(a0+1)<=d)a0++;
        as.clear(); u64 m=0,q=1,a=a0; u64 L=0;
        while(true){ as.push_back(a); L++; m=q*a-m; q=(d-m*m)/q; a=(a0+m)/q; if(q==1) break; }
        c.cfsteps+=L;
        // unit modulo a modulus mod: convergent p_{L-1}+q_{L-1} sqrt d, squared if L odd
        auto unit_mod=[&](u64 mod,u64&T,u64&U){
          u64 p0=0,p1=1%mod,q0=1%mod,q1=0;
          for(u64 ai:as){ u64 np=(u64)(((u128)ai*p1+p0)%mod); p0=p1;p1=np; u64 nq=(u64)(((u128)ai*q1+q0)%mod); q0=q1;q1=nq; }
          if(L&1){ u64 dm=d%mod; T=(u64)(((u128)p1*p1+(u128)mulm(dm,q1,mod)*q1)%mod); U=mulm(2%mod,mulm(p1,q1,mod),mod);} else {T=p1;U=q1;}
        };
        u64 T1,U1,T2,U2; unit_mod(M1,T1,U1); unit_mod(M2,T2,U2);
        // b=1: X=T_1 and X=T_2=2T^2-1
        { c.b1+=2;
          if(passes(T1,T2,1)){ c.b1_pass++; char s[96]; int n=snprintf(s,96,"C %llu 1 1\n",(unsigned long long)d); out.insert(out.end(),s,s+n);}
          u64 x1=(mulm(2,mulm(T1,T1,M1),M1)+M1-1)%M1, x2=(mulm(2,mulm(T2,T2,M2),M2)+M2-1)%M2;
          if(passes(x1,x2,1)){ c.b1_pass++; char s[96]; int n=snprintf(s,96,"C %llu 1 2\n",(unsigned long long)d); out.insert(out.end(),s,s+n);}
        }
        u64 B=N/d; if(B<2) continue;
        // ranks of all primes p<=B, p not dividing d
        pr.clear(); rk.clear();
        if(!(d&1)) {} else { // p=2: rank 1 iff T even (T mod 16 known)
          if((T1&1)==0){ pr.push_back(2); rk.push_back(1);} }
        // odd primes: unit mod p by CF in batches, double-precision reduction
        std::vector<u64> ps;
        for(size_t i=1;i<primes.size() && primes[i]<=B;i++){ u64 p=primes[i]; if(d%p) ps.push_back(p); }
        size_t np_=ps.size(); P.assign(np_,0);P0.assign(np_,0);Qv.assign(np_,0);Q0.assign(np_,0);
        c.rank_primes+=np_;
        {
          std::vector<double> inv(np_); std::vector<u64> p1(np_,1),p0(np_,0),q1(np_,0),q0(np_,1);
          for(size_t j=0;j<np_;j++) inv[j]=1.0/(double)ps[j];
          for(u64 ai:as){
            for(size_t j=0;j<np_;j++){
              u64 p=ps[j];
              u64 x=ai*p1[j]+p0[j]; u64 t=(u64)((double)x*inv[j]); i64 r=(i64)(x-t*p); if(r<0)r+=p; else if(r>=(i64)p) r-=p;
              u64 y=ai*q1[j]+q0[j]; u64 s=(u64)((double)y*inv[j]); i64 w=(i64)(y-s*p); if(w<0)w+=p; else if(w>=(i64)p) w-=p;
              p0[j]=p1[j]; p1[j]=(u64)r; q0[j]=q1[j]; q1[j]=(u64)w;
            }
          }
          for(size_t j=0;j<np_;j++){
            u64 p=ps[j],T,U;
            if(L&1){ T=(p1[j]*p1[j]%p + (d%p)*(q1[j]*q1[j]%p))%p; U=2*p1[j]%p*q1[j]%p; } else {T=p1[j];U=q1[j];}
            u64 r=rank_odd(T,U,d,p,tmp);
            if(r){ pr.push_back(p); rk.push_back(r);} }
        }
        // enumerate squarefree b>1, b<=B, made of ranked primes with equal 2-adic rank valuation
        // (primes are in increasing order)
        size_t K=pr.size();
        // DFS stack
        struct Fr{size_t i; u64 b,al,v;};
        std::vector<Fr> st;
        for(size_t i=0;i<K;i++) st.push_back({i,pr[i],rk[i],rk[i]&(~rk[i]+1)});
        while(!st.empty()){
          Fr f=st.back(); st.pop_back();
          c.ranked_b++;
          u64 X1=qpow({T1,U1},f.al,d%M1,M1).x, X2=qpow({T2,U2},f.al,d%M2,M2).x;
          if(passes(X1,X2,f.b)){ c.b_pass++; char s[96]; int n=snprintf(s,96,"C %llu %llu %llu\n",(unsigned long long)d,(unsigned long long)f.b,(unsigned long long)f.al); out.insert(out.end(),s,s+n);}
          for(size_t j=f.i+1;j<K;j++){
            if(pr[j]>B/f.b) break;
            if((rk[j]&(~rk[j]+1))!=f.v) continue;
            st.push_back({j,f.b*pr[j],lcmu(f.al,rk[j]),f.v});
          }
        }
      }
      #pragma omp critical
      { fwrite(out.data(),1,out.size(),stdout); }
    }
    #pragma omp critical
    { tot.sqd+=c.sqd; tot.b1+=c.b1; tot.b1_pass+=c.b1_pass; tot.ranked_b+=c.ranked_b; tot.b_pass+=c.b_pass; tot.rank_primes+=c.rank_primes; tot.cfsteps+=c.cfsteps; }
  }
  printf("TOTALS N=%llu dlo=%llu dhi=%llu squarefree_d=%llu b1_tests=%llu b1_pass=%llu rank_computations=%llu ranked_b=%llu ranked_b_pass=%llu cf_steps=%llu\n",
    (unsigned long long)N,(unsigned long long)dlo,(unsigned long long)dhi,(unsigned long long)tot.sqd,(unsigned long long)tot.b1,(unsigned long long)tot.b1_pass,(unsigned long long)tot.rank_primes,(unsigned long long)tot.ranked_b,(unsigned long long)tot.b_pass,(unsigned long long)tot.cfsteps);
  return 0;
}
