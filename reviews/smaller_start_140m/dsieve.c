// Independent check: list every t in [1,H] with D(t)=sf(t(t+1)(t+2)) <= N.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
static uint64_t gcd(uint64_t a,uint64_t b){while(b){uint64_t r=a%b;a=b;b=r;}return a;}
int main(int argc,char**argv){
  uint64_t H=strtoull(argv[1],0,10), N=strtoull(argv[2],0,10), L0=argc>3?strtoull(argv[3],0,10):1;
  uint64_t top=H+2, r=(uint64_t)sqrtl((long double)top)+2;
  char*c=calloc(r+1,1); uint32_t*pr=malloc(sizeof(uint32_t)*(r+1)); int np=0;
  for(uint64_t i=2;i<=r;i++){ if(!c[i]){pr[np++]=i; for(uint64_t j=i*i;j<=r;j+=i)c[j]=1;} }
  const uint64_t B=1<<22; uint64_t *a=malloc(sizeof(uint64_t)*(B+2));
  uint64_t count=0;
  for(uint64_t L=L0;L<=H;L+=B){
    uint64_t R=L+B+1; if(R>top)R=top;          // need sf up to t+2
    for(uint64_t n=L;n<=R;n++)a[n-L]=n;
    for(int k=0;k<np;k++){uint64_t p=pr[k],q=p*p; if(q>R)break;
      uint64_t s=((L+q-1)/q)*q;
      for(uint64_t n=s;n<=R;n+=q){uint64_t v=a[n-L]; while(v%q==0)v/=q; a[n-L]=v;}}
    uint64_t E=L+B-1; if(E>H)E=H;
    for(uint64_t t=L;t<=E;t++){
      uint64_t f0=a[t-L],f1=a[t+1-L],f2=a[t+2-L];
      // f1 coprime to f0,f2; gcd(f0,f2) in {1,2}
      uint64_t g=gcd(f0,f2);
      unsigned __int128 D=(unsigned __int128)f0*f1/g*(f2/g);
      if(D<=N){printf("%llu %llu\n",(unsigned long long)t,(unsigned long long)D);count++;}
    }
  }
  fprintf(stderr,"count %llu\n",(unsigned long long)count);
}
