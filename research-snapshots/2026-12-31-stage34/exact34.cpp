// Exact common-denominator Chebyshev and trapezoid evaluator. No floating point.
#include <gmpxx.h>
#include <iostream>
#include <vector>
#include <array>
using namespace std;
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 string op;
 while(cin>>op){
  if(op=="ratio"){
   mpz_class a,b,A,B; unsigned long m,p;
   cin>>a>>b>>m>>p;
   mpz_pow_ui(A.get_mpz_t(),a.get_mpz_t(),m);
   mpz_pow_ui(B.get_mpz_t(),b.get_mpz_t(),m);
   mpz_mul_2exp(B.get_mpz_t(),B.get_mpz_t(),p);
   cout<<(A<=B?"1":"0")<<endl;continue;
  }
  if(op!="trap")return 2;
  int M,G;mpz_class dz,z,stepz,dw,w,stepw;
  cin>>M>>G>>dz>>z>>stepz>>dw>>w>>stepw;
  vector<long> s(7);vector<vector<long>> lam(7,vector<long>(M));
  for(auto &x:s)cin>>x;
  for(auto &v:lam)for(auto &x:v)cin>>x;
  vector<mpz_class> pw(M+1),c(M);
  pw[0]=1;for(int d=1;d<=M;++d)pw[d]=pw[d-1]*dz;
  mpz_class den=pw[M]*dw*100000,zz=dz*dz,S=0,prev,cur,nxt,tmp,horiz,score,mx,poly;
  for(int j=0;j<=G;++j,z+=stepz,w+=stepw){
   prev=1;cur=z;c[0]=cur*pw[M-1];
   for(int d=2;d<=M;++d){nxt=2*z*cur-zz*prev;prev.swap(cur);cur.swap(nxt);c[d-1]=cur*pw[M-d];}
   mx=0;
   for(int k=0;k<7;++k){
    poly=0;
    for(int d=0;d<M;++d){long l=lam[k][d];if(l>0)mpz_addmul_ui(poly.get_mpz_t(),c[d].get_mpz_t(),l);else if(l<0)mpz_submul_ui(poly.get_mpz_t(),c[d].get_mpz_t(),-l);}
    score=((k-3)*w*100000+s[k]*dw)*pw[M]+dw*poly;
    if(score>mx)mx=score;
   }
   if(j==0 || j==G)S+=mx;else S+=2*mx;
  }
  cout<<S<<" "<<2*den<<endl;
 }
}
