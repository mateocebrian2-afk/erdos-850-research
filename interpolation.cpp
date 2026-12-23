#include <algorithm>
#include <cassert>
#include <vector>
#include <iostream>
#include <cstdlib>
#include <limits>
#ifdef NDEBUG
#error Run the certificate with assertions enabled.
#endif
using namespace std;
using Row=vector<int>;
// See INTERPOLATION.md. The second pass uses the opposite polynomial
// (no reversal in t), a different field, column order and block width.
#ifdef DIRECT
constexpr int p=1013, specialization=11, width=67;
#else
constexpr int p=1009, specialization=7, width=96;
#endif
static_assert(numeric_limits<int>::max() > 610000000);
int pw(int a,int e){int q=1;while(e--)q=q*a%p;return q;}
int inv(int a){assert(a%p);return pw(a,p-2);}
void trim(Row &a){while(!a.empty()&&!a.back())a.pop_back();}
Row pgcd(Row a,Row b){
 trim(a);trim(b);while(b.size()){
  int s=inv(b.back());
  while(a.size()>=b.size()){
   int f=(p-a.back())*s%p;
   for(size_t i=0;i<b.size();++i)a[a.size()-b.size()+i]=(a[a.size()-b.size()+i]+f*b[i])%p;
   trim(a);
  }
  swap(a,b);
 }return a;
}
const int N=600;
int binom[N][N],inverses[p];
struct Frac{int a,b;};
void test(int k,int d,Frac l,Frac u){
 int R=0,I=0,J=0; for(int z=1;z<=d;++z) R+=(k-1)*z+((k-1)*z+1)/2;
 vector<pair<int,int>> mon;
 for(int i=0;i<15*d;i++)for(int j=0;j<15*d;j++)
  if((i-3*d)*l.b+(j-3*d)*l.a<0&&(i-3*d)*u.b+(j-3*d)*u.a<0){
    mon.emplace_back(i,j);I=max(I,i);J=max(J,j);}
 #ifdef DIRECT
 reverse(mon.begin(),mon.end());
#endif
 int n=mon.size();
 assert(2*I+J<N && (k-1)*d<N && J<N && n>R);
 vector<Row>A(R,Row(n));
 cout<<k<<" "<<d<<" "<<l.a<<"/"<<l.b<<" "<<u.a<<"/"<<u.b<<" "<<I<<" "<<J<<" "<<R<<"x"<<n<<flush;
 for(int col=0;col<n;col++){
  auto [i,j]=mon[col];int r=0;
  for(int h=0;h<d;h++){
   int t=(k-1)*(d-h);
#ifdef DIRECT
   // Multiply the h-th Taylor coefficient at -1/D by (-D)^(J-h).
   int e=J-j,f=binom[j][h];
#else
   // Taylor coefficient of the reversed polynomial at -D.
   int e=J-j-h,f=binom[J-j][h];
#endif
   if(e<0){r+=t+(t+1)/2;continue;}
   for(int a=0;a<(t+1)/2;a++)A[r++][col]=(a<i?0:binom[e][a-i]*((a-i)%2?p-f:f)%p);
#ifdef DIRECT
   // Coefficients of (-1)^e (1-u)^(2i+e) (2-u)^e by
   // logarithmic differentiation, independent of the binomial convolution.
   int prev=0,now=pw(2,e)*(e%2?p-f:f)%p;
   for(int a=0;a<t;a++){
    A[r++][col]=now;
    int x=(3*a-4*i-3*e)*now+(2*i+2*e-a+1)*prev;
    prev=now;
    now=(x%p+p)*inverses[2*(a+1)%p]%p;
   }
#else
   Row tmp(t);int pot=1;for(int a=e;a>=0;a--){if(a<t) tmp[a]=binom[e][a]*pot%p;pot=2*pot%p;}
   for(int a=0;a<t;a++){
    int s=0;for(int b=0;b<=min(e,a);b++)s+=binom[2*i+e][a-b]*tmp[b];
    A[r++][col]=((e+a)%2?p-f:f)*(s%p)%p;
   }
#endif
  }
  assert(r==R);
 }
 // Pivot columns certify full row rank. Deferred updates accumulate at
 // most width products, each <= (p-1)^2, before modular reduction.
 vector<int> piv,freecol;

 for(int start=0;start<n;start+=width){
  int end=min(n,start+width),old=piv.size();
  for(int j=start;j<end;j++){
   int r=piv.size(),a=r;
   while(a<R&&!A[a][j])a++;
   if(a==R){freecol.push_back(j);continue;}
   swap(A[r],A[a]);
   // Apply deferred updates to this pivot row before normalizing it.
   for(int i=old;i<r;i++){
    int h=A[r][piv[i]];A[r][piv[i]]=0;
    for(int b=end;b<n;b++) A[r][b]+=h*A[i][b];
   }
   int q=inv(A[r][j]);piv.push_back(j);
   for(int b=j;b<n;b++)A[r][b]=q*(A[r][b]%p)%p;
   for(int a=r+1;a<R;a++)if(A[a][j]){
    int h=p-A[a][j];A[a][j]=h;
    for(int b=j+1;b<end;b++)A[a][b]=(A[a][b]+h*A[r][b])%p;
   }
  }
  for(int a=piv.size();a<R;a++){
   for(int i=old;i<(int)piv.size();i++){
    int h=A[a][piv[i]];A[a][piv[i]]=0;
    if(h)for(int b=end;b<n;b++)A[a][b]+=h*A[i][b];
   }
   for(int b=end;b<n;b++)A[a][b]%=p;
  }
 }
 // One free variable per kernel polynomial. Stop once the tested
 // specializations already generate the unit ideal and reach degree J.
 Row g;int deg=-1;
 for(int c:freecol){
  Row V(n);V[c]=1;
  for(int a=(int)piv.size()-1;a>=0;a--){
   long long z=0;for(int b=piv[a]+1;b<n;b++)z+=A[a][b]*V[b];
   V[piv[a]]=(p-z%p)%p;
  }
  Row f(J+1);
  for(int j=0;j<n;j++){auto [e,h]=mon[j];f[h]=(f[h]+pw(specialization,e)*V[j])%p;}
  trim(f);deg=max(deg,(int)f.size()-1);g=pgcd(g,f);
  if(deg==J&&g.size()==1)break;
 }
 assert((int)piv.size()==R && deg==J && g.size()==1);
 cout<<" rank "<<piv.size()<<" degree "<<deg<<" gcd "<<int(g.size())-1<<endl;
}
int main(int argc,char**argv){
 assert(argc==7);
 for(int i=1;i<p;i++){inverses[i]=inv(i);assert(i*inverses[i]%p==1);}
 for(int i=0;i<N;i++){binom[i][0]=1;for(int j=1;j<=i;j++)binom[i][j]=(binom[i-1][j-1]+binom[i-1][j])%p;}
 int k=atoi(argv[1]),d=atoi(argv[2]);
 Frac l{atoi(argv[3]),atoi(argv[4])},u{atoi(argv[5]),atoi(argv[6])};
 assert((k==24 || k==15) && d>=1 && d<=21);
 assert(l.a>=0 && l.b>0 && u.a>0 && u.b>=0);
 assert(l.a<=42 && l.b<=42 && u.a<=42 && u.b<=42 && l.a*u.b<u.a*l.b);
 test(k,d,l,u);
}
