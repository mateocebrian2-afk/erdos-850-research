#define main legacy_main
#include "base60.cpp"
#undef main
#include <cmath>
#include <functional>
#include <tuple>
#include <fstream>
using U=uint64_t;
const I M0=8648640;
I req60(I A){return A%5?8:A%7?32:64;}
const I PCAP=100000000; // only the proven general lower bound p>10^8
I mp(I a,I b,I m){return (I)((__int128)a*b%m);}
I pw(I a,I n,I m){I r=1;a%=m;while(n){if(n&1)r=mp(r,a,m);a=mp(a,a,m);n>>=1;}return r;}
I eg49(I a,I b,I&x,I&y){if(!b){x=1;y=0;return a;}I s,t,g=eg49(b,a%b,s,t);x=t;y=s-a/b*t;return g;}
I mod49(__int128 a,I m){I z=a%m;return z<0?z+m:z;}
vector<I> factors49(I M){vector<I> f;for(I p:{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61})while(M%p==0){f.push_back(p);M/=p;}assert(M==1);return f;}
vector<I> divisors49(I M){vector<I> ds{1};auto fs=factors49(M);for(size_t i=0;i<fs.size();){I p=fs[i];size_t j=i;while(j<fs.size()&&fs[j]==p)j++;size_t n=ds.size();I pp=1;for(size_t k=i;k<j;k++){pp*=p;for(size_t r=0;r<n;r++)ds.push_back(ds[r]*pp);}i=j;}sort(ds.begin(),ds.end());return ds;}
bool isprime49(I x){if(x<2)return false;for(I p:{2,3,5,7,11,13,17,19,23,29,31,37}){if(x==p)return true;if(x%p==0)return false;}I d=x-1,s=0;while(d%2==0){d/=2;s++;}for(I a:{2,325,9375,28178,450775,9780504,1795265022}){if(a%x==0)continue;I y=pw(a,d,x);if(y==1||y==x-1)continue;bool pass=false;for(I k=1;k<s;k++){y=mp(y,y,x);if(y==x-1){pass=true;break;}}if(!pass)return false;}return true;}
map<I,vector<I>> primecache49;
vector<I> primes49(I M){auto it=primecache49.find(M);if(it!=primecache49.end())return it->second;vector<I> r;for(I D:divisors49(M))if(D>=4&&D+1<PCAP&&isprime49(D+1))r.push_back(D+1);primecache49[M]=r;return r;}
I generator49(I l){auto fs=factors49(l-1);fs.erase(unique(fs.begin(),fs.end()),fs.end());for(I x=2;;x++){bool ok=true;for(I p:fs)if(pw(x,(l-1)/p,l)==1){ok=false;break;}if(ok)return x;}}
map<I,I> gcache;
struct Direct49{
 I l,L,R,S,u,g,inv,N,step,stepS;
 unordered_map<uint64_t,bool> cache;
 Direct49(I l,I A,I B,I u):l(l),L(l-1),R(A%L),S(B%L),u(u),g(gcd(A,L)),inv(0),N(L/g),step(0),stepS(0){
  if(g>1){I x,y;assert(eg49(S,g,x,y)==1);inv=mod49(x,g);}
  auto it=gcache.find(l);I gen;if(it==gcache.end()){gen=generator49(l);gcache[l]=gen;}else gen=it->second;
  step=pw(gen,g,l);stepS=pw(step,S,l);
 }
 bool ok(I j,I e){j%=L;e%=L; // cache only when multiplication is safe
  uint64_t key=0;bool memo=L<=1000000000LL;
  if(memo){key=(uint64_t)j*L+e;auto it=cache.find(key);if(it!=cache.end())return it->second;}
  I a=g==1?0:mod49(-(__int128)(j%g)*inv,g);
  I x=pw(2,a,l),xs=pw(x,S,l),w=pw(2,j,l),v=pw(3,e,l);
  bool yes=false;
  for(I i=0;i<N;i++){if(x!=l-1){I y=mod49((__int128)v*pw((x+1)%l,u,l)-1,l);if(y&&pw(y,R,l)==mp(w,xs,l)){yes=true;break;}}x=mp(x,step,l);xs=mp(xs,stepS,l);}
  if(memo&&cache.size()<100000)cache.emplace(key,yes);return yes;
 }
};
struct T49{I l,N;unique_ptr<Table> old;unique_ptr<Direct49> direct;
 T49(I l,I A,I S,I u):l(l),N((l-1)/gcd(A,l-1)){if(l<=100000)old=make_unique<Table>(l,A,S,u);else direct=make_unique<Direct49>(l,A,S,u);}
 bool ok(I j,I e){return old?old->ok(j,e):direct->ok(j,e);}
};
bool q49(I A,I S,I u,I m,I J,I E){
 for(I l:{5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61})if(m%l==0&&m%(l-1)==0&&J%l==0){I y=mod49(pw(3,(E+u)%(l-1),l)-1,l);if(!y||pw(y,A%(l-1),l)!=pw(2,(J+S)%(l-1),l))return false;}return true;
}
vector<Level> plan49(I A,I M,I mode){
 auto ps=primes49(M);auto ds=divisors49(M);map<I,double> cost;map<I,I> prev;cost[1]=0;
 // Approximate expected number of live residues at each intermediate period.
 for(I n:ds){if(n==1)continue;double logsize=2*log((double)n)-log((double)gcd(n,req60(A)));
  for(I l:ps)if(n%(l-1)==0){I N=(l-1)/gcd(A,l-1);if(N>1)logsize+=log(1.0-pow(1.0-1.0/N,N));else logsize+=log(1.0-1.0/l);}
  double weight=exp(logsize);double best=1e300;I par=0;
  for(I k:{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61})if(n%k==0){I p=n/k;double cand=cost[p]+weight*(k==2?1.0:1.15);if(cand<best){best=cand;par=p;}}
  assert(par);prev[n]=par;cost[n]=best;
 }
 vector<I> fs;
 if(mode==0){I n=M;while(n>1){fs.push_back(n/prev[n]);n=prev[n];}reverse(fs.begin(),fs.end());}
 else if(mode==1){fs={2,2,2,2,2,2,13,11,3,7,5,3,3};}
 else if(mode==2){fs={2,2,2,2,13,11,3,5,7,3,3,2,2};}
 else{fs={2,2,2,2,2,2,3,3,3,5,7,11,13};}
 I m=1;vector<Level> out;
 for(I k:fs){I n=m*k;vector<I> ls;for(I l:ps)if(n%(l-1)==0&&m%(l-1)!=0)ls.push_back(l);
 // prioritize inexpensive, informative checks; N=1 is usually weak.
 sort(ls.begin(),ls.end(),[&](I x,I y){I nx=(x-1)/gcd(A,x-1),ny=(y-1)/gcd(A,y-1);auto score=[](I l,I N){return make_tuple(N==1?1:0,l>100000?1:0,N,l);};return score(x,nx)<score(y,ny);});
 out.push_back({k,ls});m=n;}
 assert(m==M);return out;
}
bool good60(I A,I S,I u,I n,I J,I E){
 I h=gcd(n,(I)4096);if(gcd(J,gcd(n,A))!=1||gcd(J,gcd(n,S))!=1||E%gcd(n,req60(A))||gcd(E,gcd(n,u))!=1)return false;
 if(E%h!=0){
  bool b=false;for(I a:{5,7,11,13}){I v=1LL<<(a-2);if(E%v==0&&E%(2*v)!=0&&mod49(J+(__int128)S*a,gcd(n,A))==0&&(5*E+u*v)%gcd(h,8*v)==0)b=true;}
  if(!b)return false;
 }
 return q49(A,S,u,n,J,E);
}
struct Child60 {
 I A,z,S,lambda,cost=0,wJ=-1,wE=-1;bool capped=false;
 vector<T49> ts;
 Child60(I Ap,I zp,I Sp,I lam,I u,const vector<I>& ps):A(Ap),z(zp),S(Sp),lambda(lam){
  for(I l:ps)ts.emplace_back(l,A,S,u);
 }
};
struct Stream60{
 I u,m,A,z,S,k,M,limit,childlimit,nodes=0,parents=0;bool complete=true,stop=false;
 vector<Level> lv;vector<vector<T49>> ts;
 vector<Child60> kids; I remaining=0;
 Stream60(I u,I m,I A,I z,I S,I k,I lim,I clim):u(u),m(m),A(A),z(z),S(S),k(k),M(m*k),limit(lim),childlimit(clim),lv(plan49(A,m,0)){
  for(auto &lev:lv){ts.emplace_back();for(I l:lev.ps)ts.back().emplace_back(l,A,S,u);}
  vector<I> ps;for(I l:primes49(M))if(m%(l-1)!=0)ps.push_back(l);
  I x,y;assert(eg49(A,S,x,y)==1);
  for(auto [Ap,zp]:children(A,z,m,k)){
    I Sp=rep(Ap,zp,M);assert(Sp>=0);
    I lam=mod49((__int128)x*Ap+(__int128)y*Sp,m);
    assert(gcd(lam,m)==1 && mp(lam,A,m)==Ap%m &&mp(lam,S,m)==Sp%m);
    auto pp=ps;
    sort(pp.begin(),pp.end(),[&](I l,I r){return make_pair((l-1)/gcd(Ap,l-1),l)<make_pair((r-1)/gcd(Ap,r-1),r);});
    kids.emplace_back(Ap,zp,Sp,lam,u,pp);remaining++;
  }
 }
 bool parentOK(I J,I E){
   if(J<0||E<0||J>=m||E>=m||!good60(A,S,u,m,J,E))return false;
   for(auto &ls:ts)for(auto &t:ls)if(!t.ok(J,E))return false;
   return true;
 }
 void checkChildren(I j,I e){
  for(auto &f:kids){
   if(f.wJ>=0||f.capped)continue;
   I j0=mp(f.lambda,j,m);
   bool hit=false;
   for(I i=0;i<k&&!hit&&!f.capped;i++){
    I J=j0+m*i;if(gcd(J,gcd(M,f.A))!=1||gcd(J,gcd(M,f.S))!=1)continue;
    for(I r=0;r<k;r++){
     I E=e+m*r;if(!good60(f.A,f.S,u,M,J,E))continue;
     if(++f.cost>childlimit){f.capped=true;remaining--;break;}
     bool ok=true;for(auto &t:f.ts)if(!t.ok(J,E)){ok=false;break;}
     if(ok){f.wJ=J;f.wE=E;remaining--;hit=true;break;}
    }
   }
  }
  if(!remaining)stop=true;
 }
 void go(size_t i,I n,I j,I e){
  if(stop||!complete)return;
  if(i==lv.size()){parents++;checkChildren(j,e);return;}
  I h=lv[i].k,N=n*h;
  for(I x=0;x<h;x++){
   I J=j+x*n;if(gcd(J,gcd(N,A))!=1||gcd(J,gcd(N,S))!=1)continue;
   for(I z=0;z<h;z++){
    I E=e+z*n;
    if(!good60(A,S,u,N,J,E))continue;
    if(++nodes>limit){complete=false;return;}
    bool ok=true;for(auto &t:ts[i])if(!t.ok(J,E)){ok=false;break;}
    if(ok)go(i+1,N,J,E);
    if(stop||!complete)return;
   }
  }
 }
};
#ifndef STREAM60_LIBRARY
int main(int argc,char **argv){
 I lim=argc>1?stoll(argv[1]):3000000,clim=argc>2?stoll(argv[2]):2000000;
 I u,A,z,S,J,E,m,k;
 cout<<"u,parentM,parentA,parentz,k,M,A,z,S,result,parentComplete,parentNodes,parentPairs,childTests,J,E\n";
 while(cin>>u>>m>>A>>z>>S>>J>>E>>k){
  Stream60 f(u,m,A,z,S,k,lim,clim);
  if(f.parentOK(J,E))f.checkChildren(J,E); // a seed may find witnesses, never establishes exhaustion
  f.go(0,1,0,0);
  bool exhaustive=f.complete&&!f.stop;
  for(auto &c:f.kids){
   string result=c.wJ>=0?"WITNESS":exhaustive&&!c.capped?"EXCLUDED":"LIMIT";
   cout<<u<<","<<m<<","<<A<<","<<z<<","<<k<<","<<f.M<<","<<c.A<<","<<c.z<<","<<c.S<<","<<result<<","<<exhaustive<<","<<f.nodes<<","<<f.parents<<","<<c.cost<<","<<c.wJ<<","<<c.wE<<endl;
  }
 }
}

#endif // STREAM60_LIBRARY
