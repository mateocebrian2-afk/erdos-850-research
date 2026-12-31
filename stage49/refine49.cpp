#define main legacy_main
#include "../stage45/sieve45.cpp"
#undef main
#include <cmath>
#include <functional>
#include <tuple>
#include <fstream>
using U=uint64_t;
const I M0=8648640;
const I TWO51=2251799813685248LL;
const I PCAP=1125899906842624LL; // previous conditional lower bound p>2^50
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
 for(I n:ds){if(n==1)continue;double logsize=2*log((double)n)-log((double)gcd(n,TWO51));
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
struct Search49 {
 I A,S,u,M,limit,nodes=0,wJ=-1,wE=-1;bool complete=true,all=false;
 vector<Level> lv;vector<vector<T49>> ts;vector<pair<I,I>> pairs;
 Search49(I A,I S,I u,I M,I lim,I mode,bool all):A(A),S(S),u(u),M(M),limit(lim),all(all),lv(plan49(A,M,mode)){
  for(auto &lev:lv){ts.emplace_back();for(I l:lev.ps)ts.back().emplace_back(l,A,S,u);}
 }
 bool go(size_t i,I m,I j,I e){
  if(i==lv.size()){wJ=j;wE=e;if(all){pairs.emplace_back(j,e);if(pairs.size()>=3000000){complete=false;return true;}return false;}return true;}
  I k=lv[i].k,n=m*k;I pe=gcd(n,TWO51),gA=gcd(n,A),gS=gcd(n,S),gu=gcd(n,u);
  for(I x=0;x<k;x++){I J=j+x*m;if(gcd(J,gA)!=1||gcd(J,gS)!=1)continue;
   for(I z=0;z<k;z++){I E=e+z*m;if(E%pe||gcd(E,gu)!=1)continue;
    if(++nodes>limit){complete=false;return false;}
    if(!q49(A,S,u,n,J,E))continue;
    bool ok=true;for(auto &tb:ts[i])if(!tb.ok(J,E)){ok=false;break;}
    if(ok&&go(i+1,n,J,E))return true;if(!complete)return false;
   }
  }return false;
 }
};

int main(int argc,char **argv){
 I lim=argc>1?stoll(argv[1]):10000000,mode=argc>2?stoll(argv[2]):0;
 bool all=argc>3&&stoll(argv[3]);
 I u,m,A,z,k;cout<<"u,parentM,parentA,parentz,k,M,A,z,S,result,complete,nodes,pairs,J,E\n";
 while(cin>>u>>m>>A>>z>>k){
  I M=m*k;
  for(auto [B,w]:children(A,z,m,k)){
   I S=rep(B,w,M);
   if(S<0){cout<<u<<","<<m<<","<<A<<","<<z<<","<<k<<","<<M<<","<<B<<","<<w<<",-1,INVALID,1,0,0,-1,-1"<<endl;continue;}
   if(B>=1000000000000LL){cout<<u<<","<<m<<","<<A<<","<<z<<","<<k<<","<<M<<","<<B<<","<<w<<","<<S<<",CAP,1,0,0,-1,-1"<<endl;continue;}
   Search49 f(B,S,u,M,lim,mode,all);bool yes=f.go(0,1,0,0);bool found=f.wJ>=0;
   cout<<u<<","<<m<<","<<A<<","<<z<<","<<k<<","<<M<<","<<B<<","<<w<<","<<S<<","<<(found?"WITNESS":f.complete?"EXCLUDED":"LIMIT")<<","<<f.complete<<","<<f.nodes<<","<<(all?f.pairs.size():(found?1:0))<<","<<f.wJ<<","<<f.wE<<endl;
   if(all)for(auto [j,e]:f.pairs)cerr<<"PAIR "<<u<<" "<<M<<" "<<B<<" "<<w<<" "<<S<<" "<<j<<" "<<e<<"\n";
  }
 }
}
