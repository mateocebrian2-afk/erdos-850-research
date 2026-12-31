#include <bits/stdc++.h>
using namespace std;
using I=int64_t;using U=uint64_t;
const I PMIN=100000000; // only the earlier strict p>10^8 is needed
const I EREQ=64;
I mul(I a,I b,I m){return (I)((U)a*(U)b%(U)m);} // m<10^8 so the product fits uint64
I pw(I a,I n,I m){I r=1;a%=m;while(n){if(n%2)r=mul(r,a,m);a=mul(a,a,m);n/=2;}return r;}
I mod(I a,I m){I r=a%m;return r<0?r+m:r;}
I ext(I a,I b,I&x,I&y){if(!b){x=1;y=0;return a;}I s,t,g=ext(b,a%b,s,t);x=t;y=s-(a/b)*t;return g;}
I inverse(I a,I m){if(m==1)return 0;I x,y;assert(ext(a,m,x,y)==1);return mod(x,m);}
vector<I> factor(I n){vector<I> fs;for(I p=2;p*p<=n;p+=(p==2?1:2))while(n%p==0){fs.push_back(p);n/=p;}if(n>1)fs.push_back(n);return fs;}
bool isprime(I n){if(n<2)return false;for(I p=2;p*p<=n;p+=(p==2?1:2))if(n%p==0)return false;return true;}
vector<I> divisors(I n){vector<I> ds{1};auto fs=factor(n);for(size_t i=0;i<fs.size();){I p=fs[i];size_t j=i;while(j<fs.size()&&fs[j]==p)j++;size_t t=ds.size();I q=1;for(size_t h=i;h<j;h++){q*=p;for(size_t z=0;z<t;z++)ds.push_back(ds[z]*q);}i=j;}sort(ds.begin(),ds.end());return ds;}
map<I,vector<I>> primeMemo;
vector<I> primes(I n){if(primeMemo.count(n))return primeMemo[n];vector<I> out;for(I d:divisors(n))if(d>=4&&d+1<PMIN&&isprime(d+1))out.push_back(d+1);return primeMemo[n]=out;}
I primitive(I l){auto fs=factor(l-1);fs.erase(unique(fs.begin(),fs.end()),fs.end());for(I g=2;;g++){bool ok=true;for(I f:fs)if(pw(g,(l-1)/f,l)==1){ok=false;break;}if(ok)return g;}}
struct GlobalPrime{I l,g;vector<uint32_t> p2,p3,u5,u7;
 GlobalPrime(I l):l(l),g(primitive(l)){
  if(l>100000)return;
  p2.resize(l-1);p3.resize(l-1);u5.resize(l);u7.resize(l);
  I x=1,y=1;for(I i=0;i<l-1;i++){p2[i]=x;p3[i]=y;x=x*2%l;y=y*3%l;}
  for(I i=0;i<l;i++){I z=(i+1)%l,z2=mul(z,z,l),z4=mul(z2,z2,l);u5[i]=mul(z4,z,l);u7[i]=mul(u5[i],z2,l);}
 }
};
map<I,unique_ptr<GlobalPrime>> gm;
GlobalPrime& global(I l){auto &p=gm[l];if(!p)p=make_unique<GlobalPrime>(l);return *p;}
// Reused direct-power arrays for a single A, not discrete logarithms.
I currentA=-1;
map<I,vector<uint32_t>> rMemo;
vector<uint32_t>& powerR(I l,I A){
 if(currentA!=A){rMemo.clear();currentA=A;}
 auto &v=rMemo[l];if(!v.empty())return v;
 v.resize(l);I L=l-1,gen=global(l).g,x=1,y=1,h=pw(gen,A%L,l);
 for(I i=0;i<L;i++){v[x]=y;x=mul(x,gen,l);y=mul(y,h,l);}return v;
}
struct Local{
 I l,L,A,S,u,G,N,inv,step,stepS;GlobalPrime* p;vector<uint32_t>* r=nullptr;
 vector<uint8_t> dense;unordered_map<U,uint8_t> sparse;
 Local(I l,I A0,I S0,I u):l(l),L(l-1),A(A0%L),S(S0%L),u(u),G(gcd(A0,L)),N(L/G),inv(inverse(S,G)),p(&global(l)){
  step=pw(p->g,G,l);stepS=pw(step,S,l);
  if(l<=100000)r=&powerR(l,A0);
  if(L<=400)dense.assign(L*L,0);
 }
 bool ok(I j,I e){
  j%=L;e%=L;U key=(U)j*L+e;
  if(!dense.empty()){auto b=dense[key];if(b)return b==2;}
  else{auto it=sparse.find(key);if(it!=sparse.end())return it->second==2;}
  I a=(G==1?0:mod(-mul(j%G,inv,G),G));
  I x,w,v;I J=(I)(((U)S*a+j)%L);
  if(r){x=p->p2[a];w=p->p2[J];v=p->p3[e];}
  else{x=pw(2,a,l);w=pw(2,J,l);v=pw(3,e,l);}
  bool yes=false;
  for(I i=0;i<N;i++){
   if(x!=l-1){
    I t=r?(u==5?p->u5[x]:p->u7[x]):pw(x+1,u,l);
    I y=mul(v,t,l);if(y)y--;else y=l-1;
    if(y&&(r?(*r)[y]:pw(y,A,l))==w){yes=true;break;}
   }
   x=mul(x,step,l);w=mul(w,stepS,l);
  }
  if(!dense.empty())dense[key]=yes?2:1;
  else if(sparse.size()<50000)sparse.emplace(key,yes?2:1);
  return yes;
 }
};
struct Level{I k;vector<I> p;};
map<pair<I,I>,vector<Level>> planMemo;
vector<Level> plan(I A,I M){
 auto key=make_pair(A,M);if(planMemo.count(key))return planMemo[key];
 auto ps=primes(M);auto ds=divisors(M);auto fs=factor(M);fs.erase(unique(fs.begin(),fs.end()),fs.end());
 // Independently choose factor order by estimated cumulative width and local orbit cost.
 map<I,double> cost;map<I,I> pred;cost[1]=0;
 for(I m:ds)if(m>1){
  double logwidth=2*log((double)m)-log((double)gcd(m,EREQ));
  for(I l:ps)if(m%(l-1)==0){I N=(l-1)/gcd(A,l-1);logwidth+=log(N==1?1.0-1.0/l:1-pow(1-1.0/N,N));}
  double width=exp(logwidth),best=1e300;I par=0;
  for(I k:fs)if(m%k==0){I n=m/k;double work=1;for(I l:ps)if(m%(l-1)==0&&n%(l-1)!=0)work+=0.025*min<I>(20,(l-1)/gcd(A,l-1));double v=cost[n]+width*work;if(v<best){best=v;par=n;}}
  assert(par);cost[m]=best;pred[m]=par;
 }
 vector<I> steps;I m=M;while(m>1){steps.push_back(m/pred[m]);m=pred[m];}reverse(steps.begin(),steps.end());
 vector<Level> out;m=1;for(I k:steps){I n=m*k;vector<I> ls;for(I l:ps)if(n%(l-1)==0&&m%(l-1)!=0)ls.push_back(l);
 sort(ls.begin(),ls.end(),[&](I x,I y){I nx=(x-1)/gcd(A,x-1),ny=(y-1)/gcd(A,y-1);return make_tuple(nx==1,x>100000,nx,x)<make_tuple(ny==1,y>100000,ny,y);});
 out.push_back({k,ls});m=n;}assert(m==M);return planMemo[key]=out;
}
bool qtest(I A,I S,I u,I m,I j,I e,vector<I>const& fs){
 for(I l:fs)if(l>3&&m%l==0&&m%(l-1)==0&&j%l==0){
   I y=mod(pw(3,(e+u)%(l-1),l)-1,l);
   if(y==0||pw(y,A%(l-1),l)!=pw(2,(j+S)%(l-1),l))return false;
 }
 return true;
}
struct Search{I A,S,u,M,lim,nodes=0,wJ=-1,wE=-1;bool limit=false;vector<Level> levels;vector<vector<Local>> tests;vector<I> fs;
 Search(I A,I S,I u,I M,I lim):A(A),S(S),u(u),M(M),lim(lim),levels(plan(A,M)),fs(factor(M)){
  fs.erase(unique(fs.begin(),fs.end()),fs.end());for(auto &lev:levels){tests.emplace_back();for(I l:lev.p)tests.back().emplace_back(l,A,S,u);}
 }
 bool go(size_t i,I m,I j,I e){
  if(i==levels.size()){wJ=j;wE=e;return true;}
  I k=levels[i].k,n=m*k,gA=gcd(n,A),gS=gcd(n,S),gE=gcd(n,EREQ),gu=gcd(n,u);
  // reverse lexicographic digit traversal, independent from previous DFS.
  for(I x=k;x-->0;){I J=j+x*m;if(gcd(J,gA)!=1||gcd(J,gS)!=1)continue;
   for(I z=k;z-->0;){I E=e+z*m;if(E%gE||gcd(E,gu)!=1)continue;
    if(++nodes>lim){limit=true;return false;}
    if(!qtest(A,S,u,n,J,E,fs))continue;
    bool ok=true;for(auto &t:tests[i])if(!t.ok(J,E)){ok=false;break;}
    if(ok&&go(i+1,n,J,E))return true;if(limit)return false;
  }}return false;
 }
};

int main(){
 I u,A,z,S,n;const I m=8648640,k=17,M=m*k;
 auto ps=primes(M);vector<I> newps;for(I l:ps)if(m%(l-1)!=0)newps.push_back(l);
 vector<I> fs=factor(M);fs.erase(unique(fs.begin(),fs.end()),fs.end());
 int idx=0;
 while(cin>>u>>A>>z>>S>>n){
  vector<pair<I,I>> pairs;for(I i=0;i<n;i++){I j,e;cin>>j>>e;pairs.emplace_back(j,e);}
  I r=m/A,g,x,y;g=ext(A,S,x,y);assert(g==1);
  vector<pair<I,I>> kids;for(I i=0;i<k;i++)kids.emplace_back(A,z+i*r);kids.emplace_back(A*k,k*z%r);
  for(auto [B,w]:kids){
   I S2=w;while(gcd(B,S2)!=1)S2+=M/B;
   I lam=mod((x*B+y*S2),m);
   assert(gcd(lam,m)==1 && lam*A%m==B%m && lam*S%m==S2%m);
   auto ls=newps;sort(ls.begin(),ls.end(),[&](I a,I b){return make_pair((a-1)/gcd(B,a-1),a)<make_pair((b-1)/gcd(B,b-1),b);});
   vector<Local> tables;for(I l:ls)tables.emplace_back(l,B,S2,u);
   assert(tables.size()<256);
   string out;const char hex[]="0123456789abcdef";
   I invalid=0,local=0;
   for(auto [j,e]:pairs)for(I i=0;i<k;i++)for(I h=0;h<k;h++){
    I J=lam*j%m+i*m,E=e+h*m;I code=0;
    if(gcd(J,B)!=1||gcd(J,gcd(M,S2))!=1||E%64||gcd(E,gcd(M,u))!=1||!qtest(B,S2,u,M,J,E,fs))invalid++;
    else{
     for(size_t t=0;t<tables.size();t++)if(!tables[t].ok(J,E)){code=t+1;break;}
     if(!code){cerr<<"unexpected survivor "<<u<<" "<<B<<" "<<S2<<" "<<J<<" "<<E<<endl;return 1;}local++;
    }
    out+=hex[code/16];out+=hex[code%16];
   }
   cout<<idx<<","<<u<<","<<A<<","<<z<<","<<B<<","<<w<<","<<S2<<","<<lam<<","<<invalid<<","<<local<<","<<out<<endl;
  }idx++;
 }
}
