#define STREAM60_LIBRARY
#include "stream60.cpp"
#undef main
#include <bitset>
const int KMAX=13, DMAX=169;
using Mask=bitset<DMAX>;
struct ChildM60{
 I A,z,S,lambda,wJ=-1,wE=-1;vector<vector<T49>> lv;
 ChildM60(I a,I z,I s,I lam):A(a),z(z),S(s),lambda(lam){}
};
struct Mask60{
 I u,m,A,z,S,k,M,limit,budget,nodes=0,tests=0,leaves=0;
 bool complete=true,stop=false;vector<Level> lv;vector<vector<T49>> ts;
 vector<ChildM60> kids; vector<I> periods,invmod;
 Mask60(I u,I m,I A,I z,I S,I k,I lim,I bud):u(u),m(m),A(A),z(z),S(S),k(k),M(m*k),limit(lim),budget(bud),lv(plan49(A,m,0)){
  assert(k==KMAX);
  I n=1;
  for(auto &lev:lv){n*=lev.k;periods.push_back(n);I x,y;assert(eg49(n,k,x,y)==1);invmod.push_back(mod49(x,k));ts.emplace_back();for(I l:lev.ps)ts.back().emplace_back(l,A,S,u);}
  I x,y;assert(eg49(A,S,x,y)==1);
  vector<I> newps;for(I l:primes49(M))if(m%(l-1)!=0)newps.push_back(l);
  for(auto [Ap,zp]:children(A,z,m,k)){
   I Sp=rep(Ap,zp,M);assert(Sp>=0);I lam=mod49((__int128)x*Ap+(__int128)y*Sp,m);
   assert(gcd(lam,m)==1&&mp(lam,A,m)==Ap%m&&mp(lam,S,m)==Sp%m);
   kids.emplace_back(Ap,zp,Sp,lam);
   auto &f=kids.back();I p=1;
   for(I N:periods){f.lv.emplace_back();vector<I> ps;
    for(I l:newps)if(N*k%(l-1)==0&&p*k%(l-1)!=0)ps.push_back(l);
    sort(ps.begin(),ps.end(),[&](I l,I r){return make_pair((l-1)/gcd(Ap,l-1),l)<make_pair((r-1)/gcd(Ap,r-1),r);});
    for(I l:ps)f.lv.back().emplace_back(l,Ap,Sp,u);
    p=N;
   }
  }
 }
 I crt(I a,I r,I n,I inv){return a+n*mod49((__int128)(r-a%k)*inv,k);}
 bool parentOK(I J,I E){
  if(J<0||E<0||J>=m||E>=m||!good60(A,S,u,m,J,E))return false;
  for(auto &ls:ts)for(auto &t:ls)if(!t.ok(J,E))return false;
  return true;
 }
 bool leafSeed(I J,I E){
  if(!parentOK(J,E))return false;
  I inv=invmod.back();
  for(auto &f:kids){
   I j0=mp(f.lambda,J,m);bool hit=false;
   for(I i=0;i<k&&!hit;i++)for(I z=0;z<k;z++){
    I j=crt(j0,i,m,inv),e=crt(E,z,m,inv);
    if(!good60(f.A,f.S,u,M,j,e))continue;
    bool ok=true;for(auto &ls:f.lv){for(auto &t:ls)if(!t.ok(j,e)){ok=false;break;}if(!ok)break;}
    if(ok){f.wJ=j;f.wE=e;hit=true;break;}
   }
  }
  return true;
 }
 void go(size_t i,I n,I j,I e,const vector<Mask>& prior){
  if(!complete||stop)return;
  I h=lv[i].k,N=n*h,inv=invmod[i];bool last=(i+1==lv.size());
  for(I x=0;x<h;x++){
   I J=j+x*n;if(gcd(J,gcd(N,A))!=1||gcd(J,gcd(N,S))!=1)continue;
   for(I zz=0;zz<h;zz++){
    I E=e+zz*n;if(!good60(A,S,u,N,J,E))continue;
    if(++nodes>limit){complete=false;return;}
    bool ok=true;for(auto &t:ts[i])if(!t.ok(J,E)){ok=false;break;}if(!ok)continue;
    vector<Mask> next=prior;bool any=false;
    for(size_t ci=0;ci<kids.size();ci++){
     auto &f=kids[ci];auto &mask=next[ci];
     if(f.wJ>=0||mask.none()){mask.reset();continue;}
     if(f.lv[i].empty()&&!last){any=true;continue;} // a necessary restriction may safely be postponed
     I j0=mp(f.lambda,J,N);
     for(int d=0;d<DMAX;d++)if(mask.test(d)){
      if(++tests>budget){complete=false;return;}
      I jc=crt(j0,d/KMAX,N,inv),ec=crt(E,d%KMAX,N,inv);
      if(!good60(f.A,f.S,u,N*k,jc,ec)){mask.reset(d);continue;}
      bool hit=true;for(auto &t:f.lv[i])if(!t.ok(jc,ec)){hit=false;break;}
      if(!hit){mask.reset(d);continue;}
      if(last){f.wJ=jc;f.wE=ec;mask.reset();break;}
     }
     if(mask.any())any=true;
    }
    if(last){leaves++;stop=all_of(kids.begin(),kids.end(),[](auto &f){return f.wJ>=0;});}
    else if(any)go(i+1,N,J,E,next);
    if(!complete||stop)return;
   }
  }
 }
};
int main(int argc,char **argv){
 I lim=argc>1?stoll(argv[1]):3000000,bud=argc>2?stoll(argv[2]):15000000;
 I u,A,z,S,J,E,m,k;
 cout<<"u,parentM,parentA,parentz,k,M,A,z,S,result,parentComplete,parentNodes,parentPairs,childTests,J,E\n";
 while(cin>>u>>m>>A>>z>>S>>J>>E>>k){
  Mask60 f(u,m,A,z,S,k,lim,bud);
  f.leafSeed(J,E);
  vector<Mask> masks(f.kids.size());for(auto &v:masks)v.set();
  f.go(0,1,0,0,masks);
  bool exhaustive=f.complete;
  for(auto &c:f.kids)cout<<u<<","<<m<<","<<A<<","<<z<<","<<k<<","<<f.M<<","<<c.A<<","<<c.z<<","<<c.S<<","<<(c.wJ>=0?"WITNESS":exhaustive?"EXCLUDED":"LIMIT")<<","<<exhaustive<<","<<f.nodes<<","<<f.leaves<<","<<f.tests<<","<<c.wJ<<","<<c.wE<<endl;
 }
}
