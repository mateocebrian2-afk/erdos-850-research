#define main legacy_main
#include "../stage45/sieve45.cpp"
#undef main
#include <tuple>
I repFast(I A,I z,I m){I r=m/A;if(gcd(z,gcd(A,r))!=1)return -1;return rep(A,z,m);}
map<I,vector<Level>> planCache;
vector<Level> planFor(I M){auto i=planCache.find(M);if(i!=planCache.end())return i->second;vector<I> ps;for(I l=5;l<=100000;l+=2)if(M%(l-1)==0&&prime(l))ps.push_back(l);vector<I> factors={8};I r=M/8;while(r%2==0){factors.push_back(2);r/=2;}for(I k:{13,11,3,5,7})while(r%k==0){factors.push_back(k);r/=k;}if(r>1){assert(prime(r));factors.push_back(r);r=1;}assert(r==1);vector<Level> out;I m=1;for(I k:factors){I n=m*k;vector<I> v;for(I l:ps)if(n%(l-1)==0&&m%(l-1)!=0)v.push_back(l);out.push_back({k,v});m=n;}assert(m==M);planCache[M]=out;return out;}
struct Fix {Solver s;I a,E0,budget,per;bool cut=false; Fix(I R,I S,I u,I a,vector<Level> lv,I budget):s(R,S,u,lv,budget),a(a),E0(0),budget(budget),per(32768){}bool go(size_t i,I m,I j,I e){if(i==s.levels.size()){s.wJ=j;s.wE=e;return true;}I k=s.levels[i].k,n=m*k;I pr=gcd(n,s.R);I pe=gcd(n,per);for(I x=0;x<k;x++){I J=j+x*m;if((J+s.S*a)%pr||gcd(J,gcd(n,s.S))!=1||gcd(J,gcd(n,s.R))!=1)continue;for(I z=0;z<k;z++){I E=e+z*m;if(E%pe!=E0%pe||gcd(E,gcd(n,s.u))!=1)continue;if(++s.nodes>budget){cut=true;return false;}bool ok=true;for(auto &tb:s.ts[i])if(!tb.ok(J,E)){ok=false;break;}if(ok&&go(i+1,n,J,E))return true;if(cut)return false;}}return false;}};

#include <bitset>
using Mask=bitset<4096>; // supports prime multiplier up to 61; 17 in this run
I eg(I a,I b,I &x,I &y){if(!b){x=1;y=0;return a;}I s,t,g=eg(b,a%b,s,t);x=t;y=s-(a/b)*t;return g;}
I md(__int128 v,I m){I z=v%m;return z<0?z+m:z;}
struct MTab{Table t;I m,k;unordered_map<uint64_t,Mask> masks;MTab(I l,I R,I S,I u,I m,I k):t(l,R,S,u),m(m),k(k){}Mask get(I j,I e){I L=t.l-1;j%=L;e%=L;uint64_t key=j*L+e;auto it=masks.find(key);if(it!=masks.end())return it->second;Mask a;for(I i=0;i<k;i++)for(I h=0;h<k;h++)if(t.ok(j+i*m,e+h*m))a.set(i*k+h);if(masks.size()<20000)masks.emplace(key,a);return a;}};
struct Collect{Fix &f;vector<pair<I,I>> pairs;I cap;bool complete=true;Collect(Fix &f,I cap):f(f),cap(cap){}void walk(size_t h,I m,I j,I e){if(!complete)return;if(h==f.s.levels.size()){pairs.emplace_back(j,e);return;}I k=f.s.levels[h].k,n=m*k;I pr=gcd(n,f.s.R),pe=gcd(n,f.per);for(I x=0;x<k;x++){I J=j+x*m;if((J+f.s.S*f.a)%pr||gcd(J,gcd(n,f.s.S))!=1||gcd(J,gcd(n,f.s.R))!=1)continue;for(I z=0;z<k;z++){I E=e+z*m;if(E%pe!=f.E0%pe||gcd(E,gcd(n,f.s.u))!=1)continue;if(++f.s.nodes>cap){complete=false;return;}bool ok=true;for(auto &tb:f.s.ts[h])if(!tb.ok(J,E)){ok=false;break;}if(ok)walk(h+1,n,J,E);if(!complete)return;}}}};
struct State47 {I u,a,m,A,z,S; vector<pair<I,I>> pairs;bool complete;};
vector<I> newps47(I m,I k){vector<I> v;for(I l=5;l<=100000;l+=2)if(m*k%(l-1)==0&&m%(l-1)!=0&&prime(l))v.push_back(l);return v;}
State47 lift47(State47 const &p,I A,I z,I k){I S=repFast(A,z,p.m*k);assert(S>=0);I M=p.m*k;I x,y;assert(eg(p.A,p.S,x,y)==1);I lam=md((__int128)x*A+(__int128)y*S,p.m);assert(gcd(lam,p.m)==1&&md((__int128)lam*p.A-A,p.m)==0&&md((__int128)lam*p.S-S,p.m)==0);State47 out{p.u,p.a,M,A,z,S,{},p.complete};auto ls=newps47(p.m,k);vector<MTab> masks;vector<Table> dt;for(size_t i=0;i<ls.size();i++){if(i<8)masks.emplace_back(ls[i],A,S,p.u,p.m,k);else dt.emplace_back(ls[i],A,S,p.u);}Mask full;for(I i=0;i<k*k;i++)full.set(i);I cap=10000000,visited=0;for(auto [j,e]:p.pairs){if(++visited>cap){out.complete=false;return out;}I j0=md((__int128)lam*j,p.m);Mask mask=full;for(auto &t:masks){mask &=t.get(j0,e);if(mask.none())break;}for(size_t b=mask._Find_first();b<4096;b=mask._Find_next(b)){I J=j0+(b/k)*p.m,E=e+(b%k)*p.m;if((J+S*p.a)%A||gcd(J,gcd(M,S))!=1||gcd(J,gcd(M,A))!=1||gcd(E,gcd(M,p.u))!=1)continue;bool ok=true;for(auto &t:dt)if(!t.ok(J,E)){ok=false;break;}if(ok){out.pairs.emplace_back(J,E);if(out.pairs.size()>=2000000){out.complete=false;return out;}}}}return out;}

// Refinement of a complete residue set for an arbitrary fixed-a witness.
// The multiplier is selected from unused primes.  All valid child charts are enumerated.
vector<I> ks48={17,19,23,29,31,37,41,43,47,53,59,61};
void row48(State47 const &p,State47 const &q,I k,const string& result){
 auto w=q.pairs.empty()?make_pair((I)-1,(I)-1):q.pairs.front();
 for(auto [j,e]:q.pairs)cerr<<"PAIR "<<q.u<<" "<<q.a<<" "<<q.m<<" "<<q.A<<" "<<q.z<<" "<<q.S<<" "<<j<<" "<<e<<"\n";
 cout<<p.u<<","<<p.a<<","<<p.m<<","<<p.A<<","<<p.z<<","<<k<<","<<q.m<<","<<q.A<<","<<q.z<<","<<q.S<<","<<result<<","<<q.complete<<","<<q.pairs.size()<<","<<w.first<<","<<w.second<<endl;
}
void tail48(State47 const &p,int depth){
 if(depth>=6)return;
 I k=0;
 for(I l:ks48)if(p.m%l && p.m<1000000000000000LL/l){k=l;break;}
 if(!k)return;
 for(auto [A,z]:children(p.A,p.z,p.m,k)){
  I M=p.m*k,S=repFast(A,z,M);
  if(S<0){State47 q{p.u,p.a,M,A,z,S,{},true};row48(p,q,k,"INVALID");continue;}
  if(A>=1000000000000LL){State47 q{p.u,p.a,M,A,z,S,{},true};row48(p,q,k,"CAP");continue;}
  State47 q=lift47(p,A,z,k);
  row48(p,q,k,q.pairs.empty()?(q.complete?"EXCLUDED":"LIMIT"):"WITNESS");
  if(q.complete&&!q.pairs.empty())tail48(q,depth+1);
 }
}
int main(){
 I u,a,A,z0,n;
 cout<<"u,a,parentM,parentA,parentz,k,M,A,z,S,result,complete,pairs,J,E\n";
 while(cin>>u>>a>>A>>z0>>n){
  I m=8648640,S=repFast(A,z0,m);
  Fix f(A,S,u,a,planFor(m),100000000);
  Collect C(f,100000000); C.walk(0,1,0,0);
  State47 p{u,a,m,A,z0,S,move(C.pairs),C.complete};
  cerr<<"root "<<u<<" "<<a<<" "<<A<<" "<<z0<<" pairs="<<p.pairs.size()<<" complete="<<p.complete<<endl;
  for(I i=0;i<n;i++){
   I z1;cin>>z1;
   State47 q=lift47(p,A,z1,a);
   cerr<<"parent "<<u<<" "<<a<<" "<<A<<" "<<z1<<" pairs="<<q.pairs.size()<<" complete="<<q.complete<<endl;
   row48(p,q,a,q.pairs.empty()?(q.complete?"EXCLUDED":"LIMIT"):"WITNESS");
   if(q.complete&&!q.pairs.empty())tail48(q,0);
  }
 }
}
