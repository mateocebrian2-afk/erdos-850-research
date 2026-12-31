#define main legacy_main
#include "../stage59/sieve59.cpp"
#undef main
#include <tuple>
// Exact inverse orientation: j is the signed residue Ac-Sa, not the
// positive inverse determinant. No descending q-filter is used.
bool inverseBit61(I A,I S,I n,I J,I E){
 I g=gcd(n,(I)4096);if(E%g==0)return true;
 for(I c=3;c<=13;c++){
   I v=1LL<<(c-2);
   if(E%v==0 && E%(2*v)!=0 && J%gcd(n,S)==A*c%gcd(n,S))return true;
 }
 return false;
}
vector<Level> levels61(I M){
 vector<Level> ls;I prior=1,tmp=M;
 for(I k:{2,3,5,7,11,13,17,19})while(tmp%k==0){
   I n=prior*k;vector<I> ps;
   for(I l=5;l<=M+1;l+=2)if(n%(l-1)==0&&prior%(l-1)!=0&&prime(l))ps.push_back(l);
   ls.push_back({k,ps});prior=n;tmp/=k;
 }
 assert(tmp==1&&prior==M);return ls;
}
struct Inv61{
 I A,S,u,M,limit,nodes=0,wJ=-1,wE=-1;bool complete=true;
 vector<Level> lv;vector<vector<Table>> ts;
 Inv61(I A,I S,I u,I M,I lim):A(A),S(S),u(u),M(M),limit(lim),lv(levels61(M)){
   for(auto &lev:lv){ts.emplace_back();for(I p:lev.ps)ts.back().emplace_back(p,A,S,u);}
 }
 bool go(size_t i,I m,I j,I e){
   if(i==lv.size()){wJ=j;wE=e;return true;}
   I k=lv[i].k,n=m*k;
   for(I x=0;x<k;x++){
     I J=j+x*m;if(gcd(J,gcd(n,A))!=1||gcd(J,gcd(n,S))!=1)continue;
     for(I z=0;z<k;z++){
       I E=e+z*m;
       if(E%gcd(n,(I)2)||gcd(E,gcd(n,u))!=1||!inverseBit61(A,S,n,J,E))continue;
       if(++nodes>limit){complete=false;return false;}
       bool ok=true;for(auto &t:ts[i])if(!t.ok(J,E)){ok=false;break;}
       if(ok&&go(i+1,n,J,E))return true;if(!complete)return false;
     }
   }
   return false;
 }
};
int main(int argc,char **argv){
 I M=argc>1?stoll(argv[1]):840,lim=argc>2?stoll(argv[2]):100000;
 I parts=argc>3?stoll(argv[3]):1,part=argc>4?stoll(argv[4]):0;
 cout<<"u,M,A,z,S,result,nodes,J,E\n";
 for(I u=1;u<M;u+=2)if((u/2)%parts==part){
  for(I A=6;A<=M;A+=6)if(M%A==0)for(I z=0;z<M/A;z++)if(gcd(z,gcd(A,M/A))==1){
   I S=rep(A,z,M);assert(S>=0);
   if(gcd(S,gcd(u,M/A))!=1){
     cout<<u<<","<<M<<","<<A<<","<<z<<","<<S<<",COPRIME,0,-1,-1\n";continue;
   }
   Inv61 f(A,S,u,M,lim);f.go(0,1,0,0);
   cout<<u<<","<<M<<","<<A<<","<<z<<","<<S<<","<<(f.wJ>=0?"WITNESS":f.complete?"EXCLUDED":"LIMIT")<<","<<f.nodes<<","<<f.wJ<<","<<f.wE<<"\n";
  }
  // Release per-u tables; all chart tables are destroyed at this point.
  sharedTables.clear();
 }
}
