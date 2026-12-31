#define STREAM60_LIBRARY
#include "stream60.cpp"
struct Search60{
 I A,S,u,M,limit,nodes=0,wJ=-1,wE=-1;bool complete=true;
 vector<Level> lv;vector<vector<T49>> ts;
 Search60(I A,I S,I u,I M,I lim):A(A),S(S),u(u),M(M),limit(lim),lv(plan49(A,M,0)){
  for(auto &lev:lv){ts.emplace_back();for(I l:lev.ps)ts.back().emplace_back(l,A,S,u);}
 }
 bool go(size_t i,I m,I j,I e){
  if(i==lv.size()){wJ=j;wE=e;return true;}
  I k=lv[i].k,n=m*k;
  for(I x=0;x<k;x++){
   I J=j+x*m;if(gcd(J,gcd(n,A))!=1||gcd(J,gcd(n,S))!=1)continue;
   for(I z=0;z<k;z++){
    I E=e+z*m;if(!good60(A,S,u,n,J,E))continue;
    if(++nodes>limit){complete=false;return false;}
    bool ok=true;for(auto &tb:ts[i])if(!tb.ok(J,E)){ok=false;break;}
    if(ok&&go(i+1,n,J,E))return true;if(!complete)return false;
   }
  }
  return false;
 }
};
int main(int argc,char **argv){
 I lim=argc>1?stoll(argv[1]):30000000;
 I u,m,A,z,k;
 cout<<"u,M,A,z,S,result,complete,nodes,J,E\n";
 while(cin>>u>>m>>A>>z>>k){
  if(k==1){
   I S=rep(A,z,m);Search60 f(A,S,u,m,lim);f.go(0,1,0,0);
   cout<<u<<","<<m<<","<<A<<","<<z<<","<<S<<","<<(f.wJ>=0?"WITNESS":f.complete?"EXCLUDED":"LIMIT")<<","<<f.complete<<","<<f.nodes<<","<<f.wJ<<","<<f.wE<<endl;
  }else{
   I M=m*k;
   for(auto [B,w]:children(A,z,m,k)){
    I S=rep(B,w,M);assert(S>=0);
    if(B>=420000000000LL){cout<<u<<","<<M<<","<<B<<","<<w<<","<<S<<",CAP,1,0,-1,-1"<<endl;continue;}
    Search60 f(B,S,u,M,lim);f.go(0,1,0,0);
    cout<<u<<","<<M<<","<<B<<","<<w<<","<<S<<","<<(f.wJ>=0?"WITNESS":f.complete?"EXCLUDED":"LIMIT")<<","<<f.complete<<","<<f.nodes<<","<<f.wJ<<","<<f.wE<<endl;
   }
  }
 }
}
