#define main legacy_main
#include "../stage45/sieve45.cpp"
#undef main
// Exact q-aware determinant predicate, valid whenever l|m and l-1|m.
bool qtest(I R,I S,I u,I m,I J,I E){for(I l:{5,7,11,13,17,19,23,29,31,37,41,43,47})if(m%l==0&&m%(l-1)==0&&J%l==0){I y=(powmod(3,E+u,l)+l-1)%l;if(!y||powmod(y,R%(l-1),l)!=powmod(2,(J+S)%(l-1),l))return false;}return true;}
vector<I> allpr(I M){vector<I> p;for(I l=5;l<=100000;l+=2)if(M%(l-1)==0&&prime(l))p.push_back(l);return p;}
vector<Level> reordered(I R,I mode){const I M=8648640;auto ps=allpr(M);vector<I> factors; if(mode==0)factors={8,13,11,3,5,7,3,3,2,2,2};else if(mode==1)factors={8,11,13,7,3,5,2,3,3,2,2};else if(mode==2)factors={8,3,13,11,7,3,5,3,2,2,2};else if(mode==3)factors={8,7,13,11,3,5,2,2,3,3,2};else {factors={8,3,3,3,5,7,11,13,2,2,2};}I m=1;vector<Level> out;for(I k:factors){I n=m*k;vector<I> use;for(I l:ps)if(n%(l-1)==0&&(m%(l-1)!=0))use.push_back(l); // Most constraining periods first; smaller prime tie-break.
sort(use.begin(),use.end(),[&](I x,I y){I gx=gcd(R,x-1),gy=gcd(R,y-1);I ax=(x-1)/gx,ay=(y-1)/gy;if(ax!=ay)return ax<ay;return x<y;});out.push_back({k,use});m=n;}assert(m==M);return out;}

// Exact small-a constraint: J+Sa≡0 mod gcd(R,n) and E is prescribed on 2-power factor.
struct Fix {Solver s;I a,E0,budget;bool cut=false;Fix(I R,I S,I u,I a,vector<Level> lv,I budget):s(R,S,u,lv,budget),a(a),E0(0),budget(budget){}bool go(size_t i,I m,I j,I e){if(i==s.levels.size()){s.wJ=j;s.wE=e;return true;}I k=s.levels[i].k,n=m*k;I pr=gcd(n,s.R);I pe=gcd(n,32768LL);for(I x=0;x<k;x++){I J=j+x*m;if((J+s.S*a)%pr||gcd(J,gcd(n,s.S))!=1||gcd(J,gcd(n,s.R))!=1)continue;for(I z=0;z<k;z++){I E=e+z*m;if(E%pe!=E0%pe||gcd(E,gcd(n,s.u))!=1)continue;if(++s.nodes>budget){cut=true;return false;}bool ok=true;for(auto &tb:s.ts[i])if(!tb.ok(J,E)){ok=false;break;}if(ok&&go(i+1,n,J,E))return true;if(cut)return false;}}return false;}};
int main(int argc,char **argv){I maxnodes=argc>1?stoll(argv[1]):2000000;I u,A,z,S,a;cout<<"u,A,z,R,S,a,M,result,nodes,J,E\n";while(cin>>u>>A>>z>>S>>a){assert(gcd(a,A)==1);auto plan=reordered(A,0);I prefix=argc>2?stoll(argv[2]):plan.size();plan.resize(min<size_t>(prefix,plan.size()));Fix f(A,S,u,a,plan,maxnodes);bool ok=f.go(0,1,0,0);cout<<u<<","<<A<<","<<z<<","<<A<<","<<S<<","<<a<<",8648640,"<<(ok?"WITNESS":f.cut?"LIMIT":"EXCLUDED")<<","<<f.s.nodes<<","<<f.s.wJ<<","<<f.s.wE<<endl;}return 0;}
