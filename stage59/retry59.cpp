#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <map>
#include <memory>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using I=int64_t;
I powmod(I a,I n,I l){I r=1;while(n){if(n&1)r=r*a%l;a=a*a%l;n>>=1;}return r;}
bool prime(I x){if(x<2)return false;for(I d=2;d*d<=x;d++)if(x%d==0)return false;return true;}
struct Level { I k; vector<I> ps; };
vector<Level> base={{8,{5}},{2,{17}},{3,{7,13}},{7,{29,43,113,337}},{3,{19,37,73,127,1009}},{5,{11,31,41,61,71,181,211,241,281,421,631,2521}},{3,{109,271,379,433,541,757,2161,7561,15121}},{2,{97,673,2017,3361,30241}},{2,{193,449,577,8641,12097,20161}},{11,{23,67,89,199,331,353,397,463,617,661,881,991,1321,2113,2311,2377,2971,3169,3697,4159,4621,5281,6337,7393,8317,9241,16633,18481,19009,23761}}};
struct PrimeData { I l,L;vector<int> lg,el,wu;PrimeData(I l,I u):l(l),L(l-1),lg(l,-1),el(l-1),wu(l){vector<I> factors;I n=L;for(I p=2;p*p<=n;p++)if(n%p==0){factors.push_back(p);while(n%p==0)n/=p;}if(n>1)factors.push_back(n);I root=2;for(;;root++){bool yes=true;for(I p:factors)if(powmod(root,L/p,l)==1){yes=false;break;}if(yes)break;}I x=1;for(I i=0;i<L;i++){assert(lg[x]<0);lg[x]=i;el[i]=x;x=x*root%l;}assert(x==1);for(I x=0;x<l;x++)wu[x]=powmod(x+1,u,l);}};
map<pair<I,I>,unique_ptr<PrimeData>> sharedTables;
PrimeData* dataFor(I l,I u){auto k=make_pair(l,u);auto &d=sharedTables[k];if(!d)d=make_unique<PrimeData>(l,u);return d.get();}
struct Table { I l,R,S,u,g,inv;PrimeData *d;unordered_map<uint64_t,bool> cache; Table(I l,I R,I S,I u):l(l),R(R%(l-1)),S(S%(l-1)),u(u),g(gcd(R,l-1)),inv(0),d(dataFor(l,u)){assert(gcd(S,g)==1);if(g>1){for(I x=1;x<g;x++)if(x*S%g==1){inv=x;break;}assert(inv);}} bool ok(I j,I e){I L=l-1;j%=L;e%=L;uint64_t key=j*L+e;auto it=cache.find(key);if(it!=cache.end())return it->second;I v=d->el[(e*d->lg[3])%L],w=(j*d->lg[2])%L;I i0=(g-(w%g)*inv%g)%g;bool yes=false;for(I i=i0;i<L;i+=g){I x=d->el[i];if(x==l-1)continue;I y=(v*d->wu[x]+l-1)%l;if(y && R*d->lg[y]%L==(w+S*i)%L){yes=true;break;}}if(cache.size()<500000)cache.emplace(key,yes);return yes;} };
bool oldFilter=false;
bool bitOK(I R,I S,I u,I m,I J,I E){m=gcd(m,(I)60480);J%=m;E%=m;I h=gcd(m,(I)4096);if(E%h==0)return true;for(I a:{5,7,11,13}){I v=1LL<<(a-2);if(E%v==0&&E%(2*v)!=0&&(J+S*a)%gcd(m,R)==0&&(5*E+u*v)%gcd(h,8*v)==0)return true;}return false;}
bool detOK(I R,I S,I u,I J,I E){J%=60480;E%=60480;for(I l:{5,7})if(J%l==0 && powmod((powmod(3,E+u,l)+l-1)%l,R,l)!=powmod(2,J+S,l))return false;return true;}
bool q59(I R,I S,I u,I n,I J,I E){for(I l:{5,7,11,13,17,19,23,29})if(n%l==0&&n%(l-1)==0&&J%l==0){I y=(powmod(3,E+u,l)+l-1)%l;if(!y||powmod(y,R,l)!=powmod(2,J+S,l))return false;}return true;}
struct Solver { I R,S,u,limit,nodes=0,wJ=-1,wE=-1; bool stopped=false; vector<Level> levels;vector<vector<Table>> ts; Solver(I R,I S,I u,vector<Level> lv,I lim):R(R),S(S),u(u),limit(lim),levels(lv){I m=1;for(auto &lev:levels){m*=lev.k;ts.emplace_back();for(I p:lev.ps){assert(prime(p)&&p>3&&p<100000000&&m%(p-1)==0);ts.back().emplace_back(p,R,S,u);}}}
bool walk(size_t h,I m,I j,I e){if(h==levels.size()){if(oldFilter&&!detOK(R,S,u,j,e))return false;wJ=j;wE=e;return true;}I k=levels[h].k,n=m*k;for(I i=0;i<k;i++){I J=j+i*m;if(gcd(J,gcd(n,R))!=1||gcd(J,gcd(n,S))!=1)continue;for(I z=0;z<k;z++){I E=e+z*m;I req=(R%5!=0?8:R%7!=0?32:64);if(E%gcd(n,req)||gcd(E,gcd(n,u))!=1)continue;if(oldFilter&&(!bitOK(R,S,u,n,J,E)||!q59(R,S,u,n,J,E)))continue;if(++nodes>limit){stopped=true;return false;}bool ok=true;for(auto &tb:ts[h])if(!tb.ok(J,E)){ok=false;break;}if(ok&&walk(h+1,n,J,E))return true;if(stopped)return false;}}return false;}};
I rep(I A,I z,I m){I r=m/A;for(I s=z;s<m;s+=r)if(gcd(A,s)==1)return s;return -1;}
vector<pair<I,I>> children(I A,I z,I m,I k){vector<pair<I,I>> out;I r=m/A;for(I i=0;i<k;i++)out.emplace_back(A,z+i*r);out.emplace_back(A*k,(k*z)%r);return out;}
void emit(I u,I A,I z,I m,I lim,vector<Level> lv){I S=rep(A,z,m);if(S<0)return;Solver sol(A,S,u,lv,lim);bool w=sol.walk(0,1,0,0);cout<<u<<","<<A<<","<<z<<","<<A<<","<<S<<","<<m<<","<<(w?"WITNESS":sol.stopped?"LIMIT":"EXCLUDED")<<","<<sol.nodes<<","<<sol.wJ<<","<<sol.wE<<endl;}
vector<Level> extended(I k){auto lv=base;lv.push_back({1,{47521,55441,66529}});if(k>1){vector<I> ps;I M=665280*k;for(I l=5;l<=100000;l+=2)if(M%(l-1)==0&&665280%(l-1)!=0&&prime(l))ps.push_back(l);lv.push_back({k,ps});}return lv;}
int main(int argc,char **argv){I lim=argc>1?stoll(argv[1]):2000000;I only=argc>2?stoll(argv[2]):0;I minA=argc>3?stoll(argv[3]):0;I maxA=argc>4?stoll(argv[4]):60480;oldFilter=argc>5&&stoll(argv[5]);bool refine=argc>6&&stoll(argv[6]);cout<<"u,A,z,R,S,M,result,nodes,J,E\n";if(argc>7&&stoll(argv[7])){I u,A,z,k=stoll(argv[7]);while(cin>>u>>A>>z){if(k==11){for(auto [A2,z2]:children(A,z,60480,11))emit(u,A2,z2,665280,lim,extended(1));}else if(k==1)emit(u,A,z,665280,lim,extended(k));else for(auto [A2,z2]:children(A,z,665280,k))emit(u,A2,z2,665280*k,lim,extended(k));}return 0;}for(I u:{3,9}){if(only&&only!=u)continue;if(!minA){I z0=u==5?23:19;for(auto [A,z]:children(1890,z0,60480,11))emit(u,A,z,665280,lim,base);}else{auto lv=base;lv.pop_back();for(I A=60480;A>=minA;A--)if(A%6==0&&60480%A==0&&A<=maxA){for(I z=0;z<60480/A;z++)if(gcd(z,gcd(A,60480/A))==1){if(refine){for(auto [A2,z2]:children(A,z,60480,11))emit(u,A2,z2,665280,lim,base);}else emit(u,A,z,60480,lim,lv); }}}}}
