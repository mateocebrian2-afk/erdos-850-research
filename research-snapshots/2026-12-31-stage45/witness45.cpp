#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;using I=long long;
I pw(I a,I n,I l){I r=1;for(;n;n/=2,a=a*a%l)if(n%2)r=r*a%l;return r;}
bool pr(I q){for(I d=2;d*d<=q;d++)if(q%d==0)return false;return q>1;}
int main(){I u,R,S,m,j,e;size_t checked=0;while(cin>>u>>R>>S>>m>>j>>e){assert(gcd(R,S)==1&&gcd(j,gcd(m,R*S))==1&&e%8==0&&gcd(e,gcd(m,u))==1);for(I l=5;l<=100000;l+=2)if(m%(l-1)==0&&pr(l)){I w=pw(2,j%(l-1),l),v=pw(3,e%(l-1),l);bool found=false;for(I x=1;x<l-1;x++){I y=(v*pw(x+1,u,l)+l-1)%l;if(y && pw(y,R%(l-1),l)==w*pw(x,S%(l-1),l)%l){found=true;break;}}if(!found){cerr<<"FAILED "<<u<<' '<<R<<' '<<S<<' '<<m<<' '<<j<<' '<<e<<' '<<l<<endl;return 1;}}++checked;}cout<<"Verified witnesses independently: "<<checked<<endl;}
