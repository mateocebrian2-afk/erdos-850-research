// Exact all-prime scan below the proved Weil cutoff. C++17.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using u64=uint64_t;
u64 powmod(u64 a,u64 n,u64 q){u64 r=1;while(n){if(n&1)r=r*a%q;a=a*a%q;n>>=1;}return r;}
u64 C(u64 d){return 2*(d-1)*(d*d-d-1);}
u64 K(u64 d){return 4*d*d-1;}
bool safe(u64 d,u64 q){return q>K(d)&&(q-K(d))*(q-K(d))>C(d)*C(d)*q;}
int cutoff(int d){u64 lo=K(d)+1,hi=(C(d)+2*d+2)*(C(d)+2*d+2);
 while(lo<hi){u64 m=(lo+hi)/2;if(safe(d,m))hi=m;else lo=m+1;}
 assert(safe(d,lo)&&!safe(d,lo-1));return int(lo);}
int main(int argc,char**argv){
 vector<int> ds={2,3,4,5,7,8,9};
 int mx=cutoff(ds.back());vector<int> spf(mx+1),primes;
 for(int n=2;n<=mx;n++){if(!spf[n]){spf[n]=n;primes.push_back(n);}
   for(int p:primes){if(p>spf[n]||1LL*p*n>mx)break;spf[p*n]=p;}}
 vector<int> labels(mx+1);ofstream fs(argc>1?argv[1]:"bad_primes.tsv");
 assert(fs);fs<<"d\tq\tpatterns\n";
 for(int d:ds){int Q=cutoff(d),tested=0,bad=0,last=0;
   for(int q:primes){if(q>=Q)break;if(q<5||(q-1)%d)continue;tested++;
      u64 e=(q-1)/d; vector<int> roots;u64 g=0;
      for(int a=2;a<q;a++){g=powmod(a,e,q);roots.clear();u64 r=1;
         for(int j=0;j<d;j++){roots.push_back(int(r));r=r*g%q;}
         auto rs=roots;sort(rs.begin(),rs.end());rs.erase(unique(rs.begin(),rs.end()),rs.end());
         if(int(rs.size())==d)break;}
      for(int j=0;j<d;j++)assert(powmod(g,j,q)==u64(roots[j]));
      auto label=[&](int n){int p=spf[n];if(p!=n)return (labels[p]+labels[n/p])%d;
          int x=int(powmod(n,e,q));auto it=find(roots.begin(),roots.end(),x);assert(it!=roots.end());return int(it-roots.begin());};
      labels[1]=0;labels[2]=label(2);
      vector<char> seen(d*d*d);int count=0,target=d*d*d;
      for(int m=2;m<=q-2;m++){
         labels[m+1]=label(m+1);
         int key=(labels[m-1]*d+labels[m])*d+labels[m+1];
         if(!seen[key]){seen[key]=1;if(++count==target)break;}
      }
      if(count<target){fs<<d<<'\t'<<q<<'\t'<<count<<'\n';bad++;last=q;}
   }
   cout<<"DEGREE "<<d<<" cutoff "<<Q<<" primes "<<tested<<" bad "<<bad<<" last "<<last<<endl;
 }
}
