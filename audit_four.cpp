// Second implementation for FOUR_CLOSURE.md. No bit masks or inverse normalization.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <cassert>
#include <iostream>
#include <vector>
#include <numeric>
#include <algorithm>
#include <tuple>
using namespace std;

struct State { int D, r, t; };
struct Field {
    int l, n, length, e;
    vector<int> powers, logs, ids;
    vector<char> units;
    vector<vector<char>> possible;

    Field(int prime, int period, int sign):
        l(prime), n(l-1), length(period), e(sign), powers(n), logs(l,-1),
        ids(n*n,-1), units(n) {
        // Find an element giving a complete enumeration of all nonzero residues.
        for (int base=2; ; ++base) {
            assert(base<l);
            int y=1, j=0;
            do {
                powers[j++]=y;
                y=y*base%l;
            } while (y!=1);
            if (j==n) break;
        }
        for (int i=0; i<n; ++i) units[i]=(gcd(i,n)==1);
        int y=1;
        for (int j=0; j<length; ++j) {
            assert(logs[y]<0);
            logs[y]=j;
            y=2*y%l;
        }
        assert(y==1);
    }
    bool check(State s) {
        int a=s.D%n, b=s.r%n;
        int id=ids[a*n+b];
        if (id<0) {
            id=possible.size();
            possible.emplace_back(length,0);
            for (int i=0; i<n; ++i) {
                int j=i*a%n, k=i*b%n;
                if (units[i]) ids[j*n+k]=id;
                // p^d and p^(h-d) as the base varies through the field.
                int w=powers[j], q=powers[k], h=w*q%l;
                int mid=(8*w+e)%l, low=(4*w+e)%l;
                if (mid && (1+8*h*low)%l==0) continue;
                if (low && (1+4*h*mid)%l==0) continue;
                int rhs=(1+(mid*low%l)*q)%l;
                int t=logs[rhs];
                if (t!=-1) possible[id][t]=1;
            }
        }
        return possible[id][s.t%length];
    }
};

int minimum_factor(int t, int period, int e) {
    // At 2, the order has exactly one factor of 2. At odd primes use
    // p = 1 mod l if l divides ord_p(2).
    int f=1;
    while (period%(4*f)==0 && t%(4*f)==0) f*=2;
    for (int l: {5,7,11,13}) {
        if (period%l || t%l || period%(l-1)) continue;
        int val=1;
        for (int j=0; j<t%(l-1); ++j) val=2*val%l;
        if (val!=(e==1?46:22)%l) f*=l;
    }
    return f;
}
int main() {
    vector<bool> prime(4500,true);
    vector<pair<int,int>> tests;
    for (int l=2; l<4500; ++l) if (prime[l]) {
        for (int k=l+l; k<4500; k+=l) prime[k]=false;
        if (l==2) continue;
        int len=0, x=1;
        do { x=x*2%l; ++len; } while (x!=1);
        if (1441440%len==0) tests.emplace_back(l,len);
    }
    for (int e: {1,-1}) {
        vector<State> states;
        for (int r=21; r<=2001; r+=2)
            for (int D=(3*r-4)/2; D<=2999; ++D)
                if (gcd(D,r)==1) states.push_back({D,r,0});
        int old=2;
        cout<<"sign "<<e<<" pairs "<<states.size()<<endl;
        for (int period: {6,12,24,120,360,720,5040,10080,110880,1441440}) {
            assert(period%old==0);
            vector<State> next;
            for (auto s: states) {
                for (int t=s.t; t<period; t+=old) {
                    if (2*minimum_factor(t,period,e)*s.r<=2*s.D+s.r+2)
                        next.push_back({s.D,s.r,t});
                }
            }
            states.swap(next);
            for (auto [l,len]: tests) {
                if (period%len || old%len==0 || states.empty()) continue;
                Field f(l,len,e);
                auto it=remove_if(states.begin(),states.end(),[&](State s){return !f.check(s);});
                states.erase(it,states.end());
            }
            cout<<"period "<<period<<" states "<<states.size()<<endl;
            old=period;
        }
        assert(states.empty());
    }
}
