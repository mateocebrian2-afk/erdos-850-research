// Second check for HIGH_POWERS.md. Use GNU C++17 with assertions enabled.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Z = __int128_t;
Z square(Z x) { return x*x; }
Z fourth(Z x) { return square(square(x)); }
Z cube(Z x) { return x*x*x; }
constexpr int limit = 1<<20;
const Z roof = 48*fourth(limit);

int floor4(Z n) {
    int lo=0, hi=4*limit;
    while(hi-lo>1) {
        int mid=(hi+lo)/2;
        if(fourth(mid)<=n) lo=mid;
        else hi=mid;
    }
    return lo;
}

vector<int> excesses{1};
vector<Z> powers;
long long starts=0, pairs_seen=0, divisions=0;
void small(int Q,Z R) {
    starts++;
    // Check both possible gaps by divisibility alone. Rounding the radius
    // up adds candidates, and no support or orientation test is needed.
    Z den=max(1,Q-2), band=(2*R+den-1)/den;
    Z low=max(Z(16),R-band), high=R+band;
    auto test=[&](Z U){
        if(U==R) return;
        ++pairs_seen;
        Z diff=U>R?U-R:R-U;
        if((2*(R-1))%diff==0) {
            Z twoXi=2*(R-1)/diff;
            // gaps 1,2. Check both signs through the exact ratio ordering.
            for(int gap : {1,2}) {
                if(gap==1 && twoXi%2)continue;
                Z Xi=gap*twoXi/2, Xj=Xi+(U>R?gap:-gap);
                if(Xj>0 && Xj%Q==0) ++divisions;
            }
        }
    };
    for(int t=floor4(low-1)+1; t<=floor4(high); ++t) test(fourth(t));
    for(auto it=lower_bound(powers.begin(),powers.end(),low);
        it!=powers.end() && *it<=high; ++it) test(*it);
}

void large(){
    long long pass=0, validQ=0, hits=0;
    for(int h : {1,2})for(int g : {-h,h})for(int t=1;t<=13;++t) {
        int bound=7+12*(h==2?1024:1)/(t*t);
        for(int v=-bound;v<=bound;v++){
            if(!v) continue;
            // Evaluate Q directly from the polynomial before reconstructing N.
            long long C=square(fourth(t))+g*cube(v);
            for(int e : excesses) {
                if(C%e)continue;
                ++pass;
                Z A=h*h*e, d=Z(v)*v*cube(t);
                Z num=square(cube(A))*fourth(g)+3*fourth(A)*v*cube(g)
                    -2*cube(A)*square(g)*fourth(t)+3*square(A)*square(v)*square(g)
                    -3*A*v*g*fourth(t)+C;
                if(num<=d*limit || num%(d*square(cube(e))))continue;
                ++validQ;
                Z Q=num/d;
                // The product N L is known. Use N's rational expression.
                Z top=A*fourth(t)-square(g*square(A)+v), bottom=Z(v)*t*t;
                if(top%bottom)continue;
                Z N=top/bottom;
                if(N<=1000 || 3*N<=fourth(e) || (A*Q-t)%N)continue;
                Z L=(A*Q-t)/N;
                assert(L>0 && L<(Z(1)<<62)); // for the final square only
                if(square(L)-g*N==Q*t) ++hits;
            }
        }
    }
    cout<<"excess_values constant_pass polynomial_Q_pass survivors\n";
    cout<<excesses.size()<<" "<<pass<<" "<<validQ<<" "<<hits<<"\n";
    assert(!hits);
}

int main(){
    for(Z q=2;;++q){
        Z U=1;
        for(int i=1;i<=25;++i)U*=q;
        if(U>roof)break;
        for(;U<=roof;U*=q) powers.push_back(U);
    }
    sort(powers.begin(),powers.end());
    vector<bool> composite(limit+1,false);
    for(int p=2;p<=limit;++p){
        if(composite[p])continue;
        for(int i=p+p;i<=limit;i+=p)composite[i]=true;
        int v=0;
        for(long long Q=p;Q<=limit;Q*=p){
            ++v;
            if(Q<100000)excesses.push_back(Q);
            Z R=fourth(Q);
            for(int d=0;d<=v/6;d++,R*=p)small(Q,R);
        }
    }
    cout<<"prime_power_rows nearby_with_repetitions exact_placements\n";
    cout<<starts<<" "<<pairs_seen<<" "<<divisions<<"\n";
    assert(!divisions);
    large();
}
