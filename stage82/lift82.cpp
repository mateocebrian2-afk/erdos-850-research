// Additional tests of Check82. No input files or unchecked candidate lists.
// c++ -std=c++17 -O3 -fopenmp lift82.cpp -o lift82
// OMP_NUM_THREADS=5 ./lift82 > lift82.log
#define PERIOD82_LIBRARY
#include "period82.cpp"

// For L=13 prove U=-2 modulo 55440*13. At every other L we can
// assume the first congruence modulo 55440 and test U=-2 modulo L.
// Only the counterexamples to the intended implication are lifted.
void extend(const vector<Row>& prior, int L) {
    require(prime(L) && gcd(L,base)==1);
    require(base%55440==0);
    vector<int> fields;
    for (int n=L; n<limit && n<=base*L; n+=L)
        if ((base*L)%n==0 && prime(n+1)) fields.push_back(n+1);
    // Each batch contains one lift of D, all lifts of R and U.
    vector<vector<u64>> counts(L,vector<u64>(fields.size()+1));
    vector<vector<Row>> tails(L);
    const int step=base/6;
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic)
#endif
    for (int i=0; i<L; ++i) {
        vector<Row> live;
        for (auto x:prior) {
            if (L!=13 && (x.U+2)%55440) continue;
            for (int j=0; j<L; ++j) for (int k=0; k<L; ++k) {
                int U=x.U+k*base;
                if ((U+2)%(55440*L)==0) continue;
                live.push_back({x.D+i*step,x.R+j*step,U});
            }
        }
        counts[i][0]=live.size();
        for (size_t z=0; z<fields.size() && !live.empty(); ++z) {
            Field F(fields[z],1);
            size_t count=0;
            int D=-1;
            for (auto x:live) {
                if (D!=x.D) { D=x.D; F.setD(D); }
                if (F.check(x.R,x.U)) live[count++]=x;
            }
            live.resize(count);
            counts[i][z+1]=count;
        }
        tails[i].swap(live);
    }
    cout<<"L="<<L<<" M="<<base*L<<" A=1 target="<<55440*L<<"\n";
    u64 total=0;
    for (size_t z=0; z<=fields.size(); ++z) {
        total=0;
        for (int i=0; i<L; ++i) total+=counts[i][z];
        if (!z) cout<<"start="<<total<<"\n";
        else cout<<fields[z-1]<<":"<<total<<" ";
        if (!total) break;
    }
    cout<<"\nsurvivors="<<total<<endl;
    vector<Row> rest;
    for (auto& v:tails) rest.insert(rest.end(),v.begin(),v.end());
    require(rest.size()==total);
    // Check82 at the doubled modulus implies every test at the
    // preceding one. Any failures must therefore lift from rest.
    int M=base*L;
    for (int j=0; j<3 && !rest.empty(); ++j) {
        rest=lift(rest,M,2,false);
        filter(rest,1,2*M,M,cout);
        M*=2;
    }
    cout<<"M checked="<<M<<" remaining="<<rest.size()<<endl;
    require(rest.empty());
}
int main() {
    vector<Row> prior;
    screen(1,prior);
    require(prior.size()==19928);
    for (int L:{13,17,19,23}) extend(prior,L);
    cout<<"PASS Stage82.lifts82\n";
}
