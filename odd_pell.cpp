// Verify the squarefree Pell obstruction for odd gap-two candidates.
// g++ -O3 -std=c++17 -fopenmp odd_pell.cpp -lgmpxx -lgmp -o odd_pell
#include <gmpxx.h>
#include <cassert>
#include <cstdint>
#include <cmath>
#include <iostream>
#include <vector>
#include <algorithm>
#ifdef NDEBUG
#error Assertions required
#endif
using Z=mpz_class;
using U=unsigned long;
static_assert(sizeof(U)==8);
struct Row { U x,f,g,r; };
static U root(U d){
    U a=std::sqrt((double)d);
    while(a*a>d)--a;
    while((a+1)*(a+1)<=d)++a;
    return a;
}
// Compose successive continued fraction matrices in small batches.
struct Mat {
    U a=1,b=0,c=0,d=1;
    void append(U t){
        U u=a*t+b,v=c*t+d;
        b=a;d=c;a=u;c=v;
    }
    void apply(Z& u,Z& v){
        Z w=u*a+v*c;
        v=u*b+v*d;
        u.swap(w);
    }
};
static bool smooth(Z value,U R){
    while(value>1){
        U h=mpz_gcd_ui(nullptr,value.get_mpz_t(),R);
        if(h==1)return false;
        mpz_divexact_ui(value.get_mpz_t(),value.get_mpz_t(),h);
    }
    return true;
}
static U examine(Row row,U& steps){
    U D=row.f*row.g;
    assert(D<=100000000000000UL && D%4==3 && row.r%D==0);
    U a0=root(D),m=0,q=1,a=a0;
    Z A=1,L=0,B=0,K=1;
    Mat mat;
    for(U n=1;;++n){
        assert(n<1000000000UL);
        assert(a<=2*a0 && mat.a<100000000000UL);
        mat.append(a);
        m=q*a-m;
        assert(m*m<D && (D-m*m)%q==0);
        q=(D-m*m)/q;
        a=(a0+m)/q;
        bool end=(q==1 && n%2==0);
        if(mat.a>=100000000000UL || end){
            mat.apply(A,L);
            mat.apply(B,K);
            mat=Mat();
        }
        if(end){
            steps=n;
            assert(A*A-D*B*B==1 && B>0);
            if(mpz_odd_p(A.get_mpz_t()))return 0;
            if(!smooth(B,row.r))return 1;
            if(!smooth(A-1,row.x) || !smooth(A+1,row.x+2))return 2;
            return 3;
        }
    }
}
int main(int argc,char**argv){
    assert(argc==2);
    U limit=std::stoul(argv[1]);
    assert(limit>=4 && limit<=10000000);
    std::vector<Row> rows;
    Row row{};
    while(std::cin>>row.x>>row.f>>row.g>>row.r){
        if(!row.x)break;
        assert(row.x%2==1 && row.x<=limit && row.f>=1 && row.g>=1 &&
            row.x%row.f==0 && (row.x+2)%row.g==0 && row.r>0 && (row.x*(row.x+2))%row.r==0);
        rows.push_back(row);
    }
    assert(std::cin && !row.x && row.f==limit && !row.g && !row.r);
    std::vector<U> types(rows.size()),steps(rows.size());
    #pragma omp parallel for schedule(dynamic,32)
    for(long i=0;i<(long)rows.size();i++)types[i]=examine(rows[i],steps[i]);
    U counts[4]={},total=0,big=0;
    for(U i=0;i<rows.size();++i){
        ++counts[types[i]];total+=steps[i];big=std::max(big,steps[i]);
        if(types[i]==3){
            auto t=rows[i];
            std::cout<<t.x<<" "<<t.f<<" "<<t.g<<" "<<t.r<<"\n";
        }
    }
    std::cerr<<"candidates "<<rows.size()<<" odd-A "<<counts[0]<<" outside-B "<<counts[1]
        <<" split "<<counts[2]<<" pending "<<counts[3]<<" CF steps "<<total<<" maximum "<<big<<"\n";
    std::cout<<"0 "<<limit<<" "<<rows.size()<<" "<<counts[3]<<"\n";
}
