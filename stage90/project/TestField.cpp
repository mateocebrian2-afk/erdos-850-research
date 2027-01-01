// Independent test of the local predicate. Enumerate sixth powers directly,
// with no primitive roots, logarithms, or lookup tables in the reference.
// g++ -std=c++17 -O3 TestField.cpp -o TestField
// ./TestField
#define main testMain
#include "crosscheck90.cpp"
#undef main
#include <random>

int main() {
    std::mt19937 rand(5522);
    int count = 0;
    for (int p = 5; p <= limit; ++p) {
        if (!prime(p) || periods.back() % (p-1)) continue;
        Field f(p);
        std::vector<int> s;
        std::vector<bool> seen(p);
        for (int y = 1; y < p; ++y) {
            int r = power(y,6,p);
            if (!seen[r]) s.push_back(r);
            seen[r] = true;
        }
        for (int j = 0; j < 20; ++j) {
            int u = 9+6*(rand()%734), A = (rand()%2?1:5), T = rand()%40320;
            for (int k = 0; k < 8; ++k) {
                int d = rand()%(periods.back()/6), R = rand()%(periods.back()/6);
                bool test = false;
                for (int r : s) {
                    int X = (1+(1<<A)*r)%p;
                    if (!X) continue;
                    int z = (power(3,T,p)*power(X,u,p)+p-1)%p;
                    if (z && power(z,6,p) == power(64,R,p)*power(r,d,p)%p) {
                        test = true;
                        break;
                    }
                }
                if (f.accepts({u,d,A,R,T}) != test) return 1;
                ++count;
            }
        }
    }
    std::cout << count << " local checks passed\n";
}
