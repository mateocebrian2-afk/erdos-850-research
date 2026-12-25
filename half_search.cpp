// Odd bases. For the even base use audit_half.py after the LTE reduction.
#define main previous_seven_driver
#include "seven_search.cpp"
#undef main
int main() {
    bool fail = search(315,15,50);
    fail |= search(918,51,83);
    fail |= search(1344,84,1343);
    return fail;
}
