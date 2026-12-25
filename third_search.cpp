// Use the unchanged GMP enumeration from SEVEN.md on the new ranges.
#define main previous_seven_driver
#include "seven_search.cpp"
#undef main
int main() {
    bool fail = search(168,8,8);
    fail |= search(189,9,9);
    fail |= search(210,10,209);
    fail |= search(1000,0,999);
    return fail;
}
