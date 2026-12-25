// New degree threshold. See QUARTER_BOUND.md.
#define main previous_seven_driver
#include "seven_search.cpp"
#undef main
int main() {
    bool fail = search(609,29,608);
    fail |= search(2500,0,2499);
    return fail;
}
