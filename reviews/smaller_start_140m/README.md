# Review scripts: smaller-start exclusion through 140 million

Scripts for the review entry of 26 December 2026 in [REVIEWS.md](../../REVIEWS.md). Run them from any directory.

| Script | What it checks | Result |
| --- | --- | --- |
| `python3 audit_logs.py` | The five `middle_reconstruct_*M.log` files: contiguous runs, start counts per block, totals equal to block sums, zero unresolved | 124 runs covering 16,000,001–140,000,000, no gap, no problem ([audit_logs.log](audit_logs.log)) |
| `gcc -O3 -o dsieve dsieve.c -lm`, then `./dsieve 50000000000 100000000 1` and `./dsieve 100000000000 100000000 50000000001` | Every $t\le10^{11}$ with $D(t)=\operatorname{sf}(t(t+1)(t+2))\le10^8$, by a segmented square-part sieve. It uses no Pell theory | Exactly the 3,639 `Point` lines of `quartic_100m.log`, with the same $(t,D)$ (about 35 minutes per half) |
| `python3 genuine_pell.py 3000 20` | Every genuine Pell point $t=T_k-1$ with squarefree $d\le3000$ and $T_k<10^{20}$ passes `middle_reconstruct.check` and is reconstructed | 5,051 points, all `reconstructed_anchor` |
| `python3 own_pattern.py 3000 850` | 3,000 random anchors in 139–140 million, each with its own pattern (partner $y=x$), pass the residue, linked and simultaneous sieves | All pass |

Reruns of the driver, compared line by line with the committed logs:

    python3 extend_middle_reconstruct.py --lo 139000001 --hi 140000000 --block-size 100000 --workers 2 --bound 100000000
    python3 extend_middle_reconstruct.py --lo 22000001 --hi 23000000 --block-size 100000 --workers 2 --bound 5000000

Both reproduce their ten block lines and totals exactly (281 s and 371 s on 2 cores, Python 3.12). `python3 quartic_anchor_check.py quartic_100m.log` reproduces `quartic_anchor_100m.log` exactly.
