## Verification scope

The exact checker verifies `data34.json` with GMP integer arithmetic and Python `Fraction`; it is not the Lean kernel. The optimization scripts are exploratory and need the earlier stage source directories (adjust their relative import paths when checking out the repository). Their numerical output is not part of the proof. `smallt_cert34.log` ends with an unsuccessful attempt at t=263, which is deliberately NOT excluded by TMin34.

The `Final34` theorem is an assembly candidate until every listed native check has returned successfully. The stages 32–34 cover the descending hypothesis `Baja23 ... 15` only; no claim is made about other branches or the full Erdős problem.
