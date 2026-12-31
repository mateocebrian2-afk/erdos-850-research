# Stage 55 — arithmetic bridge to the finite sieve

## Scope and status

This is progress on the descending residual family with u=5 or 7, not a proof of the entire Erdős problem 850. The preceding Stage54 proved a conditional closure of all 73,029 rejected labels. This stage supplies local mathematical implications, with explicit structural hypotheses.

Input55 records the consequences needed from the archived descending equations (primality, coprimalities, parity, size, normalized exponents, determinant divisibility), and the equations themselves. These hypotheses are not axioms: they are explicit parameters. The old Mathlib project was restored and its dependencies cached; its full structural rebuild was not completed in this run. An adapter from the original cubic structure and the separate analytic cap still need to be attached to a final theorem.

## Verified Lean 4.24.0 + Mathlib proofs

* Arithmetic55: bounded nonnegative determinant representative, reduction to every divisor period, two determinant gcd filters, exponent gcd filters and exact parent/child determinant transport.
* Binary55 / Good55: the actual two equations imply the binary congruence, including the a=5,7 cases. All elementary checks in Stage51.good follow at stages whose 2-part divides 64.
* Prime55: finite trial divisions and exact modular-power/factor certificates imply primality and full order. Full order yields a discrete logarithm for every nonzero field element.
* LocalFacts55: from the real equations, at every auxiliary prime l>3 below p,q with l−1 dividing the stage period, the actual residues are nonzero and satisfy the two finite-field identities.
* Small55 / Direct55: these witnesses imply the existing table-log and direct-power checks, not a substitute checker. Direct55 proves the actual residue belongs to the orbit visited by directOK.
* QFilter55: if a small prime divides the determinant, the original determinant divisibility forces q≡1 and the additional qAll condition.
* Input55: derives all these at every divisor n of the chart modulus from the normalized slope and explicit arithmetic data.
* Plan55: proves Stage51.Compatible and Stage52.Compatible inductively for audited plans and hence the actual existing exclusion verifiers refute a compatible solution.
* Registry55: connects the 149 Stage54 auxiliary-prime certificates to real roots, verifies the full tables (including the larger tables in the pure roundPlan), and derives compatibility for the actual rootPlan (60480) and roundPlan (665280).
* Prepare55: proves the imperative hybrid preparation, including array IDs and periods, equals a pure recursive preparation; soundness of the ID assignment is proved, no assumption of correct indexing remains.
* Spec55: a lightweight finite check of the raw plan's prime registry and period divisibility implies compatibility with the actual hybrid implementation for both exponent requirements 8 and req54(A). The root and round hybrid specification checks also compile.

The key formal statements are Stage55.compatibleSpec55, Stage55.specCompatible8AndReq55, Stage55.rootCompatible55, Stage55.roundCompatible55, and Stage55.excludedHybridArithmetic55. No theorem assumes compatibility itself as a hypothesis. The code uses the standard Lean classical/quotient axioms and, for finite native_decide certificates, Lean's native compiler trust. See the included fresh axiom reports.

## Remaining work

Connect the finite plan audit lemmas to every actual Stage54/53 bundle (and their valid Case / Normalized54 labels); handle the extra and special parent-lift scopes using the now-proved determinant transport; discharge all named Input55 structural hypotheses from the original source; and attach the real-analytic Matveev cap B<420000000000. No new count of rejected original labels is claimed here.

Run reproduce55.sh with a Lake Mathlib v4.24.0 project (lake exe cache get after pinning Mathlib). This stage requires Mathlib, unlike many earlier finite-only modules. The archive includes earlier finite source and the actual dependencies; no downloaded Mathlib cache, environment-specific paths or private files are included.

## Stage53 scope data audit

ScopeData55 and ScopeBridge55 additionally certify a lightweight manifest extracted from the exact published Stage53 NativeGroup/NativeGrow plan literals: 333 source definitions, 20 distinct (period,specification) pairs and 587 distinct auxiliary prime/generator pairs. All 587 occur in the Stage49 prime certificates and have 3<l<10^8; all 371 small-field tables pass fieldOK. Lean proves every one of the 20 copied specifications has the necessary divisibility and registry properties and yields compatibility at exponent requirement 64 provided 35 divides the chart A. The TSV records the original module/name, period, index and SHA256 of each exact literal, and the extraction script reproduces the manifest. The copied definitions must still be formally identified with the original Stage53 entries and their aligned cases in the top-level theorem; this is not yet a proof of all the scope implications.

The separate Stage54 extraction covers 216 exact specification literals (86 alternate round-11, 115 reduced round-13, and 15 direct round-13). Its lightweight independent Python audit passes every period and registry check; the included TSV and generator identify the source definitions. Do not equate this supplemental audit with a Lean proof of the complete Stage54 compatibility theorem.
