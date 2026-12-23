"""Audit the new 40 blocks with the same independent prime-power count as at 20M."""
from audit_shared_extension import audit, prime_powers

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    totals = audit("mixed_extension_22m.log",20000001,22000000,prime_powers(22000002))
    assert totals["middle_budget"] == totals["middle_surviving"]
    print("Combined", sorted(totals.items()))
