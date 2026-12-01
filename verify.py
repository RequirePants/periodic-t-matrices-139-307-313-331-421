#!/usr/bin/env python3
"""
Standalone zero-dependency exact-integer verifier for periodic T-matrices of prime orders
139, 307, 313, 331 (two independent non-equivalent witnesses), and 421, together with
Cooper-Wallis Goethals-Seidel Hadamard assembly checks and built-in negative controls.

Requires ONLY the Python 3.10+ standard library (zero external dependencies).
"""
from __future__ import annotations

import hashlib
import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent
DATA = ROOT / "data"


def parse_txt(path: pathlib.Path) -> tuple[list[list[int]], str]:
    raw = path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    lines = raw.decode("ascii").splitlines()
    if len(lines) != 4:
        raise ValueError(f"{path.name}: expected 4 lines, got {len(lines)}")
    mp = {"0": 0, "+": 1, "-": -1}
    seqs = []
    for line in lines:
        seqs.append([mp[ch] for ch in line])
    return seqs, sha


def paf_cyclic(seq: list[int]) -> list[int]:
    n = len(seq)
    return [sum(seq[i] * seq[(i + s) % n] for i in range(n)) for s in range(n)]


def npaf_nonzero_count(seqs: list[list[int]]) -> int:
    n = len(seqs[0])
    nz = 0
    for s in range(1, n):
        v = sum(sum(seq[i] * seq[i + s] for i in range(n - s)) for seq in seqs)
        if v != 0:
            nz += 1
    return nz


def verify_t_quadruple(seqs: list[list[int]], p: int) -> tuple[list[int], list[int]]:
    if len(seqs) != 4 or any(len(r) != p for r in seqs):
        raise AssertionError(f"Expected 4 sequences of length {p}")
    # 1. Exact ternary {-1, 0, 1} entries & pairwise disjoint full support coverage
    for i in range(p):
        col = [seqs[k][i] for k in range(4)]
        if any(v not in (-1, 0, 1) for v in col):
            raise AssertionError(f"Non-ternary entry at index {i}: {col}")
        if sum(abs(v) for v in col) != 1:
            raise AssertionError(f"Support not disjoint/covering at index {i}: {col}")

    # 2. Exact periodic autocorrelation sum = p * delta_0
    pafs = [paf_cyclic(r) for r in seqs]
    for s in range(p):
        tot = pafs[0][s] + pafs[1][s] + pafs[2][s] + pafs[3][s]
        exp = p if s == 0 else 0
        if tot != exp:
            raise AssertionError(f"Total PAF mismatch at lag {s}: {tot} != {exp}")

    rsums = [sum(r) for r in seqs]
    wts = [sum(abs(x) for x in r) for r in seqs]
    if sum(x * x for x in rsums) != p:
        raise AssertionError(f"Sum of squared row sums != {p}: {rsums}")
    if sum(wts) != p:
        raise AssertionError(f"Sum of weights != {p}: {wts}")
    return rsums, wts


def verify_cooper_wallis_w1(seqs: list[list[int]], p: int) -> None:
    """
    Verify the Cooper-Wallis (w=1) Goethals-Seidel Hadamard quadruple (A, B, C, D) on Z_p:
      A =  T0 + T1 + T2 + T3
      B = -T0 + T1 + T2 - T3
      C = -T0 - T1 + T2 + T3
      D = -T0 + T1 - T2 + T3
    Check that A, B, C, D are +-1 sequences with sum PAF = 4p * delta_0,
    which guarantees H(4p) = GS(circ(A), circ(B), circ(C), circ(D)) satisfies H H^T = 4p I_{4p}.
    """
    t0, t1, t2, t3 = seqs
    A = [t0[i] + t1[i] + t2[i] + t3[i] for i in range(p)]
    B = [-t0[i] + t1[i] + t2[i] - t3[i] for i in range(p)]
    C = [-t0[i] - t1[i] + t2[i] + t3[i] for i in range(p)]
    D = [-t0[i] + t1[i] - t2[i] + t3[i] for i in range(p)]
    for name, vec in (("A", A), ("B", B), ("C", C), ("D", D)):
        if any(v not in (-1, 1) for v in vec):
            raise AssertionError(f"Cooper-Wallis {name} not +-1")
    pA, pB, pC, pD = paf_cyclic(A), paf_cyclic(B), paf_cyclic(C), paf_cyclic(D)
    for s in range(p):
        tot = pA[s] + pB[s] + pC[s] + pD[s]
        exp = 4 * p if s == 0 else 0
        if tot != exp:
            raise AssertionError(f"Cooper-Wallis H({4*p}) PAF mismatch at lag {s}: {tot} != {exp}")


def verify_entry(
    witness_id: str,
    expected_p: int,
    stab_gen: int | None = None,
    twist_u: int | None = None,
) -> dict:
    meta = json.loads((DATA / f"{witness_id}.json").read_text(encoding="utf-8"))
    seqs, sha = parse_txt(DATA / f"{witness_id}.txt")
    assert meta["order"] == expected_p
    assert meta["sequences"] == seqs, f"{witness_id}: JSON and TXT mismatch"
    assert meta["canonical_txt_sha256"] == sha, f"{witness_id}: SHA-256 mismatch"

    rsums, wts = verify_t_quadruple(seqs, expected_p)
    assert rsums == meta["row_sums"], f"{witness_id}: row sums mismatch"
    assert wts == meta["support_weights"], f"{witness_id}: weights mismatch"

    # Verify claimed multiplier stabilizer / 3-cycle twist symmetry
    if stab_gen is not None:
        for k in range(4):
            assert all(
                seqs[k][(stab_gen * i) % expected_p] == seqs[k][i] for i in range(expected_p)
            ), f"{witness_id}: stabilizer <{stab_gen}> failed on block {k}"
    if twist_u is not None:
        # Block 0 fixed; blocks (1, 2, 3) cyclically permuted in one of the two 3-cycle directions
        assert all(
            seqs[0][(twist_u * i) % expected_p] == seqs[0][i] for i in range(expected_p)
        ), f"{witness_id}: twist u={twist_u} does not fix block 0"
        fwd = all(
            seqs[b][(twist_u * i) % expected_p] == seqs[nxt][i]
            for b, nxt in ((1, 2), (2, 3), (3, 1))
            for i in range(expected_p)
        )
        bwd = all(
            seqs[b][(twist_u * i) % expected_p] == seqs[nxt][i]
            for b, nxt in ((1, 3), (3, 2), (2, 1))
            for i in range(expected_p)
        )
        assert fwd or bwd, f"{witness_id}: 3-cycle twist u={twist_u} failed"

    # Honesty guard: confirm exact NPAF nonzero lag count
    nz = npaf_nonzero_count(seqs)
    assert nz == meta["aperiodic_npaf_nonzero_lags"]

    # Cooper-Wallis H(4p) exact check
    verify_cooper_wallis_w1(seqs, expected_p)

    # Negative control: flip sign of a single nonzero entry and confirm rejection
    corrupted = [r[:] for r in seqs]
    for k in range(4):
        if corrupted[k][0] != 0:
            corrupted[k][0] *= -1
            break
    try:
        verify_t_quadruple(corrupted, expected_p)
    except AssertionError:
        pass
    else:
        raise AssertionError(f"{witness_id}: negative control FAILED to reject corrupted witness!")

    print(
        f"PASS {witness_id:10s} | p={expected_p:3d} | rsums={str(rsums):16s} | "
        f"wts={str(wts):17s} | npaf_nz={nz}/{expected_p - 1} | H({4*expected_p}) & neg-ctrl OK "
        f"[{sha[:12]}...]"
    )
    return meta


def main() -> int:
    m139 = verify_entry("T139", 139, stab_gen=None, twist_u=96)
    m307 = verify_entry("T307", 307, stab_gen=17, twist_u=287)
    m313 = verify_entry("T313", 313, stab_gen=103, twist_u=None)
    m331_f = verify_entry("T331_fable", 331, stab_gen=64, twist_u=203)
    m331_n = verify_entry("T331_neon", 331, stab_gen=64, twist_u=203)
    m421 = verify_entry("T421", 421, stab_gen=383, twist_u=None)

    # Confirm non-equivalence of the two independent T(331) witnesses via invariant weight multisets
    assert sorted(m331_f["support_weights"]) != sorted(m331_n["support_weights"])
    print(
        f"\nVerified T331_fable {sorted(m331_f['support_weights'])} and "
        f"T331_neon {sorted(m331_n['support_weights'])} are non-equivalent witnesses of T(331)."
    )
    print(
        "ALL 6 PERIODIC T-MATRIX WITNESSES (ORDERS 139, 307, 313, 331x2, 421), "
        "COOPER-WALLIS H(4p) CHECKS, AND NEGATIVE CONTROLS PASSED."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
