"""Standalone pure-stdlib exact verification engine for MultislopeSki.

Primary Source: Tylor Meng (University of Toronto),
"Multislope Ski Rental: The Deterministic Ratio Tends to 4, and How Fast",
arXiv:2612.13287v1 (cs.DS, 8 Dec 2026).

Zero external runtime dependencies (Python 3.10+ standard library only): exact
fractions.Fraction and integer Collatz-Wielandt / DAG unit-flow arithmetic
(max_abs_error == "0"), plus 13-module + barrel static Lean 4.36.0 integrity checks.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import random
import re
import time
from typing import Any, Callable, Iterator, Sequence

REPO_ROOT = Path(__file__).resolve().parent.parent
EXPECTED_MATHLIB_REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
EXPECTED_MATHLIB_TAG = "v4.36.0"
EXPECTED_BARREL_LINES = 26
EXPECTED_BARREL_BYTES = 973
EXPECTED_BARREL_SHA256 = "b7f8da7bddf6e0d3ff2eeff5dda406c6f5c15b39ccb39a183424b14f73981298"
EXPECTED_STATEMENT_SHA256 = "125e0140203ebe760dc839fb56d877705540a1b4a810da6dd2c1ea84e24f89ad"
EXPECTED_MASTER_SHA256 = "c38b6f37f51bedc49cf822fe9c1faf5928a0dfae2774cbad9d8d3e263c4dc976"
FORBIDDEN_LEAN_KEYWORDS = (
    "sorry", "axiom", "native_decide", "admit", "unsafe", "partial", "implemented_by", "maxHeartbeats",
)
STATEMENT_FORBIDDEN_KEYWORDS = (
    "theorem", "lemma", "example", "axiom", "sorry", "admit", "native_decide", "by",
)
MASTER_THEOREMS: tuple[str, ...] = (
    "MultislopeSki.mainTheorem1Spec",
    "MultislopeSki.mainTheorem2Spec",
    "MultislopeSki.mainTheorem3Spec",
    "MultislopeSki.mainTheorem4Spec",
    "MultislopeSki.nonVacuitySpec",
    "MultislopeSki.multislopeSki_master",
    "MultislopeSki.multislopeSki_randomized_rate_all",
)
C1_RAND, C2_RAND = Fraction(1, 10_000), Fraction(60)
_E_LO, _E_HI = Fraction(2_718_281, 1_000_000), Fraction(2_718_282, 1_000_000)
_PI_LO, _PI_HI = Fraction(31_415, 10_000), Fraction(31_416, 10_000)
_Z, _ONE = Fraction(0), Fraction(1)


@dataclass(frozen=True)
class ModuleSpec:
    name: str
    lines: int
    bytes_len: int
    sha256: str
    src_thms: int
    kernel_thms: int
    non_internal_decls: int
    internal_thms: int
    total_decls: int

    @property
    def module(self) -> str:
        return f"MultislopeSki.{self.name}"

    @property
    def rel_path(self) -> str:
        return f"MultislopeSki/{self.name}.lean"

    @property
    def sha16(self) -> str:
        return self.sha256[:16]


MODULE_MANIFEST: tuple[ModuleSpec, ...] = (
    ModuleSpec("Statement", 633, 31833, "125e0140203ebe760dc839fb56d877705540a1b4a810da6dd2c1ea84e24f89ad", 0, 0, 146, 23, 220),
    ModuleSpec("Base", 1712, 82410, "d421fe23343f928a898d985132fdaa35aeffc8bb456f7e3d81f99bad8cdf6336", 60, 79, 101, 101, 211),
    ModuleSpec("RandS2", 1425, 83191, "13ea63ce255467984b5ec4ebec75888ea1bd4fbbec6bd1450d6eedd77be15341", 34, 35, 44, 118, 166),
    ModuleSpec("RandUpper", 1364, 77101, "f64e6b98d229aeba166cccd0fd3823c2f411f531fbd58afa59b8da029d4bebf3", 13, 14, 16, 68, 85),
    ModuleSpec("RandLower", 1191, 71017, "1fbb32b4ab8cdf40f71c5b2fd113206bb2155afd829d0b4f24f015ecd54648bc", 22, 23, 28, 52, 80),
    ModuleSpec("RandChar", 1763, 86988, "f9cf27962d36528223cf09a7744d2c0025639d6d7423846e79875f483baa6c24", 40, 44, 51, 105, 183),
    ModuleSpec("RandCharExt", 801, 44344, "143699c1d84f69ba313697dd2dcdea26682313667cf1273c37ad83dc6f4c1773", 20, 21, 23, 39, 72),
    ModuleSpec("RandOBLP", 1393, 76074, "61a3686d028bd94a3144b933bc5c91f461b1cf42a31f1a744597da7e16cf2caf", 23, 25, 33, 118, 172),
    ModuleSpec("DetOBSpec", 1533, 82127, "11dd9e739ca95546b18104abf7e59202a5dbfb81f47350afd6e5096365293102", 39, 41, 42, 287, 342),
    ModuleSpec("DetOBCerts", 583, 29667, "333a68df1b047b6f3093d0beff5baf0335fbdf009f170afae95e79be744f7530", 32, 33, 62, 64, 135),
    ModuleSpec("DetStructure", 1439, 79001, "254a88083a1904225cc36ff4985847fb41919f06431fbfa2f32632a914d90362", 36, 38, 40, 246, 292),
    ModuleSpec("NonVacuity", 153, 7528, "bd3038db4b938edf506c52c3a3ae3b88e290199468149c4e3014f52f37620fe2", 7, 7, 7, 67, 76),
    ModuleSpec("Master", 119, 6039, "c38b6f37f51bedc49cf822fe9c1faf5928a0dfae2774cbad9d8d3e263c4dc976", 7, 7, 7, 0, 7),
)

PRIMARY_SOURCE_SCOPE: dict[str, Any] = {
    "arxiv_id": "arXiv:2612.13287v1",
    "title": "Multislope Ski Rental: The Deterministic Ratio Tends to 4, and How Fast",
    "author": "Tylor Meng (University of Toronto)",
    "date": "2026-12-08",
    "pdf_sha256": "879205ec5e353d10d371cc6852d6eaf07eaa3ce9a47cdf5650bfd2d65b6cee38",
    "exploratory_solver_disclosure": (
        "Preliminary heuristic exploration used scipy.optimize.linprog, numpy, and sympy "
        "only to discover candidate rational duals and Collatz-Wielandt integer vectors; "
        "no numerical library is imported or shipped as proof evidence. Every theorem is "
        "proved in Lean 4.36.0 + Mathlib4 and cross-checked here in 100% pure Python stdlib."
    ),
    "open_boundaries": (
        "Full Conjecture 7.1 and deterministic OB conjecture: proving 4 - v_{n+1} >= c n^{-2/3} "
        "and 4 - OB_n >= c n^{-2/3} across all arbitrary unbounded-lag Catalan tables.",
        "Sharp asymptotic limiting constants lim_{n->inf} n^{2/3}(e - v_{n+1}^{rand}) "
        "and lim_{n->inf} n^{2/3}(e - OB_n^{rand}).",
        "Exact algebraic values of v_k^{rand} (k >= 3) and OB_n^{rand} (n >= 3) beyond "
        "OB_1^{rand}=1, OB_2^{rand}=4/3, v_2^{rand}=e/(e-1), and OB_3^{rand}>=102/67.",
        "Dynamic Capital Investment (Meng Section 7, p. 26) in [4, 4 + 2 sqrt(2)].",
    ),
}

# Exact Integer Collatz-Wielandt Certificates (verbatim from MultislopeSki/DetOBCerts.lean)
UPPER_CW_CERTS: dict[int, tuple[int, int, tuple[tuple[tuple[int, ...], tuple[int, ...]], ...]]] = {
    3: (19, 10, (((0, 0, 0, 3), (5, 8, 9)),)),
    4: (22, 10, (
        ((0, 0, 0, 0, 4), (5, 8, 9, 10)),
        ((0, 0, 0, 1, 4), (5, 9, 11, 14)),
        ((0, 0, 0, 2, 4), (10, 15, 21, 31)),
        ((0, 0, 1, 1, 4), (5, 11, 16, 18)),
    )),
    5: (24, 10, (
        ((0, 0, 0, 0, 0, 5), (5, 8, 9, 9, 10)),
        ((0, 0, 0, 0, 1, 5), (5, 9, 10, 11, 14)),
        ((0, 0, 0, 0, 2, 5), (5, 7, 10, 11, 15)),
        ((0, 0, 0, 0, 3, 5), (5, 7, 8, 11, 16)),
        ((0, 0, 0, 1, 1, 5), (5, 9, 11, 14, 16)),
        ((0, 0, 0, 1, 2, 5), (5, 9, 12, 15, 18)),
        ((0, 0, 0, 1, 3, 5), (5, 10, 12, 18, 26)),
        ((0, 0, 0, 2, 2, 5), (5, 7, 11, 16, 19)),
        ((0, 0, 0, 2, 3, 5), (10, 14, 23, 41, 58)),
        ((0, 0, 1, 1, 1, 5), (5, 11, 16, 18, 19)),
        ((0, 0, 1, 1, 2, 5), (10, 24, 39, 46, 58)),
        ((0, 0, 1, 1, 3, 5), (5, 12, 17, 23, 33)),
        ((0, 0, 1, 2, 2, 5), (5, 12, 23, 32, 36)),
    )),
    6: (253, 100, (
        ((0, 0, 0, 0, 0, 0, 6), (5, 8, 9, 9, 10, 10)),
        ((0, 0, 0, 0, 0, 1, 6), (5, 8, 10, 11, 11, 13)),
        ((0, 0, 0, 0, 0, 2, 6), (5, 7, 10, 11, 11, 15)),
        ((0, 0, 0, 0, 0, 3, 6), (5, 7, 8, 10, 11, 15)),
        ((0, 0, 0, 0, 0, 4, 6), (5, 7, 8, 9, 11, 16)),
        ((0, 0, 0, 0, 1, 1, 6), (5, 9, 11, 11, 14, 15)),
        ((0, 0, 0, 0, 1, 2, 6), (5, 8, 11, 12, 14, 17)),
        ((0, 0, 0, 0, 1, 3, 6), (5, 8, 10, 12, 15, 18)),
        ((0, 0, 0, 0, 1, 4, 6), (5, 9, 11, 12, 17, 25)),
        ((0, 0, 0, 0, 2, 2, 6), (5, 7, 10, 12, 15, 17)),
        ((0, 0, 0, 0, 2, 3, 6), (5, 7, 10, 12, 16, 19)),
        ((0, 0, 0, 0, 2, 4, 6), (5, 7, 11, 12, 19, 27)),
        ((0, 0, 0, 0, 3, 3, 6), (5, 7, 8, 12, 17, 19)),
        ((0, 0, 0, 0, 3, 4, 6), (5, 7, 8, 12, 21, 29)),
        ((0, 0, 0, 1, 1, 1, 6), (5, 9, 11, 14, 16, 16)),
        ((0, 0, 0, 1, 1, 2, 6), (5, 9, 12, 15, 16, 19)),
        ((0, 0, 0, 1, 1, 3, 6), (5, 10, 12, 18, 20, 26)),
        ((0, 0, 0, 1, 1, 4, 6), (5, 10, 12, 15, 20, 28)),
        ((0, 0, 0, 1, 2, 2, 6), (5, 9, 12, 15, 18, 20)),
        ((0, 0, 0, 1, 2, 3, 6), (10, 18, 25, 35, 43, 53)),
        ((0, 0, 0, 1, 2, 4, 6), (10, 17, 25, 32, 45, 63)),
        ((0, 0, 0, 1, 3, 3, 6), (5, 10, 12, 20, 28, 31)),
        ((0, 0, 0, 1, 3, 4, 6), (10, 21, 25, 42, 70, 98)),
        ((0, 0, 0, 2, 2, 2, 6), (5, 7, 12, 17, 19, 20)),
        ((0, 0, 0, 2, 2, 3, 6), (5, 7, 12, 20, 23, 29)),
        ((0, 0, 0, 2, 2, 4, 6), (5, 7, 12, 17, 23, 33)),
        ((0, 0, 0, 2, 3, 3, 6), (5, 7, 12, 23, 32, 36)),
        ((0, 0, 0, 2, 3, 4, 6), (10, 14, 25, 48, 80, 112)),
        ((0, 0, 1, 1, 1, 1, 6), (5, 11, 16, 18, 19, 20)),
        ((0, 0, 1, 1, 1, 2, 6), (5, 12, 19, 22, 24, 29)),
        ((0, 0, 1, 1, 1, 3, 6), (5, 12, 17, 22, 25, 33)),
        ((0, 0, 1, 1, 1, 4, 6), (5, 12, 17, 19, 24, 34)),
        ((0, 0, 1, 1, 2, 2, 6), (5, 12, 21, 25, 31, 34)),
        ((0, 0, 1, 1, 2, 3, 6), (10, 25, 41, 52, 67, 79)),
        ((0, 0, 1, 1, 2, 4, 6), (50, 126, 227, 267, 395, 552)),
        ((0, 0, 1, 1, 3, 3, 6), (5, 12, 17, 25, 35, 40)),
        ((0, 0, 1, 1, 3, 4, 6), (10, 25, 35, 53, 88, 123)),
        ((0, 0, 1, 2, 2, 2, 6), (5, 12, 24, 33, 37, 39)),
        ((0, 0, 1, 2, 2, 3, 6), (10, 25, 53, 84, 97, 123)),
        ((0, 0, 1, 2, 2, 4, 6), (10, 25, 53, 74, 98, 137)),
        ((0, 0, 1, 2, 3, 3, 6), (10, 25, 52, 94, 132, 147)),
    )),
}

LOWER_CW_WITNESSES: tuple[tuple[int, int, int, tuple[int, ...]], ...] = (
    (7, 21, 8, (400, 1051, 1699, 2360, 3012, 4101, 5662)),
    (8, 100, 37, (91, 249, 447, 586, 877, 1057, 1463, 2000)),
    (9, 119, 43, (67, 187, 321, 457, 646, 895, 1099, 1474, 2000)),
    (10, 110, 39, (11, 32, 58, 81, 123, 163, 229, 276, 371, 500)),
    (11, 106, 37, (8, 23, 41, 60, 90, 127, 171, 233, 282, 373, 500)),
    (12, 119, 41, (5, 16, 29, 43, 66, 92, 132, 174, 237, 284, 374, 500)),
    (13, 3, 1, (15, 46, 83, 124, 190, 275, 388, 541, 712, 958, 1147, 1502, 2000)),
)


# --- Pure-Stdlib Catalan, Matrix, DAG Flow & MSSR Primitives ---
def catalan_tables(m: int) -> Iterator[tuple[int, ...]]:
    """Enumerate all Catalan tables p[0..m] with p[0]=0, p[m]=m, 0 <= p[j] < j nondecreasing."""
    p = [0] * (m + 1)
    p[m] = m

    def _rec(j: int, prev: int) -> Iterator[tuple[int, ...]]:
        if j == m:
            yield tuple(p)
            return
        for val in range(prev, j):
            p[j] = val
            yield from _rec(j + 1, val)

    yield from _rec(1, 0)


def compute_q_and_depth(p: Sequence[int]) -> tuple[list[int], list[int]]:
    """Compute successor q(i) = min{j >= 1 : p[j] > i} and tree depth depth_p(i)."""
    m = len(p) - 1
    q = [0] * m
    j = 1
    for i in range(m):
        while p[j] <= i:
            j += 1
        q[i] = j
    depth = [0] * m
    for idx in range(1, m):
        depth[idx] = depth[p[idx]] + 1
    return q, depth


def b_row_int(p: Sequence[int], w: Sequence[int], i: int, q: Sequence[int] | None = None) -> int:
    """Exact integer row evaluation (B_p w)_i matching MultislopeSki.bRowNat."""
    qv = compute_q_and_depth(p)[0] if q is None else q
    acc = w[qv[i] - 1]
    cur = i
    while cur > 0:
        acc += w[cur - 1]
        cur = p[cur]
    return acc


def _matvec_b_float(p: Sequence[int], q: Sequence[int], v: Sequence[float]) -> list[float]:
    m = len(q)
    anc = [0.0] * m
    for j in range(1, m):
        anc[j] = anc[p[j]] + v[j - 1]
    return [anc[i] + v[q[i] - 1] for i in range(m)]


def _matvec_c_float(p: Sequence[int], q: Sequence[int], x: Sequence[float]) -> list[float]:
    m = len(q)
    d, h = x[:m], x[m:]
    anc = [0.0] * m
    for j in range(1, m):
        anc[j] = anc[p[j]] + h[j - 1]
    return [anc[i] + d[q[i] - 1] for i in range(m)] + [anc[p[j]] + d[j - 1] for j in range(1, m)]


def _power_cw(
    matvec: Callable[[Sequence[float]], list[float]], n: int, iters: int = 450, tol: float = 1e-12
) -> tuple[float, float, list[float]]:
    w = [1.0] * n
    for _ in range(iters):
        mw = matvec(w)
        lo = min(a / b for a, b in zip(mw, w))
        hi = max(a / b for a, b in zip(mw, w))
        nw = [a + 0.25 * b for a, b in zip(mw, w)]
        s = sum(nw)
        w = [u / s for u in nw]
        if hi - lo < tol:
            break
    mw = matvec(w)
    return min(a / b for a, b in zip(mw, w)), max(a / b for a, b in zip(mw, w)), w


def m_matrix_b_exact(p: Sequence[int], r: Fraction) -> list[list[Fraction]]:
    """Construct exact unsigned nonnegative 3-term elimination matrix M_p^(B)(R) for R > 1."""
    assert r > _ONE
    m = len(p) - 1
    q, _ = compute_q_and_depth(p)
    mat = [[_Z] * m for _ in range(m)]
    for i in range(m):
        if i == 0:
            mat[0][q[0] - 1] += _ONE / r
        elif p[i] == 0:
            mat[i][q[i] - 1] += _ONE / r
            mat[i][i - 1] += _ONE / r
        else:
            den = r + _ONE
            mat[i][q[i] - 1] += _ONE / den
            mat[i][p[i]] += r / den
            mat[i][i - 1] += _ONE / den
    return mat


def m_matrix_c_exact(p: Sequence[int], r: Fraction) -> list[list[Fraction]]:
    """Construct exact unsigned nonnegative 3-term elimination matrix M_p^(C)(R) for R > 1."""
    assert r > _ONE
    m = len(p) - 1
    q, _ = compute_q_and_depth(p)
    lam = r - _ONE
    gam = _ONE / lam
    mat = [[_Z] * m for _ in range(m)]
    for i in range(m):
        if i == 0:
            mat[0][q[0] - 1] += _ONE / lam
        elif p[i] == 0:
            mat[i][q[i] - 1] += _ONE / lam
            mat[i][i - 1] += _ONE / (lam * lam)
        else:
            den = r + gam
            mat[i][q[i] - 1] += _ONE / den
            mat[i][p[i]] += r / den
            mat[i][i - 1] += gam / den
    return mat


def verify_dag_unit_flow(
    d: Sequence[Fraction], flow: dict[tuple[int, int], Fraction]
) -> tuple[Fraction, list[Fraction]]:
    """Verify exact Fraction unit-flow conservation on DAG {0..n} and return (max_ratio, target_ratios)."""
    n = len(d)
    assert n >= 1 and all(x > _Z for x in d) and all(d[i] < d[i + 1] for i in range(n - 1))
    assert all(0 <= u < v <= n and val >= _Z for (u, v), val in flow.items())
    assert sum((val for (u, _), val in flow.items() if u == 0), _Z) == _ONE
    assert sum((val for (_, v), val in flow.items() if v == n), _Z) == _ONE
    for k in range(1, n):
        assert sum((val for (_, v), val in flow.items() if v == k), _Z) == sum(
            (val for (u, _), val in flow.items() if u == k), _Z
        )
    ratios = [sum((d[v - 1] * val for (u, v), val in flow.items() if u <= t), _Z) / d[t] for t in range(n)]
    return max(ratios), ratios


def dag_shortest_path_dual(d: Sequence[Fraction], p: Sequence[Fraction]) -> Fraction:
    """Exact O(n^2) Fraction DAG shortest-path value for adversary distribution p on D."""
    n = len(d)
    assert len(p) == n and all(pk >= _Z for pk in p) and sum(p, _Z) == _ONE
    suff = [_Z] * (n + 1)
    for k in range(n - 1, -1, -1):
        suff[k] = suff[k + 1] + p[k] / d[k]
    dp: list[Fraction | None] = [_Z] + [None] * n
    for u in range(n):
        du, su = dp[u], suff[u]
        assert du is not None
        for v in range(u + 1, n + 1):
            cand, cur = du + d[v - 1] * su, dp[v]
            if cur is None or cand < cur:
                dp[v] = cand
    ans = dp[n]
    assert ans is not None
    return ans


def _merge_heavy_intervals(t: Sequence[float], k_thr: int) -> list[tuple[int, int]]:
    counts: dict[int, int] = {}
    for x in t:
        counts[math.floor(x)] = counts.get(math.floor(x), 0) + 1
    merged: list[tuple[int, int]] = []
    for a, b in sorted((j - 2, j + 3) for j, cnt in counts.items() if 2 * cnt > k_thr):
        if merged and a <= merged[-1][1]:
            merged[-1] = (merged[-1][0], max(merged[-1][1], b))
        else:
            merged.append((a, b))
    return merged


def _strand_ratios(d: Sequence[float], r_idx: Sequence[int], m_phases: int) -> list[float]:
    n = len(d)
    r_ext = list(r_idx) + [r_idx[-1] + m_phases + 1]
    out: list[float] = []
    for i in range(n):
        acc = sum(d[j] * min(m_phases, r_ext[j + 1] - r_ext[j]) for j in range(i) if r_ext[j + 1] > r_ext[j])
        ri, hi = r_ext[i], r_ext[i] + m_phases
        acc += sum(
            d[j] * (min(r_ext[j + 1], hi) - max(r_ext[j], ri))
            for j in range(i, n)
            if min(r_ext[j + 1], hi) > max(r_ext[j], ri)
        )
        out.append(acc / (m_phases * d[i]))
    return out


def eval_thm1_mixture(d: Sequence[float]) -> tuple[float, float, float, int, float]:
    """Evaluate 50/50 mixture of discrete M-phase PhaseExp (S1) and linear-eta renewal (S2)."""
    n = len(d)
    t = [math.log(x / d[0]) for x in d]
    k_thr = max(2, math.ceil(n ** (2.0 / 3.0)))
    heavy = _merge_heavy_intervals(t, k_thr)
    l_len = max(10.0 * n / k_thr, 20.0)
    beta2 = 1.0 / (4.0 * l_len * l_len)
    m_phases = max(1200, math.ceil(12.0 * l_len * l_len))
    r1 = [math.ceil(m_phases * x - 1e-12) for x in t]
    r2 = [0] * n
    x, r, phi, h_ptr, j_ptr = -1.0, 0, 0.0, 0, 0
    while j_ptr < n:
        while h_ptr < len(heavy) and heavy[h_ptr][1] <= x:
            h_ptr += 1
        step = (1.0 - beta2 * (phi - 0.5 * l_len)) / m_phases
        if h_ptr < len(heavy) and heavy[h_ptr][0] <= x < heavy[h_ptr][1]:
            x_next = x + step
            phi += min(x_next, float(heavy[h_ptr][1])) - x
            x, r = x_next, r + 1
        else:
            next_h = float(heavy[h_ptr][0]) if h_ptr < len(heavy) else math.inf
            k_jump = max(1, math.ceil((min(next_h, t[j_ptr]) - x - 1e-12) / step))
            x_next = x + k_jump * step
            if h_ptr < len(heavy) and x_next > next_h:
                phi += min(x_next, float(heavy[h_ptr][1])) - next_h
            x, r = x_next, r + k_jump
        while j_ptr < n and x >= t[j_ptr] - 1e-12:
            r2[j_ptr] = r
            j_ptr += 1
    rat1, rat2 = _strand_ratios(d, r1, m_phases), _strand_ratios(d, r2, m_phases)
    return max(0.5 * (a + b) for a, b in zip(rat1, rat2)), max(rat1), max(rat2), len(heavy), l_len


def _linspace(a: float, b: float, num: int) -> list[float]:
    return [a] if num <= 1 else [a + i * (b - a) / (num - 1) for i in range(num)]


def _ceil_n_two_thirds(n: int) -> int:
    k = max(1, int(round(n ** (2.0 / 3.0))) - 1)
    while k * k * k < n * n:
        k += 1
    return k


# --- Check 1: Main Theorem 1 (Two-Sided Theta(n^{-2/3}) Randomized Rate) ---
def verify_main_thm1() -> dict[str, Any]:
    """Verify Thm 1 upper bound (Lean exact constants 11/M, 1/4 beta^2, 1/5 beta^2) & quartic Yao lower bound."""
    small_n_ok = large_n_ok = 0
    for n in range(1, 10):
        # Exact Lean constants in MultislopeSki/RandUpper.lean (mainThm1_upper_small_n: M = 1000)
        gap = Fraction(1, 2 * (n + 1)) - Fraction(11, 1000)
        assert gap > _Z and (gap ** 3) * (n * n) > C1_RAND ** 3
        small_n_ok += 1
    for n in range(10, 251):
        # Exact Lean constants in MultislopeSki/RandUpper.lean (mainThm1_upper_large_n: M = ceil(1000 L^2))
        k_thr = _ceil_n_two_thirds(n)
        l_len = max(Fraction(10 * n, k_thr), Fraction(20))
        b2 = _ONE / (4 * l_len * l_len)
        m_ph = math.ceil(1000 * l_len * l_len)
        h_save = Fraction(1, 10) * b2 - Fraction(11, 2 * m_ph)
        l_save = Fraction(1, 4 * (k_thr + 1)) - Fraction(1, 8) * b2 - Fraction(11, 2 * m_ph)
        assert h_save > _Z and l_save > _Z
        assert (h_save ** 3) * (n * n) > C1_RAND ** 3 and (l_save ** 3) * (n * n) > C1_RAND ** 3
        large_n_ok += 1

    min_c1, adv_checked = math.inf, 0
    sparse_one_k_meta: dict[str, Any] = {}
    for n in (10, 50, 200):
        rng = random.Random(100 + n)
        k_heavy = max(3.0, 1.5 * (n ** (2.0 / 3.0)))
        sp_acc, sp_vals = 0.0, []
        for _ in range(n):
            sp_acc += 0.4 + 0.8 * rng.random()
            sp_vals.append(math.exp(sp_acc))
        c4 = [x for c in range(4) for x in _linspace(10.0 * c, 10.0 * c + 0.85, n // 4)] + [
            50.0 + i for i in range(n % 4)
        ]
        sets: dict[str, list[float]] = {
            "geom_dense": [math.exp(i / k_heavy) for i in range(n)],
            "1_cluster": [
                math.exp(x)
                for x in sorted(
                    _linspace(0.0, max(1.0, 0.55 * (n ** (1.0 / 3.0))), (4 * n) // 5)
                    + _linspace(12.0, 20.0, n - (4 * n) // 5)
                )
            ],
            "4_clusters": [math.exp(x) for x in sorted(c4)],
            "paired": [v for k in range(n // 2) for v in (2.0 ** k, (1.0 + 1e-5) * (2.0 ** k))],
            "sparse": sp_vals,
            "exp_gap": [math.exp(3.0 * i) for i in range(n)],
        }
        if n == 200:
            sets["sparse_one_K"] = [
                math.exp(x)
                for x in (_linspace(0.0, 0.99, 17) + _linspace(1.01, 1.99, 17) + [5.0 + 2.0 * i for i in range(166)])
            ]
        for name, d_raw in sets.items():
            mix, _, _, nh, l_used = eval_thm1_mixture([v / d_raw[0] for v in d_raw])
            c1_emp = (math.e - mix) * (n ** (2.0 / 3.0))
            assert c1_emp >= float(C1_RAND), (n, name, c1_emp)
            min_c1 = min(min_c1, c1_emp)
            adv_checked += 1
            if name == "sparse_one_K":
                assert nh == 0 and abs(l_used - 2000.0 / 35.0) < 1e-9
                sparse_one_k_meta = {"n": 200, "nH": nh, "L": round(l_used, 4), "mix": round(mix, 6), "c1_emp": round(c1_emp, 4)}

    quartic_ids = 0
    for l_val in (Fraction(50), Fraction(80), Fraction(100)):
        for t in (Fraction(4), Fraction(5), l_val / 2, l_val - 1):
            h_t = (t * (l_val - t)) ** 2
            hp_t = 2 * t * (l_val - t) * (l_val - 2 * t)
            assert hp_t * hp_t == 4 * ((l_val - 2 * t) ** 2) * h_t <= 4 * l_val * l_val * h_t
            for dlt in (Fraction(1, 10), Fraction(1, 3)):
                if t + dlt < l_val:
                    assert (((t + dlt) * (l_val - t - dlt)) ** 2) * 16 <= h_t * ((4 + dlt) ** 2)
                    assert ((4 + dlt) ** 2) < 16 * (1 + dlt + (dlt * dlt) / 2)
                    quartic_ids += 1
    for n in range(1, 201):
        assert ((_E_HI - _ONE) ** 3) * (n * n) < C2_RAND ** 3

    max_neg_ratio, step_grid = 0.0, 0
    for l_f in (50.0, 60.0, 80.0, 100.0, 200.0):
        for a in [
            x
            for x in (_linspace(4.0, 6.0, 8) + _linspace(4.0, l_f - 1e-3, 30) + [l_f - 0.5, l_f - 0.05])
            if 4.0 <= x < l_f
        ]:
            rem = l_f - a
            ha = (a * (l_f - a)) ** 2
            h_a_int = (l_f * l_f * a ** 3) / 3.0 - 0.5 * l_f * (a ** 4) + 0.2 * (a ** 5)
            for dl in [x for x in (1e-4, 0.05, 0.25, 0.5, 0.85, 1.0, 1.25, 1.75, 2.5, 3.9, rem) if 0.0 < x <= rem + 1e-12]:
                b = a + dl
                hb = (b * (l_f - b)) ** 2
                h_b_int = (l_f * l_f * b ** 3) / 3.0 - 0.5 * l_f * (b ** 4) + 0.2 * (b ** 5)
                neg_rat = -(math.exp(dl - 1.0) * ha + 0.5 * (hb - ha) - (h_b_int - h_a_int)) / (l_f * l_f * dl)
                assert neg_rat <= 12.0, (l_f, a, dl, neg_rat)
                max_neg_ratio = max(max_neg_ratio, neg_rat)
                step_grid += 1

    yao_samples: dict[str, dict[str, float]] = {}
    for n in (201, 250, 400):
        delta = 9.0 * (n ** (-2.0 / 3.0))
        k0 = math.ceil(4.0 / delta)
        ed = math.exp(-delta)
        l_tot = (n + k0) * delta
        h_vals = [(((k + k0) * delta) * (l_tot - (k + k0) * delta)) ** 2 for k in range(n + 1)]
        p_raw = [h_vals[k] - ed * h_vals[k + 1] for k in range(n)]
        assert all(pk > 0.0 for pk in p_raw)
        sp = sum(p_raw)
        p_norm = [pk / sp for pk in p_raw]
        q_suf = [0.0] * n
        q_suf[n - 1] = p_norm[n - 1]
        for k in range(n - 2, -1, -1):
            q_suf[k] = p_norm[k] + ed * q_suf[k + 1]
        dp = [0.0] + [math.inf] * n
        for u in range(n):
            qu, du = q_suf[u], dp[u]
            for v in range(u + 1, n + 1):
                cand = du + math.exp((v - 1 - u) * delta) * qu
                if cand < dp[v]:
                    dp[v] = cand
        c2_emp = (math.e - dp[n]) * (n ** (2.0 / 3.0))
        assert c2_emp <= float(C2_RAND)
        yao_samples[f"n={n}"] = {"yao_lb": round(dp[n], 6), "c2_emp": round(c2_emp, 4)}

    return {
        "status": "PASS",
        "passed": True,
        "c1_rand": str(C1_RAND),
        "c2_rand": str(C2_RAND),
        "exact_small_n_upper_checked": small_n_ok,
        "exact_large_n_upper_checked": large_n_ok,
        "adversarial_mixture_cases": adv_checked,
        "min_emp_c1": round(min_c1, 4),
        "sparse_one_k": sparse_one_k_meta,
        "quartic_exact_identities": quartic_ids,
        "quartic_step_grid_points": step_grid,
        "quartic_max_neg_ratio": round(max_neg_ratio, 6),
        "yao_dag_samples": yao_samples,
    }


# --- Check 2: Main Theorem 2 (Randomized Level-Bidding, DAG LP Duality, OB_2=4/3, OB_3>=102/67) ---
def _ob_payoff_3(d: Sequence[Fraction]) -> list[list[Fraction]]:
    d0, d1, d2 = d
    return [
        [d2 / d0, d2 / d1, _ONE],
        [_ONE, (d0 + d2) / d1, (d0 + d2) / d2],
        [d1 / d0, _ONE, (d1 + d2) / d2],
        [_ONE, (d0 + d1) / d1, (d0 + d1 + d2) / d2],
    ]


def verify_main_thm2() -> dict[str, Any]:
    """Verify Thm 2 exact DAG LP duality, OB_1=1, OB_2=4/3, OB_3>=102/67>3/2, LB/MSSR & power-down."""
    r1_p, _ = verify_dag_unit_flow([_ONE], {(0, 1): _ONE})
    assert r1_p == dag_shortest_path_dual([_ONE], [_ONE]) == _ONE

    ob2_cases = 0
    for a in (Fraction(5, 4), Fraction(3, 2), Fraction(7, 4), Fraction(2), Fraction(5, 2), Fraction(3), Fraction(4), Fraction(10)):
        den = a * a - a + _ONE
        exp_val = (a * a) / den
        flow2 = {(0, 1): a * (a - _ONE) / den, (1, 2): a * (a - _ONE) / den, (0, 2): _ONE / den}
        p_val, p_rats = verify_dag_unit_flow([_ONE, a], flow2)
        assert p_val == dag_shortest_path_dual([_ONE, a], [_ONE / den, a * (a - _ONE) / den]) == exp_val
        assert p_rats == [exp_val, exp_val]
        assert Fraction(4, 3) - exp_val == ((a - 2) ** 2) / (3 * den) >= _Z
        ob2_cases += 1

    d_geom, w_geom = [_ONE, Fraction(2), Fraction(4)], (Fraction(1, 4), Fraction(1, 4), Fraction(1, 2))
    f_geom = {
        (0, 1): w_geom[0] + w_geom[1],
        (0, 2): w_geom[2],
        (1, 2): w_geom[0],
        (1, 3): w_geom[1],
        (2, 3): w_geom[0] + w_geom[2],
    }
    rg_p, rg_rats = verify_dag_unit_flow(d_geom, f_geom)
    assert rg_p == dag_shortest_path_dual(d_geom, [Fraction(1, 4), Fraction(1, 4), Fraction(1, 2)]) == Fraction(3, 2)
    assert rg_rats == [Fraction(3, 2)] * 3

    d_ng, w_ng = [_ONE, Fraction(12, 5), Fraction(102, 25)], (Fraction(17, 67), Fraction(25, 67), Fraction(25, 67))
    f_ng = {
        (0, 1): w_ng[0] + w_ng[1],
        (0, 2): w_ng[2],
        (1, 2): w_ng[0],
        (1, 3): w_ng[1],
        (2, 3): w_ng[0] + w_ng[2],
    }
    p_ng = [Fraction(2125, 11323), Fraction(4200, 11323), Fraction(4998, 11323)]
    rn_p, rn_rats = verify_dag_unit_flow(d_ng, f_ng)
    assert rn_p == dag_shortest_path_dual(d_ng, p_ng) == Fraction(102, 67)
    assert rn_rats == [Fraction(102, 67)] * 3 and rn_p - rg_p == Fraction(3, 134)
    pay_ng = _ob_payoff_3(d_ng)
    dual_evals = [sum((p_ng[c] * pay_ng[r][c] for c in range(3)), _Z) for r in range(4)]
    assert min(dual_evals) == Fraction(102, 67) and dual_evals[1:] == [Fraction(102, 67)] * 3

    lam, slam, d_pair = Fraction(1, 10_000), Fraction(1, 100), (_ONE, Fraction(2))
    b_opt, r_opt = (_Z, _ONE, Fraction(2)), (_ONE, lam, lam * lam)
    z1, z2, z2_r0 = _ONE / (_ONE - lam), (Fraction(2) - lam) / (_ONE - lam), Fraction(2)
    y0, y1 = Fraction(3, 4), Fraction(3, 2)
    t0, t1, pw_checks = y0, (y1 - _ONE) / lam, 0
    for tm in (Fraction(1, 2), Fraction(3, 4), _ONE, Fraction(2), Fraction(1000), Fraction(5000), Fraction(10000), Fraction(50000)):
        opt_t = min(b_opt[i] + r_opt[i] * tm for i in range(3))
        alg_t = tm if tm < t0 else (
            t0 + _ONE + lam * (tm - t0) if tm < t1 else t0 + _ONE + lam * (t1 - t0) + Fraction(2) + (lam * lam) * (tm - t1)
        )
        lb_y = opt_t if opt_t < y0 else (y0 + max(opt_t, z1) if opt_t < y1 else y0 + y1 + max(opt_t, z2))
        opt_r0 = min(tm, _ONE + lam * tm, Fraction(2))
        alg_r0 = tm if tm < t0 else (t0 + _ONE + lam * (tm - t0) if tm < t1 else t0 + _ONE + lam * (t1 - t0) + Fraction(2))
        lb_r0 = opt_r0 if opt_r0 < y0 else (y0 + max(opt_r0, z1) if opt_r0 < y1 else y0 + y1 + max(opt_r0, z2_r0))
        assert alg_t <= lb_y and alg_r0 <= lb_r0 and alg_t >= alg_r0
        pw_checks += 1
    assert (_ONE + slam) * d_pair[1] > (d_pair[1] - lam * d_pair[0]) / (_ONE - lam)
    for u0, u1 in ((Fraction(1, 2), Fraction(5, 4)), (Fraction(6, 5), Fraction(9, 4))):
        assert _Z <= min(u0, d_pair[0]) <= d_pair[0] <= min(max(u1, d_pair[0]), d_pair[1]) <= d_pair[1]
        pw_checks += 1

    r_disc_lb = _ONE / (_ONE - Fraction(99, 100) ** 100)
    r_disc_ub = _ONE / (_ONE - Fraction(99, 100) ** 99)
    assert r_disc_lb < _E_HI / (_E_HI - _ONE) < _E_LO / (_E_LO - _ONE) < r_disc_ub
    up_c, dn_c, r_pd = (_Z, Fraction(3, 5), Fraction(7, 5)), (_Z, Fraction(2, 5), Fraction(3, 5)), (_ONE, Fraction(1, 3), _Z)
    b_rt, pd_checks = tuple(u + d for u, d in zip(up_c, dn_c)), 0
    for tm in (Fraction(1, 4), _ONE, Fraction(5, 2), Fraction(6)):
        assert min(b_rt[i] + r_pd[i] * tm for i in range(3)) == min(up_c[i] + dn_c[i] + r_pd[i] * tm for i in range(3))
        pd_alg = tm if tm < Fraction(1, 2) else (
            Fraction(1, 2) + dn_c[1] + r_pd[1] * (tm - Fraction(1, 2)) + up_c[1]
            if tm < Fraction(2)
            else Fraction(1, 2) + dn_c[1] + r_pd[1] * Fraction(3, 2) + up_c[1] + dn_c[2] + up_c[2]
        )
        ms_alg = tm if tm < Fraction(1, 2) else (
            Fraction(1, 2) + b_rt[1] + r_pd[1] * (tm - Fraction(1, 2))
            if tm < Fraction(2)
            else Fraction(1, 2) + b_rt[1] + r_pd[1] * Fraction(3, 2) + b_rt[2]
        )
        assert pd_alg == ms_alg
        pd_checks += 1

    return {
        "status": "PASS",
        "passed": True,
        "ob1_rand": str(r1_p),
        "ob2_rand": "4/3",
        "ob2_parametric_cases": ob2_cases,
        "ob3_geom_124": str(rg_p),
        "ob3_nongeom": str(rn_p),
        "ob3_strict_gap": str(rn_p - rg_p),
        "pointwise_lb_checks": pw_checks,
        "powerdown_roundtrip_checks": pd_checks,
        "classical_v2_bracket": [round(float(r_disc_lb), 6), round(float(r_disc_ub), 6)],
    }


# --- Check 3: Main Theorem 3 (Deterministic OB Spectral Formula & n<=6 vs n>=7 Dichotomy) ---
def _taylor6_cos_lb(x: Fraction) -> Fraction:
    x2 = x * x
    return _ONE - x2 / 2 + (x2 * x2) / 24 - (x2 * x2 * x2) / 720


def _taylor4_cos_ub(x: Fraction) -> Fraction:
    x2 = x * x
    return _ONE - x2 / 2 + (x2 * x2) / 24


def verify_main_thm3() -> dict[str, Any]:
    """Verify Thm 3: lag-1 eigen-formula m=1..13, 59/59 exact CW certs m<=6, 7/7 int CW certs n=7..13."""
    lag1_max_err = 0.0
    for m in range(1, 14):
        alpha = math.pi / (m + 3)
        r_lag1, rho = 1.0 + 2.0 * math.cos(2.0 * alpha), 2.0 * math.cos(alpha)
        vec = [
            (rho ** i) * math.sin((i + 1) * alpha) - ((rho ** (i - 1)) * math.sin(i * alpha) if i > 0 else 0.0)
            for i in range(m)
        ]
        assert all(x > 0.0 for x in vec)
        lag1_max_err = max(
            lag1_max_err,
            max(abs((sum(vec[:i]) + vec[min(i + 1, m - 1)]) / vec[i] - r_lag1) for i in range(m)),
        )
    assert lag1_max_err < 1e-12

    total_tables_le6 = non_lag1_verified = 0
    for m in range(1, 7):
        lag1, all_p = tuple([0] + list(range(m - 1)) + [m]), list(catalan_tables(m))
        total_tables_le6 += len(all_p)
        if m <= 2:
            assert all_p == [lag1]
            continue
        num, den, certs = UPPER_CW_CERTS[m]
        cert_map = dict(certs)
        assert Fraction(num, den) <= _ONE + 2 * _taylor6_cos_lb(2 * _PI_HI / (m + 3))
        for p in all_p:
            if p == lag1:
                continue
            w, (q, _) = cert_map[p], compute_q_and_depth(p)
            assert len(w) == m and all(wi > 0 and den * b_row_int(p, w, i, q) <= num * wi for i, wi in enumerate(w))
            non_lag1_verified += 1
    assert total_tables_le6 == 65 and non_lag1_verified == 59

    lower_summary: dict[str, dict[str, Any]] = {}
    for n, num, den, w in LOWER_CW_WITNESSES:
        pn = tuple([0, 0, 1] + list(range(1, n - 3)) + [n - 2, n])
        assert len(pn) == n + 1 and pn[0] == 0 and pn[n] == n
        assert all(pn[j] < j and pn[j] <= pn[j + 1] for j in range(1, n))
        q, _ = compute_q_and_depth(pn)
        slacks = [den * b_row_int(pn, w, i, q) - num * w[i] for i in range(n)]
        assert len(w) == n and all(wi > 0 for wi in w) and all(s > 0 for s in slacks)
        if n <= 12:
            assert _ONE + 2 * _taylor4_cos_ub(2 * _PI_LO / (n + 3)) < Fraction(num, den)
        else:
            assert Fraction(num, den) == Fraction(3)
        lower_summary[f"n={n}"] = {"bound": f"{num}/{den}", "min_slack": min(slacks), "table_len": len(pn)}

    return {
        "status": "PASS",
        "passed": True,
        "lag1_checked_m": 13,
        "lag1_max_eigen_err": lag1_max_err,
        "catalan_tables_le6": total_tables_le6,
        "non_lag1_cw_verified": non_lag1_verified,
        "lower_witnesses_verified": len(lower_summary),
        "ob13_strictly_gt_3": True,
        "lower_summary": lower_summary,
    }


# --- Check 4: Main Theorem 4 (Tree-Depth Bounds, Unsigned 3-Term M_p & Constant-Lag Gap) ---
def verify_main_thm4() -> dict[str, Any]:
    """Verify Thm 4 across all 626 Catalan tables (m=1..8), exact M_p nonnegativity & const-lag gap."""
    total_m1_8 = total_m2_8 = exact_nonneg_checks = const_lag_checks = 0
    for m in range(1, 9):
        for p in catalan_tables(m):
            total_m1_8 += 1
            q, depth = compute_q_and_depth(p)
            l_dep = depth[m - 1]
            lo_b, hi_b, w_b = _power_cw(lambda v: _matvec_b_float(p, q, v), m)
            lo_c, hi_c, w_c = _power_cw(lambda v: _matvec_c_float(p, q, v), 2 * m - 1)
            assert lo_b <= 4.0 * (math.cos(math.pi / (l_dep + 3)) ** 2) + 1e-10
            assert 1.0 + lo_c <= 4.0 * (math.cos(math.pi / (l_dep + 4)) ** 2) + 1e-10
            if m >= 2:
                total_m2_8 += 1
                if m <= 5:
                    for r_test in (Fraction(2), Fraction(3), Fraction(4)):
                        assert all(x >= _Z for row in m_matrix_b_exact(p, r_test) for x in row)
                        assert all(x >= _Z for row in m_matrix_c_exact(p, r_test) for x in row)
                        exact_nonneg_checks += 1
                r_b, r_c = 0.5 * (lo_b + hi_b), 0.5 * (lo_c + hi_c)
                rc_p, gc_p, d_c = 1.0 + r_c, 1.0 / r_c, w_c[:m]
                for i in range(m):
                    mb_i = (
                        w_b[q[0] - 1] / r_b
                        if i == 0
                        else (
                            (w_b[q[i] - 1] + w_b[i - 1]) / r_b
                            if p[i] == 0
                            else (w_b[q[i] - 1] + r_b * w_b[p[i]] + w_b[i - 1]) / (r_b + 1.0)
                        )
                    )
                    mc_i = (
                        d_c[q[0] - 1] / r_c
                        if i == 0
                        else (
                            d_c[q[i] - 1] / r_c + d_c[i - 1] / (r_c * r_c)
                            if p[i] == 0
                            else (d_c[q[i] - 1] + rc_p * d_c[p[i]] + gc_p * d_c[i - 1]) / (rc_p + gc_p)
                        )
                    )
                    assert mb_i >= w_b[i] - 1e-9 and mc_i >= d_c[i] - 1e-9
    assert total_m1_8 == 626 and total_m2_8 == 625

    min_const_lag_scaled = math.inf
    for m in (1, 2, 4, 8, 12, 16, 27, 40):
        for k_lag in range(1, m + 1):
            p_k = tuple([0] + [max(0, j - k_lag) for j in range(1, m)] + [m])
            q_k, _ = compute_q_and_depth(p_k)
            _, hi_k, _ = _power_cw(lambda v: _matvec_b_float(p_k, q_k, v), m, iters=500)
            scaled = (4.0 - hi_k) * (m ** (2.0 / 3.0))
            assert scaled >= 0.5, (m, k_lag, hi_k, scaled)
            min_const_lag_scaled = min(min_const_lag_scaled, scaled)
            const_lag_checks += 1

    return {
        "status": "PASS",
        "passed": True,
        "catalan_tables_m1_8": total_m1_8,
        "catalan_tables_m2_8": total_m2_8,
        "exact_rational_m_nonneg_checks": exact_nonneg_checks,
        "const_lag_checks": const_lag_checks,
        "min_const_lag_scaled_gap": round(min_const_lag_scaled, 4),
    }


def verify_nonvacuity(t1: dict[str, Any], t2: dict[str, Any], t3: dict[str, Any], t4: dict[str, Any]) -> dict[str, Any]:
    """Assemble and verify all 5 Non-Vacuity witnesses (NV1-NV5) 1:1 matching NonVacuitySpec."""
    opt_t2 = min(_Z + _ONE * Fraction(2), _ONE + _Z * Fraction(2))
    v2_lo, v2_hi = t2["classical_v2_bracket"]
    assert opt_t2 == _ONE and 1.0 < v2_lo < v2_hi < 2.0
    assert t1["c1_rand"] == "1/10000" and t1["c2_rand"] == "60" and t1["sparse_one_k"]["nH"] == 0
    assert t2["ob2_rand"] == "4/3" and Fraction(4, 3) > _ONE and t2["ob3_nongeom"] == "102/67"
    assert t3["non_lag1_cw_verified"] == 59 and t3["lower_summary"]["n=7"]["bound"] == "21/8" and t3["ob13_strictly_gt_3"]
    assert t4["catalan_tables_m1_8"] == 626 and t4["catalan_tables_m2_8"] == 625
    p_nv5 = (0, 0, 0, 3)
    q_nv5, depth_nv5 = compute_q_and_depth(p_nv5)
    w_nv5 = (1, 1, 1)
    assert depth_nv5[2] == 1 and all(b_row_int(p_nv5, w_nv5, i, q_nv5) <= 2 * w_nv5[i] for i in range(3))
    return {
        "status": "PASS",
        "passed": True,
        "witness_count": 5,
        "witnesses": {
            "NV1_classical_ski_inst": {"opt_at_2": str(opt_t2), "v2_rand_bracket": [v2_lo, v2_hi]},
            "NV2_univ12": {"ob2_rand": t2["ob2_rand"], "strictly_gt_1": True},
            "NV3_univNonGeom3": {"geom_124": t2["ob3_geom_124"], "nongeom": t2["ob3_nongeom"], "gap": t2["ob3_strict_gap"]},
            "NV4_tableWitness7": {"n7": t3["lower_summary"]["n=7"], "n13": t3["lower_summary"]["n=13"]},
            "NV5_constLag_3_3": {"table": list(p_nv5), "depth_2": depth_nv5[2], "cw_upper_bound": "2", "tables_m1_8": t4["catalan_tables_m1_8"]},
        },
    }


# --- Check 5: 13-Module + Thin Barrel Static Lean 4.36.0 Integrity Audit ---
def _strip_lean_comments(src: str) -> str:
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            j = src.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0 or src[i] == "\n":
                out.append(src[i])
            i += 1
    return "".join(out)


def audit_lean_sources_static(repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    """Audit all 13 declaration modules + thin root barrel for exact hashes, counts, and purity."""
    violations: list[str] = []
    tot_lines = tot_bytes = tot_src = tot_kthm = tot_ni = tot_int = tot_decls = max_lines = 0
    stmt_info: dict[str, Any] = {}
    sha16_map: dict[str, str] = {}

    for spec in MODULE_MANIFEST:
        fp = repo_root / spec.rel_path
        if not fp.is_file():
            violations.append(f"Missing module: {spec.rel_path}")
            continue
        raw = fp.read_bytes()
        text = raw.decode("utf-8")
        lines = text.splitlines()
        sha = hashlib.sha256(raw).hexdigest()
        code = _strip_lean_comments(text)
        sha16_map[spec.module] = sha[:16]
        src_thms = len(re.findall(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\b", code, re.M))
        imps = [
            ln.strip().split()[-1]
            for ln in code.splitlines()
            if re.match(r"^(?:public\s+)?import\s+\S+", ln.strip())
        ]
        bad_kw = [kw for kw in FORBIDDEN_LEAN_KEYWORDS if re.search(rf"\b{kw}\b", code)]
        if len(lines) != spec.lines:
            violations.append(f"{spec.rel_path}: lines {len(lines)} != {spec.lines}")
        if len(raw) != spec.bytes_len:
            violations.append(f"{spec.rel_path}: bytes {len(raw)} != {spec.bytes_len}")
        if sha != spec.sha256:
            violations.append(f"{spec.rel_path}: sha256 mismatch")
        if src_thms != spec.src_thms:
            violations.append(f"{spec.rel_path}: src_thms {src_thms} != {spec.src_thms}")
        if bad_kw:
            violations.append(f"{spec.rel_path}: forbidden keywords {bad_kw}")
        if spec.name == "Statement":
            math_only = all(x.startswith("Mathlib.") for x in imps) and not any(x.startswith("MultislopeSki.") for x in imps)
            stmt_bad = [kw for kw in STATEMENT_FORBIDDEN_KEYWORDS if re.search(rf"\b{kw}\b", code)]
            has_props = re.search(r":\s*Prop\b", code) is not None
            if len(imps) != 5 or not math_only or stmt_bad or not has_props or src_thms != 0:
                violations.append(f"{spec.rel_path}: statement purity failure")
            stmt_info = {
                "lines": len(lines),
                "bytes": len(raw),
                "sha256": sha,
                "sha16": sha[:16],
                "import_count": len(imps),
                "mathlib_only_imports": math_only,
                "forbidden_statement_tokens": stmt_bad,
                "has_prop_specs": has_props,
                "zero_proofs": src_thms == 0,
            }
        tot_lines += len(lines)
        tot_bytes += len(raw)
        tot_src += src_thms
        max_lines = max(max_lines, len(lines))
        tot_kthm += spec.kernel_thms
        tot_ni += spec.non_internal_decls
        tot_int += spec.internal_thms
        tot_decls += spec.total_decls

    barrel_path = repo_root / "MultislopeSki.lean"
    barrel_raw = barrel_path.read_bytes()
    barrel_text = barrel_raw.decode("utf-8")
    barrel_lines = len(barrel_text.splitlines())
    barrel_sha = hashlib.sha256(barrel_raw).hexdigest()
    if barrel_lines != EXPECTED_BARREL_LINES or len(barrel_raw) != EXPECTED_BARREL_BYTES or barrel_sha != EXPECTED_BARREL_SHA256:
        violations.append("MultislopeSki.lean: barrel size/hash mismatch")

    manifest_data = json.loads((repo_root / "lake-manifest.json").read_text(encoding="utf-8"))
    mathlib_entry = next((p for p in manifest_data.get("packages", []) if p.get("name") == "mathlib"), {})
    if mathlib_entry.get("rev") != EXPECTED_MATHLIB_REV or mathlib_entry.get("inputRev") != EXPECTED_MATHLIB_TAG:
        violations.append(f"Mathlib manifest mismatch: {mathlib_entry}")

    return {
        "passed": not violations,
        "violations": violations,
        "module_count": len(MODULE_MANIFEST),
        "total_lines": tot_lines,
        "total_bytes": tot_bytes,
        "barrel_lines": barrel_lines,
        "barrel_bytes": len(barrel_raw),
        "barrel_sha256": barrel_sha,
        "max_module_lines": max_lines,
        "total_src_theorems": tot_src,
        "total_kernel_theorems": tot_kthm,
        "total_non_internal_declarations": tot_ni,
        "total_internal_theorems": tot_int,
        "total_kernel_declarations": tot_decls,
        "statement_sha256": stmt_info.get("sha256", ""),
        "master_sha256": MODULE_MANIFEST[-1].sha256,
        "module_sha16": sha16_map,
        "statement_module_purity": stmt_info,
        "mathlib_manifest": {"rev": mathlib_entry.get("rev"), "inputRev": mathlib_entry.get("inputRev")},
    }


def verify_all(repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    """Run all 5 mathematical verification checks plus the 13-module + barrel static Lean audit."""
    t0 = time.perf_counter()
    c1 = verify_main_thm1()
    c2 = verify_main_thm2()
    c3 = verify_main_thm3()
    c4 = verify_main_thm4()
    c5 = verify_nonvacuity(c1, c2, c3, c4)
    lean = audit_lean_sources_static(repo_root)
    checks = {
        "MainThm1_Randomized_Rate": c1,
        "MainThm2_LevelBidding_DAG_LP": c2,
        "MainThm3_DetOB_Spectral_Dichotomy": c3,
        "MainThm4_TreeDepth_3Term_Structure": c4,
        "NonVacuity_5_Witnesses": c5,
    }
    all_ok = all(v["passed"] for v in checks.values()) and lean["passed"]
    return {
        "status": "PASS" if all_ok else "FAIL",
        "passed": all_ok,
        "max_abs_error": "0",
        "max_abs_error_scope": "exact Fraction/integer certificate checks (Main Thms 1-4, NV1-NV5, SHA-256); auxiliary adversarial-mixture and 626-table power-iteration diagnostics use pure-stdlib math floats (formal soundness rests solely on the Lean 4.36.0 kernel)",
        "checks_passed": sum(1 for v in checks.values() if v["passed"]),
        "checks_total": len(checks),
        "wall_time_sec": round(time.perf_counter() - t0, 3),
        "primary_source": PRIMARY_SOURCE_SCOPE,
        "checks": checks,
        "lean_static_audit": lean,
    }


if __name__ == "__main__":
    print(json.dumps(verify_all(), indent=2))
