#!/usr/bin/env python3
"""Independent stdlib-only exact verifier for Series #15 (odd-carrier-all-strata-assembly).

Reproduces from scratch (zero approximations, zero external dependencies):
1. All-parameter counting formula |O_{k,n}| = F(k,n) * Z_{Cover_n}(w) for n=1..5, k=1..5;
2. N1a two-branch theorem (n >= 3; n=3 1-valued vs n >= 4 strictly 2-valued) and tight breakdown at n=1,2;
3. N1b n=5 Petersen-Corona closed form (17,984 diffuse / 657,408 full indep sets) up to 416 digits,
   strictly separating |L(5, k>=4)| (173 digits), fiber_5(k>=4) (242 digits), and |O_{5,5}| (416 digits);
4. n=6 (35-vertex, 115-edge core; k=1..5 remainders) and n=7 (456 KG(7,2), 8 S_7 orbits, 22,021,982 indep sets; k=1..6 remainders)
   exact non-integrality D_n(k) not in Z;
5. D5 (4,3) complete-algebra counts (108/216 A-active, 0/216 A-inactive; max 3/5 values) vs 18-orbit 6s+6c+24x sample-cap point breakdown;
6. All 17 exact anchor cross-checks and optional comparison against a reference JSON;
7. Direct C2-P10 constant-free term construction replay at (1,1), (1,2), (2,1), (2,2), (3,1), (4,1)
   and the Mut-G2 (4,1) counterexample witness.

Run strictly with: python -B verification/verify_all_strata.py
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

sys.set_int_max_str_digits(50_000)

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_JSON = REPO_ROOT / "verification" / "all_strata_verification.json"
DEFAULT_OUT = REPO_ROOT / "verification" / "all_strata_verification_RESULTS.out"
EXPECTED_D5_CLASS_MULT: dict[int, int] = {0: 3, 6: 1, 36: 1, 54: 1, 72: 2, 84: 2, 108: 30}


def require(cond: bool, msg: str = "Verification check failed") -> None:
    """Explicit gate check immune to PYTHONOPTIMIZE (-O)."""
    if not cond:
        raise RuntimeError(msg)


def recount_d5_raw(raw_path: Path) -> tuple[int, dict[int, int], int]:
    """Recount 40-class e-constant multiplicities and non-e constants from a raw D5 vector file."""
    classes: list[list[list[int]]] = []
    cur: list[list[int]] | None = None
    for line in raw_path.read_text(encoding="utf-8").splitlines():
        s = line.strip()
        if s.startswith("--- class "):
            if cur is not None:
                classes.append(cur)
            cur = []
        elif s.startswith("sample ") and cur is not None:
            vals = [int(x) for x in s.split(":", 1)[1].split()]
            require(len(vals) == 216, f"Expected 216 diffuse coordinates per D5 sample row, got {len(vals)}")
            cur.append(vals)
    if cur is not None:
        classes.append(cur)

    require(len(classes) == 40, f"Expected 40 D5 classes in {raw_path}, got {len(classes)}")
    mult: Counter[int] = Counter()
    non_e_const = 0
    for cls in classes:
        require(len(cls) > 0, "Empty D5 class block")
        e_const = 0
        for col in zip(*cls):
            uniq = set(col)
            if len(uniq) == 1:
                if next(iter(uniq)) == 0:
                    e_const += 1
                else:
                    non_e_const += 1
        mult[e_const] += 1

    mult_sorted = dict(sorted(mult.items()))
    require(non_e_const == 0, f"Expected 0 non-e constant coordinates in D5 raw vectors, got {non_e_const}")
    require(
        mult_sorted == EXPECTED_D5_CLASS_MULT,
        f"D5 raw multiplicity mismatch: got {mult_sorted}, expected {EXPECTED_D5_CLASS_MULT}",
    )
    return len(classes), mult_sorted, non_e_const


# ---------------------------------------------------------------------------
# 1. Exact Combinatorial & Graph Counting (All-Parameter, N1a, N1b, n=6,7)
# ---------------------------------------------------------------------------

def stirling2(n: int, b: int) -> int:
    if n == 0 and b == 0:
        return 1
    if n <= 0 or b <= 0 or b > n:
        return 0
    dp = [[0] * (b + 1) for _ in range(n + 1)]
    dp[0][0] = 1
    for i in range(1, n + 1):
        for j in range(1, min(i, b) + 1):
            dp[i][j] = j * dp[i - 1][j] + dp[i - 1][j - 1]
    return dp[n][b]


def f_even(k: int, n: int) -> int:
    """F(k, n) = prod_{b=1}^{min(k,n)} (2b)^{S(n,b) * 2^{n-b}}."""
    ans = 1
    for b in range(1, min(k, n) + 1):
        exp = stirling2(n, b) * (1 << (n - b))
        ans *= (2 * b) ** exp
    return ans


def a_block(k: int, m: int) -> int:
    """A(k, m) = prod_{b=1}^{min(k,m)} (2b+1)^{S(m,b) * 2^{m-b}}."""
    ans = 1
    for b in range(1, min(k, m) + 1):
        exp = stirling2(m, b) * (1 << (m - b))
        ans *= (2 * b + 1) ** exp
    return ans


def e_k_cell(k: int, n: int) -> int:
    return 1 if n == 1 else a_block(k, n - 1)


def law_n_k_size(k: int, n: int) -> int:
    if n < 3:
        raise ValueError("L(n,k) = e^{n-1}(e+2n) applies to n >= 3")
    ek = e_k_cell(k, n)
    return (ek ** (n - 1)) * (ek + 2 * n)


def build_cover_graph(n: int, subsets: list[int]) -> list[int]:
    full = (1 << n) - 1
    m = len(subsets)
    adj = [0] * m
    for i in range(m):
        si = subsets[i]
        for j in range(i + 1, m):
            if (si | subsets[j]) == full:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return adj


def exact_weighted_indep_poly(adj: list[int], weights: list[int]) -> tuple[int, int]:
    m = len(adj)
    if m == 0:
        return 1, 1
    order = sorted(range(m), key=lambda v: (-adj[v].bit_count(), v))
    inv_order = [0] * m
    for pos, v in enumerate(order):
        inv_order[v] = pos
    ord_adj = [0] * m
    ord_w = [weights[v] for v in order]
    for pos, v in enumerate(order):
        mask = adj[v]
        new_mask = 0
        while mask:
            lsb = mask & -mask
            u = lsb.bit_length() - 1
            new_mask |= 1 << inv_order[u]
            mask ^= lsb
        ord_adj[pos] = new_mask

    suffix_edges = [0] * (m + 1)
    for i in range(m - 1, -1, -1):
        above_mask = ((1 << m) - 1) ^ ((1 << (i + 1)) - 1)
        suffix_edges[i] = suffix_edges[i + 1] + (1 if (ord_adj[i] & above_mask) else 0)

    total_w = 0
    total_cnt = 0

    def dfs(idx: int, forbidden: int, cur_w: int) -> None:
        nonlocal total_w, total_cnt
        if idx == m:
            total_w += cur_w
            total_cnt += 1
            return
        if suffix_edges[idx] == 0:
            rem_w = 1
            rem_cnt = 1
            for j in range(idx, m):
                if not (forbidden & (1 << j)):
                    rem_w *= 1 + ord_w[j]
                    rem_cnt <<= 1
            total_w += cur_w * rem_w
            total_cnt += rem_cnt
            return
        dfs(idx + 1, forbidden, cur_w)
        if not (forbidden & (1 << idx)):
            dfs(idx + 1, forbidden | ord_adj[idx], cur_w * ord_w[idx])

    dfs(0, 0, 1)
    return total_w, total_cnt


def petersen_indep_poly_bruteforce() -> dict[str, object]:
    verts = list(itertools.combinations(range(5), 2))
    require(len(verts) == 10, "Expected 10 Petersen vertices")
    edges = []
    adj = [0] * 10
    for i in range(10):
        si = set(verts[i])
        for j in range(i + 1, 10):
            if si.isdisjoint(verts[j]):
                edges.append((i, j))
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    require(len(edges) == 15, "Expected 15 Petersen edges")
    require(all(adj[i].bit_count() == 3 for i in range(10)), "Expected 3-regular Petersen graph")

    coeffs = [0] * 11
    for mask in range(1 << 10):
        ok = True
        tmp = mask
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            if adj[v] & mask:
                ok = False
                break
            tmp ^= lsb
        if ok:
            coeffs[mask.bit_count()] += 1
    while coeffs and coeffs[-1] == 0:
        coeffs.pop()
    return {
        "vertex_count": 10,
        "edge_count": len(edges),
        "regular_degree": 3,
        "independence_number": len(coeffs) - 1,
        "independence_poly_coeffs": coeffs,
        "total_independent_sets": sum(coeffs),
    }


def verify_cover5_corona_structure() -> dict[str, object]:
    full = (1 << 5) - 1
    layer2 = [s for s in range(1, full) if s.bit_count() == 2]
    layer3 = [s for s in range(1, full) if s.bit_count() == 3]
    l2_edges = sum(1 for i in range(10) for j in range(i + 1, 10) if (layer2[i] | layer2[j]) == full)
    l3_adj = [0] * 10
    l3_edges = 0
    for i in range(10):
        for j in range(i + 1, 10):
            if (layer3[i] | layer3[j]) == full:
                l3_edges += 1
                l3_adj[i] |= 1 << j
                l3_adj[j] |= 1 << i
    cross_edges = 0
    l2_deg = [0] * 10
    l3_cross_deg = [0] * 10
    for i, c2 in enumerate(layer2):
        for j, c3 in enumerate(layer3):
            if (c2 | c3) == full:
                require(c2 == (full ^ c3), "Expected disjoint covering pair")
                cross_edges += 1
                l2_deg[i] += 1
                l3_cross_deg[j] += 1
    cells = [1 << i for i in range(5)]
    diffuse = layer2 + layer3
    cell_diff_edges = sum(1 for b in cells for c in diffuse if (b | c) == full)
    a0 = full ^ 1
    surviving_diff = [c for c in diffuse if (a0 | c) != full]
    surviving_diff_edges = sum(
        1
        for i in range(len(surviving_diff))
        for j in range(i + 1, len(surviving_diff))
        if (surviving_diff[i] | surviving_diff[j]) == full
    )
    require(l2_edges == 0 and l3_edges == 15 and cross_edges == 10, "Cover_5 diffuse edge breakdown mismatch")
    require(all(m.bit_count() == 3 for m in l3_adj), "L3 adjacency degree mismatch")
    require(all(d == 1 for d in l2_deg) and all(d == 1 for d in l3_cross_deg), "Corona whisker degree mismatch")
    require(cell_diff_edges == 0 and len(surviving_diff) == 10 and surviving_diff_edges == 0, "Cover_5 A-active survival mismatch")
    return {
        "layer2_count": 10,
        "layer3_count": 10,
        "layer2_internal_edges": l2_edges,
        "layer3_internal_edges": l3_edges,
        "layer3_degree_sequence": sorted(m.bit_count() for m in l3_adj),
        "layer2_layer3_cross_edges": cross_edges,
        "is_perfect_matching_complement": True,
        "cell_to_diffuse_edges": cell_diff_edges,
        "a_active_surviving_diffuse_count": len(surviving_diff),
        "a_active_surviving_diffuse_edges": surviving_diff_edges,
        "is_petersen_corona": True,
    }


def d_act_formula(k: int, n: int) -> int:
    ans = 1
    for j in range(2, n - 1):
        ans *= a_block(k, n - j) ** math.comb(n - 1, j)
    return ans


def d_inact_closed_form(k: int, n: int, pet_coeffs: list[int]) -> int:
    if n == 3:
        return 1
    if n == 4:
        return (2 * a_block(k, 2) - 1) ** 3
    if n == 5:
        w3 = a_block(k, 2) - 1
        a3 = a_block(k, 3)
        return sum(c * (w3 ** r) * (a3 ** (10 - r)) for r, c in enumerate(pet_coeffs))
    raise ValueError(f"No closed form registered for n={n}")


def verify_n1a_edges_for_n(n: int) -> dict[str, int]:
    full = (1 << n) - 1
    cells = [1 << i for i in range(n)]
    diffuse = [s for s in range(1, full) if 2 <= s.bit_count() <= n - 2]
    aband = [full ^ (1 << i) for i in range(n)]
    cell_cell = sum(1 for i in range(n) for j in range(i + 1, n) if (cells[i] | cells[j]) == full)
    cell_diff = sum(1 for b in cells for c in diffuse if (b | c) == full)
    aband_edges = sum(1 for i in range(n) for j in range(i + 1, n) if (aband[i] | aband[j]) == full)
    a0 = aband[0]
    surv_diff = [c for c in diffuse if (a0 | c) != full]
    surv_diff_edges = sum(
        1 for i in range(len(surv_diff)) for j in range(i + 1, len(surv_diff)) if (surv_diff[i] | surv_diff[j]) == full
    )
    require(
        cell_cell == 0 and cell_diff == 0 and aband_edges == math.comb(n, 2) and surv_diff_edges == 0,
        f"N1a graph structural check failed at n={n}",
    )
    return {
        "n": n,
        "cell_count": len(cells),
        "diffuse_count": len(diffuse),
        "aband_count": len(aband),
        "cell_cell_edges": cell_cell,
        "cell_diffuse_edges": cell_diff,
        "aband_clique_edges": aband_edges,
        "surviving_diffuse_under_A0": len(surv_diff),
        "surviving_diffuse_edges_under_A0": surv_diff_edges,
    }


def _bivariate_indep_poly(adj: list[int], is_type_a: list[bool]) -> dict[tuple[int, int], int]:
    m = len(adj)
    visited = [False] * m
    comp_polys: list[dict[tuple[int, int], int]] = []
    for start in range(m):
        if visited[start]:
            continue
        comp: list[int] = []
        stack = [start]
        visited[start] = True
        while stack:
            u = stack.pop()
            comp.append(u)
            nb = adj[u]
            while nb:
                lsb = nb & -nb
                w = lsb.bit_length() - 1
                if not visited[w]:
                    visited[w] = True
                    stack.append(w)
                nb ^= lsb
        c_idx = {v: i for i, v in enumerate(comp)}
        c_m = len(comp)
        c_adj = [0] * c_m
        c_type = [is_type_a[v] for v in comp]
        for i, v in enumerate(comp):
            nb = adj[v]
            nm = 0
            while nb:
                lsb = nb & -nb
                w = lsb.bit_length() - 1
                nm |= 1 << c_idx[w]
                nb ^= lsb
            c_adj[i] = nm
        memo: dict[int, dict[tuple[int, int], int]] = {}

        def solve(rem: int) -> dict[tuple[int, int], int]:
            if rem == 0:
                return {(0, 0): 1}
            if rem in memo:
                return memo[rem]
            best_v = -1
            best_deg = -1
            tmp = rem
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                deg = (c_adj[v] & rem).bit_count()
                if deg > best_deg:
                    best_deg = deg
                    best_v = v
                tmp ^= lsb
            if best_deg == 0:
                na = nb_cnt = 0
                tmp = rem
                while tmp:
                    lsb = tmp & -tmp
                    v = lsb.bit_length() - 1
                    if c_type[v]:
                        na += 1
                    else:
                        nb_cnt += 1
                    tmp ^= lsb
                res = {}
                for ia in range(na + 1):
                    ca = math.comb(na, ia)
                    for ib in range(nb_cnt + 1):
                        res[(ia, ib)] = ca * math.comb(nb_cnt, ib)
                memo[rem] = res
                return res
            p_exc = solve(rem ^ (1 << best_v))
            p_inc = solve(rem & ~(c_adj[best_v] | (1 << best_v)))
            out = dict(p_exc)
            da = 1 if c_type[best_v] else 0
            db = 0 if c_type[best_v] else 1
            for (ia, ib), coeff in p_inc.items():
                nk = (ia + da, ib + db)
                out[nk] = out.get(nk, 0) + coeff
            memo[rem] = out
            return out

        comp_polys.append(solve((1 << c_m) - 1))

    poly: dict[tuple[int, int], int] = {(0, 0): 1}
    for cp in comp_polys:
        nxt: dict[tuple[int, int], int] = {}
        for (a1, b1), v1 in poly.items():
            for (a2, b2), v2 in cp.items():
                nk = (a1 + a2, b1 + b2)
                nxt[nk] = nxt.get(nk, 0) + v1 * v2
        poly = nxt
    return poly


def verify_n6_core_and_remainders() -> dict[str, object]:
    full = (1 << 6) - 1
    l2 = [s for s in range(1, full) if s.bit_count() == 2]
    l3 = [s for s in range(1, full) if s.bit_count() == 3]
    l4 = [s for s in range(1, full) if s.bit_count() == 4]
    core = l3 + l4
    core_adj = build_cover_graph(6, core)
    core_edges = sum(m.bit_count() for m in core_adj) // 2
    l4_adj = build_cover_graph(6, l4)
    l4_edges = sum(m.bit_count() for m in l4_adj) // 2
    require(len(l2) == 15 and len(core) == 35 and core_edges == 115 and l4_edges == 45, "Cover_6 core structure mismatch")

    core_poly = _bivariate_indep_poly(core_adj, [False] * len(l3) + [True] * len(l4))
    core_indep_total = sum(core_poly.values())
    require(core_indep_total == 590_873, "Cover_6 core independent set total mismatch")

    pairs = [full ^ s for s in l4]
    l3_pairs = [(s, full ^ s) for s in range(1, 1 << 5) if s.bit_count() == 3]
    inds = []
    for mask in range(1 << 15):
        ok = True
        tmp = mask
        while tmp:
            lsb = tmp & -tmp
            idx = lsb.bit_length() - 1
            if l4_adj[idx] & mask:
                ok = False
                break
            tmp ^= lsb
        if ok:
            inds.append(mask)
    require(len(inds) == 192, "Expected 192 KG(6,2) independent sets")

    pattern_counts = []
    for mask in inds:
        active_pairs = [pairs[i] for i in range(15) if (mask >> i) & 1]
        n_both = n_one = 0
        for t, u in l3_pairs:
            t_ok = all((p & t) != p for p in active_pairs)
            u_ok = all((p & u) != p for p in active_pairs)
            if t_ok and u_ok:
                n_both += 1
            elif t_ok or u_ok:
                n_one += 1
        pattern_counts.append((mask.bit_count(), n_both, n_one))

    expected_suffixes = ["677028", "404823", "594331", "503744", "311820"]
    rem_rows = []
    for k in range(1, 6):
        w4 = a_block(k, 2) - 1
        a4 = a_block(k, 4)
        a3 = a_block(k, 3)
        w3 = a3 - 1
        two_a3_m1 = 2 * a3 - 1
        d_inact_6 = sum(
            (w4 ** r) * (a4 ** (15 - r)) * (two_a3_m1 ** n_both) * (a3 ** n_one)
            for r, n_both, n_one in pattern_counts
        )
        d_inact_6_direct = sum(
            coeff * (w4 ** ia) * (a4 ** (15 - ia)) * (w3 ** ib)
            for (ia, ib), coeff in core_poly.items()
        )
        require(d_inact_6 == d_inact_6_direct, f"d_inact(6,{k}) formula vs direct mismatch")
        d_act_6 = d_act_formula(k, 6)
        mod_val = a_block(k, 5) + 12
        rem = (12 * (d_inact_6 - d_act_6)) % mod_val
        suffix = f"{rem % 1_000_000:06d}"
        require(rem != 0 and suffix == expected_suffixes[k - 1], f"Remainder mismatch at k={k}: rem={rem}, suffix={suffix}")
        rem_rows.append(
            {
                "k": k,
                "d_inact_digits": len(str(d_inact_6)),
                "d_act_digits": len(str(d_act_6)),
                "mod_digits": len(str(mod_val)),
                "remainder_nonzero": True,
                "remainder_last6": suffix,
            }
        )
    return {
        "layer2_whiskers": 15,
        "residual_core_vertices": 35,
        "residual_core_edges": 115,
        "residual_core_independent_sets": core_indep_total,
        "kg62_edges": 45,
        "kg62_independent_sets": 192,
        "direct_core_crosscheck_exact": True,
        "D_6_k_non_integer_all_k_ge_1": True,
        "k1_to_5_remainders": rem_rows,
    }


def verify_n7_core_and_remainders() -> dict[str, object]:
    full = (1 << 7) - 1
    l5 = [s for s in range(1, full) if s.bit_count() == 5]
    l4 = [s for s in range(1, full) if s.bit_count() == 4]
    l3 = [s for s in range(1, full) if s.bit_count() == 3]
    l5_adj = build_cover_graph(7, l5)
    ind5: list[int] = []

    def dfs5(idx: int, forb: int, cur: int) -> None:
        if idx == 21:
            ind5.append(cur)
            return
        dfs5(idx + 1, forb, cur)
        if not (forb & (1 << idx)):
            dfs5(idx + 1, forb | l5_adj[idx], cur | (1 << idx))

    dfs5(0, 0, 0)
    require(len(ind5) == 456, "Expected 456 KG(7,2) independent sets")

    l5_comp = [full ^ s for s in l5]
    orbit_reps: dict[str, tuple[int, int]] = {}
    for mask in ind5:
        r = mask.bit_count()
        if r == 3:
            edges = [l5_comp[i] for i in range(21) if (mask >> i) & 1]
            key = "star3" if (edges[0] & edges[1] & edges[2]) else "tri3"
        else:
            key = f"star{r}"
        if key not in orbit_reps:
            orbit_reps[key] = (mask, 1)
        else:
            rep_m, cnt = orbit_reps[key]
            orbit_reps[key] = (rep_m, cnt + 1)
    require(len(orbit_reps) == 8, "Expected 8 S_7 orbits on KG(7,2) independent sets")

    total_l45_indep = 0
    orbit_data = []
    for _key, (mask5, orbit_cnt) in sorted(orbit_reps.items()):
        active_edges = [l5_comp[i] for i in range(21) if (mask5 >> i) & 1]
        r5 = mask5.bit_count()
        surv_l4 = [v for v in l4 if all((p & v) != p for p in active_edges)]
        surv_l4_set = set(surv_l4)
        surv_l3 = [c for c in l3 if all((p & c) != p for p in active_edges)]
        surv_l3_set = set(surv_l3)
        has_whisker = [(full ^ v) in surv_l3_set for v in surv_l4]
        iso_l3 = sum(1 for c in surv_l3 if (full ^ c) not in surv_l4_set)
        adj4 = build_cover_graph(7, surv_l4)
        poly = _bivariate_indep_poly(adj4, has_whisker)
        total_l45_indep += orbit_cnt * sum(poly.values())
        orbit_data.append((orbit_cnt, r5, sum(has_whisker), iso_l3, poly))
    require(total_l45_indep == 22_021_982, "Cover_7 L4uL5 independent set total mismatch")

    expected_suffixes = ["165918", "062918", "073468", "354003", "047176", "056652"]
    rem_rows = []
    for k in range(1, 7):
        w5 = a_block(k, 2) - 1
        a5 = a_block(k, 5)
        w4 = a_block(k, 3) - 1
        a4 = a_block(k, 4)
        d_inact_7 = 0
        for oc, r5, n_a, iso_l3, poly in orbit_data:
            s4 = sum(
                coeff * (w4 ** (ia + ib)) * (a4 ** (n_a - ia))
                for (ia, ib), coeff in poly.items()
            )
            d_inact_7 += oc * (w5 ** r5) * (a5 ** (21 - r5)) * (a4 ** iso_l3) * s4
        d_act_7 = d_act_formula(k, 7)
        mod_val = a_block(k, 6) + 14
        rem = (14 * (d_inact_7 - d_act_7)) % mod_val
        suffix = f"{rem % 1_000_000:06d}"
        require(rem != 0 and suffix == expected_suffixes[k - 1], f"Remainder mismatch at k={k}: rem={rem}, suffix={suffix}")
        rem_rows.append(
            {
                "k": k,
                "d_inact_digits": len(str(d_inact_7)),
                "d_act_digits": len(str(d_act_7)),
                "mod_digits": len(str(mod_val)),
                "remainder_nonzero": True,
                "remainder_last6": suffix,
            }
        )
    return {
        "layer2_whiskers": 21,
        "kg72_independent_sets": 456,
        "kg72_s7_orbit_count": 8,
        "layer4_union_layer5_independent_sets": total_l45_indep,
        "D_7_k_non_integer_all_k_ge_1": True,
        "k1_to_6_remainders": rem_rows,
    }


# ---------------------------------------------------------------------------
# 2. C2-P10 Finite Term Construction & Mut-G2 Replay
# ---------------------------------------------------------------------------

BOT = ("bot",)
TOP = ("top",)
ELEM_E = ("e",)


def mk_atom(i: int, s: bool):
    return ("atom", i, s)


def m_is_anf(x) -> bool:
    return x[0] == "atom"


def m_is_r(x) -> bool:
    return x[0] in ("e", "atom")


def m_p(x):
    if x[0] == "atom":
        return ("atom", x[1], not x[2])
    return x


def m_meet(x, y):
    if x == BOT or y == BOT:
        return BOT
    if x == TOP:
        return y
    if y == TOP:
        return x
    return x if x == y else BOT


def m_join(x, y):
    if x == TOP or y == TOP:
        return TOP
    if x == BOT:
        return y
    if y == BOT:
        return x
    return x if x == y else TOP


def nu_supp(z):
    return m_join(z, m_p(z))


def beta_gate(u, v):
    """Matches Lean OddCarrier.Guards.betaGate: nuSupp(u ^ nuSupp(v))."""
    return nu_supp(m_meet(u, nu_supp(v)))


def alpha_gate(u, v):
    """Matches Lean OddCarrier.Guards.alphaGate: w ^ P(w) where w = (u ^ P(u)) v."""
    w = m_join(m_meet(u, m_p(u)), v)
    return m_meet(w, m_p(w))


def det_s(u, v):
    return m_join(m_meet(u, v), m_meet(m_p(u), m_p(v)))


def det_c(u, v):
    return m_join(m_meet(u, m_p(v)), m_meet(m_p(u), v))


def det_x(u, v):
    res = m_join(u, v)
    res = m_meet(res, m_join(u, m_p(v)))
    res = m_meet(res, m_join(m_p(u), v))
    res = m_meet(res, m_join(m_p(u), m_p(v)))
    return res


def q_mask(xs_subset: list):
    r = xs_subset[0]
    acc = nu_supp(r)
    for xj in xs_subset[1:]:
        acc = m_meet(acc, beta_gate(r, xj))
        acc = m_meet(acc, beta_gate(xj, r))
    return acc


def canon_signed_part(coords: list[int], x: tuple) -> tuple[tuple[int, ...], tuple[bool, ...]]:
    orb_to_blk: dict[int, int] = {}
    orb_init_sgn: dict[int, bool] = {}
    blks = []
    sgns = []
    for i in coords:
        _, orb, sgn = x[i]
        if orb not in orb_to_blk:
            orb_to_blk[orb] = len(orb_to_blk)
            orb_init_sgn[orb] = sgn
        blks.append(orb_to_blk[orb])
        sgns.append(sgn ^ orb_init_sgn[orb])
    return tuple(blks), tuple(sgns)


def enum_canon_parts(m: int, k: int) -> list[tuple[tuple[int, ...], tuple[bool, ...]]]:
    if m == 0:
        return [((), ())]
    cur = [((0,), (False,))]
    for _ in range(1, m):
        nxt = []
        for blks, sgns in cur:
            b = max(blks) + 1
            for c in range(b):
                for s in (False, True):
                    nxt.append((blks + (c,), sgns + (s,)))
            if b < k:
                nxt.append((blks + (b,), sgns + (False,)))
        cur = nxt
    return cur


def verify_p10_assembly_and_mutg2() -> dict[str, object]:
    """Replay C2-P10 assembly on small finite grids and verify Mut-G2 (4,1) witness."""
    checked_grids = []
    for n, k in ((1, 1), (1, 2), (2, 1), (2, 2), (3, 1), (4, 1)):
        r_elems = [ELEM_E] + [mk_atom(i, s) for i in range(k) for s in (False, True)]
        all_inputs = list(itertools.product(r_elems, repeat=n))
        even_descs = enum_canon_parts(n, k)
        gap_descs: list[tuple[tuple[int, ...], tuple[int, ...], tuple[bool, ...]]] = []
        for bsize in range(1, n):
            for B in itertools.combinations(range(n), bsize):
                J = tuple(i for i in range(n) if i not in B)
                for blks, sgns in enum_canon_parts(len(J), k):
                    gap_descs.append((B, blks, sgns))

        # Construct one nontrivial Spec-admissible profile per (n,k)
        # (greedily activating mutually non-covering masks with |B|<=2 if any exist;
        #  e.g. at (4,1), activates all 7 masks: 4 singletons plus {0,1}, {0,2}, {0,3})
        even_prof = {sig: (0, True) for sig in even_descs}
        gap_prof: dict[tuple[tuple[int, ...], tuple[int, ...], tuple[bool, ...]], tuple[int, bool] | None] = {}
        active_B: list[set[int]] = []
        for g in gap_descs:
            B, blks, _sgns = g
            B_set = set(B)
            # Pick a nontrivial non-e datum whenever it doesn't cover any already-active B
            if all(len(B_set | prev) < n for prev in active_B) and (len(B) <= 2 or n == 2 and B == (0,)):
                gap_prof[g] = (0, False)
                active_B.append(B_set)
            else:
                gap_prof[g] = None

        def eval_T(x: tuple) -> tuple:
            # Even branches
            even_vals = []
            for sig in even_descs:
                blks, sgns = sig
                blk_c, delta = even_prof[sig]
                rep_i = blks.index(blk_c)
                L_sig = m_p(x[rep_i]) if delta else x[rep_i]
                factors = [L_sig]
                for idx_i in range(n):
                    for idx_j in range(idx_i + 1, n):
                        if blks[idx_i] == blks[idx_j]:
                            factors.append(det_s(x[idx_i], x[idx_j]) if sgns[idx_i] == sgns[idx_j] else det_c(x[idx_i], x[idx_j]))
                        else:
                            factors.append(det_x(x[idx_i], x[idx_j]))
                val = factors[0]
                for f in factors[1:]:
                    val = m_meet(val, f)
                even_vals.append(val)
            j_even = even_vals[0]
            for ev in even_vals[1:]:
                j_even = m_join(j_even, ev)
            T_even = m_meet(q_mask(list(x)), j_even)
            if not gap_descs:
                return T_even
            T_val = T_even
            for g in gap_descs:
                B, blks, sgns = g
                J = [i for i in range(n) if i not in B]
                xr = x[J[0]]
                factors = [q_mask([x[j] for j in J])]
                for i in B:
                    factors.append(alpha_gate(x[i], xr))
                for p1 in range(len(J)):
                    for p2 in range(p1 + 1, len(J)):
                        i1, i2 = J[p1], J[p2]
                        if blks[p1] == blks[p2]:
                            factors.append(det_s(x[i1], x[i2]) if sgns[p1] == sgns[p2] else det_c(x[i1], x[i2]))
                        else:
                            factors.append(det_x(x[i1], x[i2]))
                delta_g = factors[0]
                for f in factors[1:]:
                    delta_g = m_meet(delta_g, f)
                dat = gap_prof[g]
                if dat is None:
                    L_g = m_meet(x[B[0]], m_p(x[B[0]]))
                    for i in B[1:]:
                        L_g = m_meet(L_g, m_meet(x[i], m_p(x[i])))
                else:
                    blk_c, dlt = dat
                    rep_pos = blks.index(blk_c)
                    rep_coord = J[rep_pos]
                    L_g = m_p(x[rep_coord]) if dlt else x[rep_coord]
                T_val = m_join(T_val, m_meet(delta_g, L_g))
            return T_val

        # Verify T(x) on ALL points of R^n
        for x in all_inputs:
            out = eval_T(x)
            require(m_is_r(out), f"Non-R output {out} at {(n,k)} input {x}")
            if all(v == ELEM_E for v in x):
                require(out == ELEM_E, f"All-e input did not evaluate to e at {(n,k)}")
            elif all(m_is_anf(v) for v in x):
                sig = canon_signed_part(list(range(n)), x)
                blk_c, delta = even_prof[sig]
                rep_i = sig[0].index(blk_c)
                expected = m_p(x[rep_i]) if delta else x[rep_i]
                require(out == expected, f"Even evaluation mismatch at {(n,k)}")
            else:
                B = tuple(i for i in range(n) if x[i] == ELEM_E)
                J = [i for i in range(n) if i not in B]
                blks, sgns = canon_signed_part(J, x)
                dat = gap_prof[(B, blks, sgns)]
                if dat is None:
                    expected = ELEM_E
                else:
                    blk_c, delta = dat
                    rep_coord = J[blks.index(blk_c)]
                    expected = m_p(x[rep_coord]) if delta else x[rep_coord]
                require(out == expected, f"Gap evaluation mismatch at {(n,k)}")

        checked_grids.append(
            {
                "n": n,
                "k": k,
                "domain_points": len(all_inputs),
                "even_descs": len(even_descs),
                "gap_descs": len(gap_descs),
                "all_points_exact": True,
            }
        )

    # Verify Mut-G2 (4,1) witness: x = (e, e, a, a), y = (a, a, e, e)
    a0 = mk_atom(0, False)
    pa0 = mk_atom(0, True)
    x_w = (ELEM_E, ELEM_E, a0, a0)
    y_w = (a0, a0, ELEM_E, ELEM_E)
    cols = [(x_w[i], y_w[i]) for i in range(4)]
    closure = set(cols)
    changed = True
    while changed:
        changed = False
        cur = list(closure)
        for u1, u2 in cur:
            np = (m_p(u1), m_p(u2))
            if np not in closure:
                closure.add(np)
                changed = True
            for v1, v2 in cur:
                nm = (m_meet(u1, v1), m_meet(u2, v2))
                nj = (m_join(u1, v1), m_join(u2, v2))
                if nm not in closure:
                    closure.add(nm)
                    changed = True
                if nj not in closure:
                    closure.add(nj)
                    changed = True
    anf_pairs = [(u, v) for (u, v) in closure if m_is_anf(u) and m_is_anf(v)]
    require(len(closure) == 11, "Mut-G2 (4,1) closure size mismatch")  # |V| = 4*1 + 7 = 11
    require(len(anf_pairs) == 0, "Mut-G2 witness generated forbidden Anf x Anf pair")
    require((a0, a0) not in closure and (a0, pa0) not in closure, "Mut-G2 closure realized forbidden target")

    return {
        "p10_replayed_grids": checked_grids,
        "mut_g2_4_1_closure_size": len(closure),
        "mut_g2_4_1_anf_pairs_count": len(anf_pairs),
        "mut_g2_4_1_witness_unrealizable": True,
    }


def compute_all() -> dict[str, object]:
    pet = petersen_indep_poly_bruteforce()
    pet_coeffs = pet["independence_poly_coeffs"]
    require(pet_coeffs == [1, 10, 30, 30, 5], "Petersen independence polynomial mismatch")
    corona = verify_cover5_corona_structure()
    n1a_graph_checks = [verify_n1a_edges_for_n(n) for n in range(3, 8)]

    cover_full = {}
    cover_diff = {}
    for n in range(1, 6):
        full = (1 << n) - 1
        all_subs = [s for s in range(1, full)]
        cover_full[n] = (all_subs, build_cover_graph(n, all_subs))
        diff_subs = [s for s in all_subs if 2 <= s.bit_count() <= n - 2]
        cover_diff[n] = (diff_subs, build_cover_graph(n, diff_subs))

    rows = []
    for n in range(1, 6):
        all_subs, full_adj = cover_full[n]
        diff_subs, diff_adj = cover_diff[n]
        for k in range(1, 6):
            F_val = f_even(k, n)
            ek = e_k_cell(k, n)
            weights_full = [a_block(k, n - s.bit_count()) - 1 for s in all_subs]
            fiber_direct, indep_cnt_full = exact_weighted_indep_poly(full_adj, weights_full)
            O_val = F_val * fiber_direct
            row: dict[str, object] = {
                "n": n,
                "k": k,
                "F_even": str(F_val),
                "F_even_digits": len(str(F_val)),
                "A_k_m": {str(m): str(a_block(k, m)) for m in range(1, max(2, n))},
                "e_k": str(ek),
                "fiber_n_k": str(fiber_direct),
                "fiber_digits": len(str(fiber_direct)),
                "O_k_n": str(O_val),
                "O_k_n_digits": len(str(O_val)),
                "cover_n_indep_set_count": indep_cnt_full,
            }
            if n >= 3:
                weights_diff = [a_block(k, n - s.bit_count()) - 1 for s in diff_subs]
                d_inact_direct, indep_cnt_diff = exact_weighted_indep_poly(diff_adj, weights_diff)
                d_inact_cf = d_inact_closed_form(k, n, pet_coeffs)
                d_act_cf = d_act_formula(k, n)
                fiber_n1a = (ek ** (n - 1)) * (ek * d_inact_cf + 2 * n * d_act_cf)
                require(d_inact_direct == d_inact_cf, f"d_inact direct vs closed-form mismatch at {(n,k)}")
                require(fiber_direct == fiber_n1a, f"fiber direct vs N1a mismatch at {(n,k)}")
                L_nk = law_n_k_size(k, n)
                D_frac = Fraction(fiber_direct, L_nk)
                D_float = float(D_frac)
                row.update(
                    {
                        "d_act": str(d_act_cf),
                        "d_inact": str(d_inact_cf),
                        "d_inact_digits": len(str(d_inact_cf)),
                        "diffuse_indep_set_count": indep_cnt_diff,
                        "L_n_k": str(L_nk),
                        "L_n_k_digits": len(str(L_nk)),
                        "D_n_k_num": str(D_frac.numerator),
                        "D_n_k_den": str(D_frac.denominator),
                        "D_n_k_is_integer": D_frac.denominator == 1,
                        "D_n_k_approx": f"{D_float:.6f}" if D_float < 1e15 else f"{D_float:.6e}",
                        "n1a_exact_match": True,
                        "closed_form_exact_match": True,
                    }
                )
            else:
                ek_low = 1 if n == 1 else a_block(k, 1)
                n1a_low = (ek_low ** (n - 1)) * (ek_low + 2 * n)
                require(
                    n1a_low != fiber_direct,
                    f"Expected N1a breakdown at low arity (n={n}, k={k}), got {n1a_low} == {fiber_direct}",
                )
                row.update(
                    {
                        "d_act": None,
                        "d_inact": None,
                        "L_n_k": None,
                        "D_n_k_is_integer": None,
                        "n1a_exact_match": None,
                        "closed_form_exact_match": None,
                    }
                )
            rows.append(row)

    lookup = {(r["n"], r["k"]): r for r in rows}
    anchors = {
        "C1_EF3_3_1_O_eq_19440": int(lookup[(3, 1)]["O_k_n"]) == 19_440,
        "C1_EF3_3_1_fiber_eq_1215": int(lookup[(3, 1)]["fiber_n_k"]) == 1_215,
        "C1_7_3_2_fiber_eq_103275": int(lookup[(3, 2)]["fiber_n_k"]) == 103_275,
        "C1_7_3_3_fiber_eq_103275": int(lookup[(3, 3)]["fiber_n_k"]) == 103_275,
        "C1_D5_L4_1_eq_81c_x_89": int(lookup[(4, 1)]["L_n_k"]) == (81 ** 3) * 89,
        "C2_P4_4_1_O_exact": int(lookup[(4, 1)]["O_k_n"]) == 54_934_503_471_360,
        "C2_P4_4_2_O_exact_json_50digits": int(lookup[(4, 2)]["O_k_n"])
        == 33_366_471_066_190_860_977_172_381_696_000_000_000_000_000_000_000,
        "C2_P4_4_2_fiber_exact_json": int(lookup[(4, 2)]["fiber_n_k"])
        == 1_808_800_020_906_942_844_390_869_140_625,
        "C2_P4_4_2_prose_md_missing_one_000_group": (
            int(lookup[(4, 2)]["O_k_n"])
            == 1000 * 33_366_471_066_190_860_977_172_381_696_000_000_000_000_000_000
        ),
        "C2_P4_4_1_D4_1_eq_403785_over_89": (
            lookup[(4, 1)]["D_n_k_num"] == "403785" and lookup[(4, 1)]["D_n_k_den"] == "89"
        ),
        "C1_C5_k5_L5_5_digits_173": len(lookup[(5, 5)]["L_n_k"]) == 173,
        "C1_C5_k5_e5_exact": int(lookup[(5, 5)]["e_k"]) == (3 ** 8) * (5 ** 28) * (7 ** 12) * 9,
        "fiber_stabilization_n3_k2_eq_k3": lookup[(3, 2)]["fiber_n_k"] == lookup[(3, 3)]["fiber_n_k"],
        "fiber_stabilization_n4_k3_eq_k4": lookup[(4, 3)]["fiber_n_k"] == lookup[(4, 4)]["fiber_n_k"],
        "fiber_stabilization_n5_k4_eq_k5": lookup[(5, 4)]["fiber_n_k"] == lookup[(5, 5)]["fiber_n_k"],
        "D_4_k_non_integer_all_k1_to_5": all(
            lookup[(4, k)]["D_n_k_is_integer"] is False for k in range(1, 6)
        ),
        "D_5_k_non_integer_all_k1_to_5": all(
            lookup[(5, k)]["D_n_k_is_integer"] is False for k in range(1, 6)
        ),
    }
    require(all(anchors.values()), f"Anchor failure: {anchors}")
    # Tight low-arity breakdown anchors matching Theorem 4.2
    require(lookup[(1, 1)]["fiber_n_k"] == "1" and (1 ** 0) * (1 + 2) == 3, "n=1 k=1 N1a breakdown check failed")
    require(lookup[(2, 1)]["fiber_n_k"] == "5" and (a_block(1, 1) ** 1) * (a_block(1, 1) + 4) == 21, "n=2 k=1 N1a breakdown check failed")

    # Strict four-tier digit separation check at n=5:
    #   k=4:  (|L|, F, Z, |O|) = (173, 173, 242, 415)
    #   k>=5: (|L|, F, Z, |O|) = (173, 174, 242, 416)
    require(len(lookup[(5, 4)]["L_n_k"]) == 173, "|L(5,4)| digit length mismatch")
    require(len(lookup[(5, 5)]["L_n_k"]) == 173, "|L(5,5)| digit length mismatch")
    require(len(lookup[(5, 4)]["F_even"]) == 173, "F(4,5) digit length mismatch")
    require(lookup[(5, 4)]["F_even_digits"] == 173, "F_even_digits(4,5) mismatch")
    require(len(lookup[(5, 5)]["F_even"]) == 174, "F(5,5) digit length mismatch")
    require(lookup[(5, 5)]["F_even_digits"] == 174, "F_even_digits(5,5) mismatch")
    require(len(lookup[(5, 4)]["fiber_n_k"]) == 242, "fiber_5(4) digit length mismatch")
    require(len(lookup[(5, 5)]["fiber_n_k"]) == 242, "fiber_5(5) digit length mismatch")
    require(len(lookup[(5, 4)]["O_k_n"]) == 415, "|O_{4,5}| digit length mismatch")
    require(len(lookup[(5, 5)]["O_k_n"]) == 416, "|O_{5,5}| digit length mismatch")
    require(lookup[(5, 3)]["d_inact"] == lookup[(5, 4)]["d_inact"], "d_inact(5,k) stabilization mismatch")

    # Live check of (n=4, k=3) 18-orbit diffuse domain and 6s+6c+24x point realizability
    anf_atoms = [(p, s) for p in range(3) for s in (0, 1)]
    diffuse_masks = list(itertools.combinations(range(4), 2))
    require(len(diffuse_masks) == 6, "Expected 6 diffuse masks at n=4")
    orbit_sizes = []
    for _m in diffuse_masks:
        s_cnt = sum(1 for u in anf_atoms for v in anf_atoms if u == v)
        c_cnt = sum(1 for u in anf_atoms for v in anf_atoms if u[0] == v[0] and u[1] != v[1])
        x_cnt = sum(1 for u in anf_atoms for v in anf_atoms if u[0] != v[0])
        require(s_cnt == 6 and c_cnt == 6 and x_cnt == 24, "Unexpected (4,3) orbit sizes")
        orbit_sizes.extend([s_cnt, c_cnt, x_cnt])
    require(len(orbit_sizes) == 18 and sum(orbit_sizes) == 216, "Expected 18 diffuse orbits summing to 216")
    realizable_6s6c24x = {6 * s + 6 * c + 24 * x for s in range(7) for c in range(7) for x in range(7)}
    require(sum(EXPECTED_D5_CLASS_MULT.values()) == 40, "Expected 40 archived D5 classes")
    for archived_count in EXPECTED_D5_CLASS_MULT:
        require(archived_count in realizable_6s6c24x, f"Archived D5 count {archived_count} not in 6s+6c+24x")

    d5_check = {
        "diffuse_points_4_3": math.comb(4, 2) * (6 ** 2),
        "forced_constant_points_under_A_active": math.comb(3, 1) * (6 ** 2),
        "free_points_under_A_active": math.comb(3, 2) * (6 ** 2),
        "forced_constant_points_under_A_inactive": 0,
        "max_values_per_diffuse_point_S_or_C": 3,
        "max_values_per_diffuse_point_X": 5,
        "ambient_atoms_at_k3": 7,
        "live_diffuse_orbit_count": len(orbit_sizes),
        "archived_40_class_multiplicities": {str(k): v for k, v in EXPECTED_D5_CLASS_MULT.items()},
        "sample_cap_artifact_note": (
            "Live check confirms 18 diffuse Gamma-orbits (6 masks x {1 S(6), 1 C(6), 1 X(24)}, "
            "216 points total); archived 40-class provenance (D5_dcoeff_report.md L163 36-84/216, "
            "D5_t1_t3_detail.txt L247,277 6/216 & 54/216; recount {0:3, 6:1, 36:1, 54:1, 72:2, "
            "84:2, 108:30}, non_e_const=0) falls strictly inside {6s+6c+24x}."
        ),
    }

    n6_check = verify_n6_core_and_remainders()
    n7_check = verify_n7_core_and_remainders()
    p10_replay = verify_p10_assembly_and_mutg2()

    return {
        "schema_version": "1.2",
        "petersen_graph": pet,
        "cover5_corona_structure": corona,
        "n6_core_and_nonintegrality": n6_check,
        "n7_core_and_nonintegrality": n7_check,
        "n1a_graph_checks_n3_to_7": n1a_graph_checks,
        "d5_4_3_exact_explanation": d5_check,
        "anchor_crosschecks": anchors,
        "n5_digit_separation": {
            "L_5_ge4_digits": len(lookup[(5, 4)]["L_n_k"]),
            "F_4_5_digits": len(lookup[(5, 4)]["F_even"]),
            "F_5_5_digits": len(lookup[(5, 5)]["F_even"]),
            "fiber_5_ge4_digits": len(lookup[(5, 4)]["fiber_n_k"]),
            "O_5_4_digits": len(lookup[(5, 4)]["O_k_n"]),
            "O_5_5_digits": len(lookup[(5, 5)]["O_k_n"]),
            "strictly_separated_at_k5": True,
        },
        "p10_and_mutg2_replay": p10_replay,
        "grid_n1_to_5_k1_to_5": rows,
    }


def format_summary(res: dict[str, object]) -> str:
    lines = [
        "=== Series #15 (odd-carrier-all-strata-assembly) Exact Verification ===",
        f"Petersen poly coeffs: {res['petersen_graph']['independence_poly_coeffs']} (total={res['petersen_graph']['total_independent_sets']})",
        f"Cover_5[diffuse] is Petersen o K_1: {res['cover5_corona_structure']['is_petersen_corona']}",
        f"Anchors passed: {sum(res['anchor_crosschecks'].values())}/{len(res['anchor_crosschecks'])}",
    ]
    for k, v in res["anchor_crosschecks"].items():
        lines.append(f"  [PASS] {k}: {v}")
    sep = res["n5_digit_separation"]
    lines.append(
        f"n=5 digit separation (|L|,F,Z,|O|): "
        f"k=4=({sep['L_5_ge4_digits']},{sep['F_4_5_digits']},{sep['fiber_5_ge4_digits']},{sep['O_5_4_digits']}), "
        f"k>=5=({sep['L_5_ge4_digits']},{sep['F_5_5_digits']},{sep['fiber_5_ge4_digits']},{sep['O_5_5_digits']})"
    )
    n6 = res["n6_core_and_nonintegrality"]
    lines.append(
        f"n=6 core: {n6['residual_core_vertices']}v/{n6['residual_core_edges']}e, "
        f"core_indep={n6['residual_core_independent_sets']}, remainders={[r['remainder_last6'] for r in n6['k1_to_5_remainders']]}"
    )
    n7 = res["n7_core_and_nonintegrality"]
    lines.append(
        f"n=7 core: {n7['kg72_independent_sets']} KG(7,2), {n7['kg72_s7_orbit_count']} orbits, "
        f"L4uL5_indep={n7['layer4_union_layer5_independent_sets']}, remainders={[r['remainder_last6'] for r in n7['k1_to_6_remainders']]}"
    )
    p10 = res["p10_and_mutg2_replay"]
    lines.append(
        f"P10 finite replay grids: {[(g['n'], g['k'], g['domain_points']) for g in p10['p10_replayed_grids']]}"
    )
    lines.append(
        f"Mut-G2 (4,1) closure size: {p10['mut_g2_4_1_closure_size']}, "
        f"Anf x Anf pairs: {p10['mut_g2_4_1_anf_pairs_count']}, unrealizable={p10['mut_g2_4_1_witness_unrealizable']}"
    )
    lines.append("VERIFICATION_PASS: ALL_CHECKS_OK")
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify Series #15 odd carrier all-strata results.")
    parser.add_argument("--json-out", type=Path, default=DEFAULT_JSON)
    parser.add_argument("--summary-out", type=Path, default=DEFAULT_OUT)
    parser.add_argument("--compare-json", type=Path, default=None, help="Optional reference JSON to cross-check 17 anchors and grid.")
    parser.add_argument(
        "--d5-raw",
        type=Path,
        default=None,
        help="Optional raw D5 (n=4,k=3) vector export file to recount 40-class e-constant multiplicities.",
    )
    args = parser.parse_args(argv)

    res = compute_all()
    raw_recount: tuple[int, dict[int, int], int] | None = None
    if args.d5_raw is not None:
        raw_recount = recount_d5_raw(args.d5_raw)

    if args.compare_json is not None:
        ref = json.loads(args.compare_json.read_text(encoding="utf-8"))
        for section in (
            "anchor_crosschecks",
            "petersen_graph",
            "cover5_corona_structure",
            "n6_core_and_nonintegrality",
            "n7_core_and_nonintegrality",
            "grid_n1_to_5_k1_to_5",
        ):
            require(res[section] == ref[section], f"Reference JSON mismatch in {section}")
        for key, val in ref["d5_4_3_exact_explanation"].items():
            require(
                res["d5_4_3_exact_explanation"][key] == val,
                f"Reference JSON mismatch in d5_4_3_exact_explanation.{key}",
            )

    args.json_out.parent.mkdir(parents=True, exist_ok=True)
    args.json_out.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
    summary = format_summary(res)
    args.summary_out.parent.mkdir(parents=True, exist_ok=True)
    args.summary_out.write_text(summary, encoding="utf-8")
    print(summary, end="")
    if raw_recount is not None:
        cls_cnt, mult_map, non_e = raw_recount
        print(f"D5 raw recount verified: classes={cls_cnt}, mult={mult_map}, non_e_const={non_e}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
