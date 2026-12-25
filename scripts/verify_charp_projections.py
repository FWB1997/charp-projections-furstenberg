#!/usr/bin/env python3
"""
Deterministic Numerical Dual-Litmus Verification Suite (Controls C1-C8)
for Projections and Furstenberg Sets in Positive Characteristic F_q((t)).

Every observable is computed directly on genuine truncated local rings
R_m = F_q[[t]]/(t^m) using exact finite-field / truncated power-series
arithmetic and exact 2D DFT over (R_m, +)^2. Zero hardcoded outputs.
"""

from __future__ import annotations

import itertools
import math
import sys
from typing import Dict, Iterable, List, Sequence, Set, Tuple

import numpy as np


# =============================================================================
# Exact Finite Field F_q and Truncated Power Series Ring R_m = F_q[[t]]/(t^m)
# =============================================================================

class FiniteField:
    """Exact finite field F_q supporting prime fields F_p and F_9 = F_3[a]/(a^2+1)."""

    def __init__(self, q: int) -> None:
        self.q = q
        self.add_tbl: List[List[int]] = [[0] * q for _ in range(q)]
        self.sub_tbl: List[List[int]] = [[0] * q for _ in range(q)]
        self.mul_tbl: List[List[int]] = [[0] * q for _ in range(q)]
        self.neg_tbl: List[int] = [0] * q
        self.inv_tbl: List[int] = [-1] * q

        if q in (2, 3, 5, 7, 11, 13):
            self.char = q
            self.deg = 1
            for a in range(q):
                self.neg_tbl[a] = (-a) % q
                if a != 0:
                    self.inv_tbl[a] = pow(a, q - 2, q)
                for b in range(q):
                    self.add_tbl[a][b] = (a + b) % q
                    self.sub_tbl[a][b] = (a - b) % q
                    self.mul_tbl[a][b] = (a * b) % q
        elif q == 9:
            # F_9 = F_3[alpha]/(alpha^2 + 1), element a + b*alpha <-> a + 3*b
            self.char = 3
            self.deg = 2
            for x in range(9):
                a, b = x % 3, x // 3
                self.neg_tbl[x] = ((-a) % 3) + 3 * ((-b) % 3)
                for y in range(9):
                    c, d = y % 3, y // 3
                    self.add_tbl[x][y] = ((a + c) % 3) + 3 * ((b + d) % 3)
                    self.sub_tbl[x][y] = ((a - c) % 3) + 3 * ((b - d) % 3)
                    # (a + b*alpha)(c + d*alpha) = (ac - bd) + (ad + bc)*alpha
                    re = (a * c - b * d) % 3
                    im = (a * d + b * c) % 3
                    self.mul_tbl[x][y] = re + 3 * im
            for x in range(1, 9):
                for y in range(1, 9):
                    if self.mul_tbl[x][y] == 1:
                        self.inv_tbl[x] = y
                        break
                assert self.inv_tbl[x] != -1
        else:
            raise ValueError(f"Unsupported field size q={q}")

        # Verify field axioms
        for x in range(1, q):
            assert self.mul_tbl[x][self.inv_tbl[x]] == 1
        for x in range(q):
            assert self.add_tbl[x][self.neg_tbl[x]] == 0


class TruncatedRing:
    """
    Exact ring R_m = F_q[[t]]/(t^m).
    Elements are tuples of length m of field elements in {0, ..., q-1}.
    """

    def __init__(self, q: int, m: int) -> None:
        self.F = FiniteField(q)
        self.q = q
        self.m = m
        self.zero: Tuple[int, ...] = (0,) * m
        self.one: Tuple[int, ...] = (1,) + (0,) * (m - 1) if m > 0 else ()
        self.t: Tuple[int, ...] = (0, 1) + (0,) * (m - 2) if m >= 2 else (0,) * m

    def elem(self, coeffs: Sequence[int]) -> Tuple[int, ...]:
        out = [0] * self.m
        for i in range(min(len(coeffs), self.m)):
            out[i] = coeffs[i]
        return tuple(out)

    def to_int(self, a: Tuple[int, ...]) -> int:
        idx = 0
        mult = 1
        q = self.q
        for c in a:
            idx += c * mult
            mult *= q
        return idx

    def from_int(self, idx: int) -> Tuple[int, ...]:
        out = [0] * self.m
        q = self.q
        v = idx
        for i in range(self.m):
            out[i] = v % q
            v //= q
        return tuple(out)

    def all_elements(self) -> List[Tuple[int, ...]]:
        return [self.from_int(i) for i in range(self.q ** self.m)]

    def add(self, a: Tuple[int, ...], b: Tuple[int, ...]) -> Tuple[int, ...]:
        add_t = self.F.add_tbl
        return tuple(add_t[a[i]][b[i]] for i in range(self.m))

    def neg(self, a: Tuple[int, ...]) -> Tuple[int, ...]:
        neg_t = self.F.neg_tbl
        return tuple(neg_t[a[i]] for i in range(self.m))

    def sub(self, a: Tuple[int, ...], b: Tuple[int, ...]) -> Tuple[int, ...]:
        sub_t = self.F.sub_tbl
        return tuple(sub_t[a[i]][b[i]] for i in range(self.m))

    def mul(self, a: Tuple[int, ...], b: Tuple[int, ...]) -> Tuple[int, ...]:
        m = self.m
        add_t = self.F.add_tbl
        mul_t = self.F.mul_tbl
        res = [0] * m
        for i in range(m):
            ai = a[i]
            if ai == 0:
                continue
            row = mul_t[ai]
            for j in range(m - i):
                bj = b[j]
                if bj != 0:
                    res[i + j] = add_t[res[i + j]][row[bj]]
        return tuple(res)

    def is_unit(self, a: Tuple[int, ...]) -> bool:
        return self.m > 0 and a[0] != 0

    def inv(self, a: Tuple[int, ...]) -> Tuple[int, ...]:
        if not self.is_unit(a):
            raise ZeroDivisionError("Element is not a unit in R_m")
        m = self.m
        add_t = self.F.add_tbl
        sub_t = self.F.sub_tbl
        mul_t = self.F.mul_tbl
        inv0 = self.F.inv_tbl[a[0]]
        res = [0] * m
        res[0] = inv0
        for k in range(1, m):
            s = 0
            for i in range(1, k + 1):
                ai = a[i]
                rk = res[k - i]
                if ai != 0 and rk != 0:
                    s = add_t[s][mul_t[ai][rk]]
            res[k] = mul_t[inv0][sub_t[0][s]]
        return tuple(res)

    def div(self, a: Tuple[int, ...], b: Tuple[int, ...]) -> Tuple[int, ...]:
        return self.mul(a, self.inv(b))

    def pow(self, a: Tuple[int, ...], e: int) -> Tuple[int, ...]:
        if e < 0:
            return self.pow(self.inv(a), -e)
        res = self.one
        base = a
        n = e
        while n > 0:
            if n & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            n >>= 1
        return res

    def val(self, a: Tuple[int, ...]) -> int:
        """Exact t-adic valuation in {0, 1, ..., m}, returning m for 0 mod t^m."""
        for i, c in enumerate(a):
            if c != 0:
                return i
        return self.m

    def shift(self, a: Tuple[int, ...], k: int) -> Tuple[int, ...]:
        """Multiply by t^k (for k >= 0)."""
        if k >= self.m:
            return self.zero
        return (0,) * k + a[: self.m - k]

    def mobius_standard(self, u: Tuple[int, ...], c_twist: int = 1) -> Tuple[int, ...]:
        """M(u) = u / (1 + c_twist * t * u)."""
        denom = self.add(self.one, self.mul(self.elem([0, c_twist]), u))
        return self.div(u, denom)

    def proj(self, y1: Tuple[int, ...], y2: Tuple[int, ...], x: Tuple[int, ...]) -> Tuple[int, ...]:
        """Linear projection pi_x(y1, y2) = y1 + x * y2."""
        return self.add(y1, self.mul(x, y2))


def monomial_subring(R: TruncatedRing, d: int, residue_subset: Sequence[int] | None = None) -> List[Tuple[int, ...]]:
    """Construct E[[t^d]]/(t^m) inside R_m = F_q[[t]]/(t^m)."""
    digits = list(range(R.q)) if residue_subset is None else list(residue_subset)
    active_positions = list(range(0, R.m, d))
    out: List[Tuple[int, ...]] = []
    for combo in itertools.product(digits, repeat=len(active_positions)):
        vec = [0] * R.m
        for pos, val in zip(active_positions, combo):
            vec[pos] = val
        out.append(tuple(vec))
    return out


def module_span(R: TruncatedRing, base_subring: Sequence[Tuple[int, ...]], shifts: Sequence[int]) -> List[Tuple[int, ...]]:
    """Construct direct sum_{k in shifts} t^k * base_subring in R_m."""
    seen: Set[Tuple[int, ...]] = set()
    curr: Set[Tuple[int, ...]] = {R.zero}
    for k in shifts:
        nxt: Set[Tuple[int, ...]] = set()
        shifted = [R.shift(b, k) for b in base_subring]
        for x in curr:
            for y in shifted:
                nxt.add(R.add(x, y))
        curr = nxt
    seen = curr
    return sorted(seen)


def build_dft_matrix(R: TruncatedRing) -> np.ndarray:
    """
    Build exact 1D DFT character matrix C[xi_idx, x_idx] = exp(-2*pi*i/p * res_{m-1}(x * xi))
    for prime field F_p[[t]]/(t^m).
    Under this pairing, (t^k R_m)^perp = t^{m-k} R_m identically.
    """
    assert R.F.deg == 1, "DFT character pairing implemented for prime fields F_p"
    p = R.q
    m = R.m
    N = p ** m
    elems = R.all_elements()
    C = np.empty((N, N), dtype=np.complex128)
    two_pi_over_p = -2.0 * math.pi / p
    for xi_idx, xi in enumerate(elems):
        for x_idx, x in enumerate(elems):
            # Coefficient of t^{m-1} in x * xi
            dot = 0
            for j in range(m):
                dot += x[j] * xi[m - 1 - j]
            dot %= p
            angle = two_pi_over_p * dot
            C[xi_idx, x_idx] = complex(math.cos(angle), math.sin(angle))
    # Verify exact unitarity C @ C^H == N * I
    err = np.max(np.abs(C @ C.conj().T - N * np.eye(N)))
    assert err < 1e-11, f"DFT matrix not unitary: err={err}"
    return C


# =============================================================================
# Control C1: Mobius Subfield Circle & Exact Odd-Valuation Escape
# =============================================================================

def run_c1() -> bool:
    print("=" * 78)
    print("C1 (Negative): Mobius Subfield Circle & Exact Odd-Valuation Escape")
    print("=" * 78)

    # Part 1: F_3[[t]]/(t^6)
    R6 = TruncatedRing(3, 6)
    O_F = monomial_subring(R6, d=2)
    X = [R6.mobius_standard(u) for u in O_F]
    assert len(set(X)) == len(X) == 27, "M(O_F) must have exact size 27"

    # L = [[1, 0], [t, 1]]^{-1} = [[1, 0], [-t, 1]]
    neg_t = R6.neg(R6.t)
    G = [(w1, R6.add(R6.mul(neg_t, w1), w2)) for w1 in O_F for w2 in O_F]
    G_set = set(G)
    assert len(G_set) == 729, f"Expected |G|=729, got {len(G_set)}"

    proj_sizes = []
    for x in X:
        img = {R6.proj(y1, y2, x) for (y1, y2) in G_set}
        proj_sizes.append(len(img))

    min_p, max_p = min(proj_sizes), max(proj_sizes)
    sqrt_G = int(round(math.sqrt(len(G_set))))
    assert min_p == max_p == 27 == sqrt_G, f"Expected all |pi_x(G)|=27, got [{min_p}, {max_p}]"
    print(f"  [Part 1] R = F_3[[t]]/(t^6): |O_F| = {len(O_F)}, |X| = {len(X)}, |G| = {len(G_set)}")
    print(f"           |pi_x(G)| across ALL {len(X)} directions x in M(O_F): min={min_p}, max={max_p} == |G|^(1/2)={sqrt_G}")

    # Part 2: Exact odd-valuation escape in F_2[[t]]/(t^8), F_3[[t]]/(t^8), F_5[[t]]/(t^8)
    val_results = []
    for p in (2, 3, 5):
        R8 = TruncatedRing(p, 8)
        u1 = R8.one
        u2 = R8.add(R8.one, R8.pow(R8.t, 2))
        u3 = R8.add(R8.one, R8.pow(R8.t, 4))
        u4 = R8.mul(u2, u3)

        m1 = R8.mobius_standard(u1)
        m2 = R8.mobius_standard(u2)
        m3 = R8.mobius_standard(u3)
        m4 = R8.mobius_standard(u4)

        ratio1 = R8.div(m1, m2)
        ratio2 = R8.div(m3, m4)
        diff = R8.sub(ratio1, ratio2)
        v = R8.val(diff)
        assert v == 7 and (v % 2 == 1), f"Char {p}: expected valuation 7, got {v}"
        val_results.append((p, v, diff[7]))
        print(f"  [Part 2] F_{p}[[t]]/(t^8): v_t(M(u1)/M(u2) - M(u3)/M(u4)) = {v} (odd, coeff t^7 = {diff[7]})")

    print("  -> C1 PASS")
    return True


# =============================================================================
# Control C2: Non-Monomial Separable Closed Subfield F_2[[t^2 + t^3]]
# =============================================================================

def run_c2() -> bool:
    print("=" * 78)
    print("C2 (Negative): Non-Monomial Separable Closed Subfield F_2[[t^2 + t^3]]")
    print("=" * 78)

    for m in (8, 10):
        Rm = TruncatedRing(2, m)
        s = Rm.add(Rm.pow(Rm.t, 2), Rm.pow(Rm.t, 3))

        # Generate subring algebraically as F_2-span of powers s^k (k = 0..m-1)
        powers = [Rm.pow(s, k) for k in range(m)]
        # Keep only nonzero powers
        nz_powers = [pw for pw in powers if pw != Rm.zero]
        R_sub: Set[Tuple[int, ...]] = {Rm.zero}
        for pw in nz_powers:
            R_sub = R_sub | {Rm.add(x, pw) for x in R_sub}

        # Independently verify exact additive & multiplicative closure
        for a in R_sub:
            for b in R_sub:
                assert Rm.add(a, b) in R_sub, "Additive closure failed"
                assert Rm.mul(a, b) in R_sub, "Multiplicative closure failed"

        expected_card = 2 ** ((m + 1) // 2)
        assert len(R_sub) == expected_card, f"m={m}: expected {expected_card}, got {len(R_sub)}"

        # Confirm strictly distinct from monomial F_2[[t^2]]/(t^m)
        monomial_sub = set(monomial_subring(Rm, d=2))
        assert R_sub != monomial_sub and (s in R_sub) and (s not in monomial_sub)

        if m == 8:
            G = [(y1, y2) for y1 in R_sub for y2 in R_sub]
            proj_sizes = [len({Rm.proj(y1, y2, x) for (y1, y2) in G}) for x in R_sub]
            assert min(proj_sizes) == max(proj_sizes) == len(R_sub) == 16
            print(
                f"  m={m:2d}: |R| = {len(R_sub)} == 2^ceil({m}/2)={expected_card}, "
                f"add/mul closed=True, non-monomial=True, "
                f"|pi_x(R x R)| = {min(proj_sizes)}..{max(proj_sizes)} == |G|^(1/2)=16 for all 16 x in R"
            )
        else:
            print(
                f"  m={m:2d}: |R| = {len(R_sub)} == 2^ceil({m}/2)={expected_card}, "
                f"add/mul closed=True, non-monomial=True"
            )

    print("  -> C2 PASS")
    return True


# =============================================================================
# Control C3: Truncated R_d-Module Progression Triples & ABC/Furstenberg Failure
# =============================================================================

def run_c3() -> bool:
    print("=" * 78)
    print("C3 (Negative): Truncated R_d-Module Progression Triples (ABC & Furstenberg)")
    print("=" * 78)

    R6 = TruncatedRing(2, 6)
    q_m = 2 ** 6  # 64
    R3 = monomial_subring(R6, d=3)  # size 4
    assert len(R3) == 4

    # Case (a): d=3, a1=1, b=2, a2=2 over F_2[[t]]/(t^6)
    M1 = module_span(R6, R3, [0])        # size 4  (s = beta = 1/3)
    S = module_span(R6, R3, [0, 1])      # size 16 (gamma = 2/3 > 1/2)
    M2 = module_span(R6, R3, [0, 1])     # size 16 (alpha = 2/3)
    units_S = [c for c in S if R6.is_unit(c)]
    assert len(M1) == 4 and len(S) == 16 and len(M2) == 16 and len(units_S) == 8

    abc_sizes = []
    for c in units_S:
        sumset = {R6.add(m2, R6.mul(c, m1)) for m2 in M2 for m1 in M1}
        abc_sizes.append(len(sumset))
    assert min(abc_sizes) == max(abc_sizes) == 16 == len(M2)

    # Projections pi_c(M2 x M1) = M2 + c M1 for all c in S
    proj_sizes_all = [len({R6.proj(m2, m1, c) for m2 in M2 for m1 in M1}) for c in S]
    assert min(proj_sizes_all) == max(proj_sizes_all) == 16 < 32

    # Furstenberg incidence check: E = M2 x M1, lines L = {(c, b0) in S x M2 : y1 + c*y2 = b0}
    E_a = {(m2, m1) for m2 in M2 for m1 in M1}
    L_a = [(c, b0) for c in S for b0 in M2]
    inc_a = [sum(1 for y2 in M1 if (R6.sub(b0, R6.mul(c, y2)), y2) in E_a) for (c, b0) in L_a]
    assert min(inc_a) == max(inc_a) == 4  # = (2^6)^(1/3)
    s_a = math.log(4, q_m)
    t_a = math.log(len(L_a), q_m)
    rw_bound_a = q_m ** ((3.0 * s_a + t_a) / 2.0)  # 2^7 = 128
    assert len(E_a) == 64 < round(rw_bound_a) == 128
    print(
        f"  [Case (a)] d=3, a1=1, b=2 (s={s_a:.4f}, alpha=2/3, beta=1/3, gamma=2/3, t={t_a:.4f}):\n"
        f"             |M2 + c M1| = {min(abc_sizes)}..{max(abc_sizes)} == |M2|=16 for all {len(units_S)} units c in S (zero ABC gain!)\n"
        f"             |pi_c(M2 x M1)| = {max(proj_sizes_all)} < 2^((5/6)*6)=32; "
        f"|E|=|M2 x M1|={len(E_a)} < Ren-Wang 2^((3s+t)/2*6)={int(round(rw_bound_a))} (|L|={len(L_a)}, |E cap l|={min(inc_a)})"
    )

    # Case (b): d=3, a1=2, b=1, a2=2 over F_2[[t]]/(t^6) (s = 2/3 > 1/2, t = 1)
    M_b = module_span(R6, R3, [0, 1])  # size 16
    S_b = R3                           # size 4
    E_b = {(y1, y2) for y1 in M_b for y2 in M_b}
    L_b = [(c, b0) for c in S_b for b0 in M_b]
    inc_b = [sum(1 for y2 in M_b if (R6.sub(b0, R6.mul(c, y2)), y2) in E_b) for (c, b0) in L_b]
    assert len(E_b) == 256 and len(L_b) == 64 and min(inc_b) == max(inc_b) == 16
    s_b = math.log(16, q_m)
    t_b = math.log(len(L_b), q_m)
    wolff_b = q_m ** (2.0 * s_b)
    assert abs(len(E_b) - wolff_b) < 1e-9
    print(
        f"  [Case (b)] d=3, a1=2, b=1 (s={s_b:.4f} > 1/2, t={t_b:.4f}):\n"
        f"             |L|=|R3 x M|={len(L_b)} (t=1), |E cap l|={min(inc_b)} (s=2/3) for all 64 lines,\n"
        f"             |E|=|M x M|={len(E_b)} == 2^(2s*6)={int(round(wolff_b))} (hits Wolff 2s EXACTLY!)"
    )

    print("  -> C3 PASS")
    return True


# =============================================================================
# Control C4: Linear Kneser Ceiling & Intermediate Subfield Deficit Audit
# =============================================================================

def run_c4() -> bool:
    print("=" * 78)
    print("C4 (Negative): Linear Kneser Ceiling & Intermediate Subfield Deficit Audit")
    print("=" * 78)

    R8 = TruncatedRing(2, 8)
    all_R8 = R8.all_elements()
    amb = len(all_R8)  # 256
    R4 = monomial_subring(R8, d=4)  # size 4, d=4
    H = monomial_subring(R8, d=2)   # size 16, [K:H]=2

    def audit_triple(name: str, M1: List[Tuple[int, ...]], S: List[Tuple[int, ...]], M2: List[Tuple[int, ...]], expected_stab: Set[Tuple[int, ...]]) -> None:
        M2_set = set(M2)
        # Verify S * M1 subset M2 and zero projection expansion
        for c in S:
            img = {R8.add(m2, R8.mul(c, m1)) for m2 in M2 for m1 in M1}
            assert len(img) == len(M2_set) and img == M2_set

        # Compute exact stabilizer Stab_{R8}(M2) = {x in R8 : x * M2 subset M2}
        stab = {x for x in all_R8 if all(R8.mul(x, y) in M2_set for y in M2)}
        assert stab == expected_stab, f"{name}: stabilizer mismatch (got size {len(stab)})"

        beta = math.log(len(M1), amb)
        gamma = math.log(len(S), amb)
        alpha = math.log(len(M2), amb)
        # Degree [K : Stab] = 1 / dim(Stab)
        deg_stab = round(1.0 / math.log(len(stab), amb))
        # Projection deficit below midpoint (dim(M1 x M2) + dim(S))/2 = (alpha + beta + gamma)/2
        deficit = 0.5 * (beta + gamma - alpha)
        kneser_ceiling = 1.0 / (2.0 * deg_stab)

        assert beta + gamma <= 1.0 + 1e-12
        assert deficit <= kneser_ceiling + 1e-12 and deficit <= 0.25 + 1e-12
        assert abs(deficit - kneser_ceiling) < 1e-12
        print(
            f"  [{name}]\n"
            f"    |M1|={len(M1):2d} (beta={beta:.4f}), |S|={len(S):2d} (gamma={gamma:.4f}), |M2|={len(M2):2d} (alpha={alpha:.4f})\n"
            f"    |Stab(M2)|={len(stab):2d} ([K:Stab]={deg_stab}), beta+gamma={beta+gamma:.4f} <= 1.0,\n"
            f"    deficit = (beta+gamma-alpha)/2 = {deficit:.4f} == 1/(2*[K:Stab])={kneser_ceiling:.4f} <= 1/4"
        )

    # Triple 1: intermediate subfield H = F_2[[t^2]]/(t^8)
    audit_triple("Intermediate H (M1=M2=S=H)", H, H, H, set(H))

    # Triple 2: genuine stabilizer-F triple (a1=2, b=2, a2=3) over R4 = F_2[[t^4]]/(t^8)
    M1_gen = module_span(R8, R4, [0, 1])
    S_gen = module_span(R8, R4, [0, 1])
    M2_gen = module_span(R8, R4, [0, 1, 2])
    audit_triple("Genuine Stab=R4 (a1=2,b=2,a2=3)", M1_gen, S_gen, M2_gen, set(R4))

    print("  -> C4 PASS")
    return True


# =============================================================================
# Control C5: Exact Finite-Ring High-Low Incidence Decomposition on R_m^2
# =============================================================================

def run_c5() -> bool:
    print("=" * 78)
    print("C5 (Pos/Neg): Exact Finite-Ring High-Low Incidence Decomposition on R_m^2")
    print("=" * 78)

    configs = [
        (2, 4, [1, 2, 3], 202601),
        (3, 3, [1, 2], 202602),
    ]

    for q, m, k_list, seed in configs:
        R = TruncatedRing(q, m)
        N = q ** m
        elems = R.all_elements()
        C = build_dft_matrix(R)
        rng = np.random.default_rng(seed)

        # Deterministic pseudo-random weighted point set w on R_m^2
        mask = rng.random((N, N)) < 0.35
        w = np.where(mask, rng.uniform(0.5, 3.0, size=(N, N)), 0.0)
        w_l2 = float(np.linalg.norm(w))

        # Deterministic pseudo-random set T of distinct lines y = a*x + b
        all_ab = [(a_i, b_i) for a_i in range(N) for b_i in range(N)]
        n_tubes = min(max(N * 2, 20), len(all_ab) // 3)
        chosen_idx = rng.choice(len(all_ab), size=n_tubes, replace=False)
        tubes = [all_ab[int(i)] for i in chosen_idx]

        # Build exact tube multiplicity function F(x, y) = sum_{T in tubes} 1_T(x, y)
        F = np.zeros((N, N), dtype=np.float64)
        for a_i, b_i in tubes:
            a = elems[a_i]
            b = elems[b_i]
            for x_i, x in enumerate(elems):
                y = R.add(R.mul(a, x), b)
                y_i = R.to_int(y)
                F[x_i, y_i] += 1.0

        # Exact incidence count I_w(P, T)
        I_direct = float(np.sum(w * F))

        # Exact 2D DFT: f_hat = C @ f @ C.T
        w_hat = C @ w @ C.T
        F_hat = C @ F @ C.T
        # Cross-check Plancherel total
        I_plancherel = float(np.real(np.sum(w_hat * np.conj(F_hat))) / (N * N))
        assert abs(I_direct - I_plancherel) < 1e-11

        vals = [R.val(e) for e in elems]
        print(f"  Ring (F_{q}[[t]]/(t^{m}))^2 (|R_m^2|={N*N}, |T|={len(tubes)}, ||w||_2={w_l2:.4f}, I_w={I_direct:.4f}):")

        for k in k_list:
            # Low frequencies: (t^k R_m)^2  <=>  v_t(xi1) >= k and v_t(xi2) >= k
            low_mask = np.zeros((N, N), dtype=bool)
            for i in range(N):
                if vals[i] >= k:
                    for j in range(N):
                        if vals[j] >= k:
                            low_mask[i, j] = True

            L_freq = float(np.real(np.sum(w_hat[low_mask] * np.conj(F_hat[low_mask]))) / (N * N))
            H_freq = float(np.real(np.sum(w_hat[~low_mask] * np.conj(F_hat[~low_mask]))) / (N * N))

            # Direct thickened incidence I_w(P, T^{q^k delta}):
            # (x, y) in T^{q^k delta} <=> v_t(y - a*x - b) >= m - k
            F_thick = np.zeros((N, N), dtype=np.float64)
            thick_thresh = m - k
            ideal_ball = [e for e in elems if R.val(e) >= thick_thresh]
            for a_i, b_i in tubes:
                a = elems[a_i]
                b = elems[b_i]
                for x_i, x in enumerate(elems):
                    y0 = R.add(R.mul(a, x), b)
                    for delta_y in ideal_ball:
                        y_i = R.to_int(R.add(y0, delta_y))
                        F_thick[x_i, y_i] += 1.0

            I_thick = float(np.sum(w * F_thick))
            L_expected = (q ** (-k)) * I_thick
            err_sum = abs(I_direct - (L_freq + H_freq))
            err_low = abs(L_freq - L_expected)
            H_bound = (q ** ((m + k - 1) / 2.0)) * math.sqrt(len(tubes)) * w_l2

            assert err_sum < 1e-11, f"I != L+H: err={err_sum}"
            assert err_low < 1e-11, f"L_freq != q^-k I_thick: err={err_low}"
            assert abs(H_freq) <= H_bound + 1e-11, f"|H_freq|={abs(H_freq)} > bound={H_bound}"
            print(
                f"    k={k}: L_freq={L_freq:10.4f}, q^(-k)*I_thick={L_expected:10.4f} (err={err_low:.2e}), "
                f"|H_freq|={abs(H_freq):9.4f} <= bound={H_bound:9.4f} (ratio={abs(H_freq)/H_bound:.3f})"
            )

    print("  -> C5 PASS")
    return True


# =============================================================================
# Control C6: Exact Finite-Ring Falconer-Mattila L^2 Parseval Projection Inequality
# =============================================================================

def run_c6() -> bool:
    print("=" * 78)
    print("C6 (Positive): Exact Finite-Ring Falconer-Mattila L^2 Parseval Inequality")
    print("=" * 78)

    configs = [
        (2, 4, 202603),
        (3, 3, 202604),
    ]

    for q, m, seed in configs:
        R = TruncatedRing(q, m)
        N = q ** m
        elems = R.all_elements()
        vals = [R.val(e) for e in elems]
        C = build_dft_matrix(R)
        rng = np.random.default_rng(seed)

        # Build a deterministic probability measure mu on R_m^2
        raw = rng.uniform(0.0, 1.0, size=(N, N)) * (rng.random((N, N)) < 0.4)
        mu = raw / np.sum(raw)
        mu_hat = C @ mu @ C.T
        mu_hat_sq = np.abs(mu_hat) ** 2

        # Test both full direction set X = R_m and genuine unit subset X_units = R_m^x
        X_full = list(range(N))
        X_sub = [i for i, e in enumerate(elems) if R.is_unit(e)]
        assert 0 < len(X_sub) < len(X_full)

        for label, X_idx in [("full X=R_m", X_full), ("unit subset X=R_m^x", X_sub)]:
            # 1. Direct projection counting: E_{theta in X} ||pi_theta mu||_2^2
            # pi_theta(x, y) = x + theta * y
            proj_l2_sum = 0.0
            for th_i in X_idx:
                th = elems[th_i]
                hist = np.zeros(N, dtype=np.float64)
                for x_i, x in enumerate(elems):
                    for y_i, y in enumerate(elems):
                        val_mu = mu[x_i, y_i]
                        if val_mu == 0.0:
                            continue
                        u = R.proj(x, y, th)
                        hist[R.to_int(u)] += val_mu
                proj_l2_sum += float(np.sum(hist * hist))
            E_direct = proj_l2_sum / len(X_idx)

            # 2. Exact Parseval shell sum:
            # (1/(q^m |X|)) * sum_{theta in X} sum_{eta in R_m} |mu_hat(eta, theta * eta)|^2
            # Grouped by valuation shell r = v_t(eta) in {0..m}
            shell_counts = np.zeros((N, N), dtype=np.int64)
            for th_i in X_idx:
                th = elems[th_i]
                for eta_i, eta in enumerate(elems):
                    xi2_i = R.to_int(R.mul(th, eta))
                    shell_counts[eta_i, xi2_i] += 1

            E_parseval = 0.0
            # r = m (zero frequency)
            E_parseval += float(shell_counts[0, 0] * mu_hat_sq[0, 0]) / (N * len(X_idx))
            # Shells r = 0..m-1
            for r in range(m):
                shell_sum_r = 0.0
                for xi1_i in range(N):
                    if vals[xi1_i] != r:
                        continue
                    for xi2_i in range(N):
                        cnt = shell_counts[xi1_i, xi2_i]
                        if cnt > 0:
                            shell_sum_r += cnt * float(mu_hat_sq[xi1_i, xi2_i])
                E_parseval += shell_sum_r / (N * len(X_idx))

            err_parseval = abs(E_direct - E_parseval)
            assert err_parseval < 1e-13, f"Parseval mismatch: err={err_parseval}"

            # 3. Exact Falconer-Mattila shell upper bound using M_X(r) = max_c |X cap (c + t^{m-r} R_m)|
            M_X = []
            for r in range(m):
                # Cosets of t^{m-r} R_m are determined by prefix of length m-r
                prefix_len = m - r
                buckets: Dict[Tuple[int, ...], int] = {}
                for th_i in X_idx:
                    key = elems[th_i][:prefix_len]
                    buckets[key] = buckets.get(key, 0) + 1
                M_X.append(max(buckets.values()))

            falconer_fourier_bound = (1.0 / N) * float(mu_hat_sq[0, 0])
            for r in range(m):
                # Sum |mu_hat(xi)|^2 over full shell min(v_t(xi1), v_t(xi2)) == r
                shell_energy_r = 0.0
                for xi1_i in range(N):
                    v1 = vals[xi1_i]
                    if v1 < r:
                        continue
                    for xi2_i in range(N):
                        v2 = vals[xi2_i]
                        if min(v1, v2) == r:
                            shell_energy_r += float(mu_hat_sq[xi1_i, xi2_i])
                falconer_fourier_bound += (M_X[r] / (N * len(X_idx))) * shell_energy_r

            assert E_direct <= falconer_fourier_bound + 1e-13

            # 4. Exact physical-space Falconer energy bound:
            # E_direct <= sum_z mu(z)^2 + sum_{z != w} mu(z) mu(w) * M_X(v_t(z-w)) / |X|
            # (For full X=R_m, M_X(j)/|X| = q^{j-m} = q^{-m} |z-w|_K^{-1}, i.e. exact q^{-m} I_1(mu))
            nz_pts = [(i, j, float(mu[i, j])) for i in range(N) for j in range(N) if mu[i, j] > 0.0]
            phys_bound = 0.0
            for (x1, y1, m1) in nz_pts:
                e_x1, e_y1 = elems[x1], elems[y1]
                for (x2, y2, m2) in nz_pts:
                    if x1 == x2 and y1 == y2:
                        phys_bound += m1 * m2
                    else:
                        v_diff = min(R.val(R.sub(e_x1, elems[x2])), R.val(R.sub(e_y1, elems[y2])))
                        phys_bound += m1 * m2 * (M_X[v_diff] / len(X_idx))

            assert E_direct <= phys_bound + 1e-13
            print(
                f"  (F_{q}[[t]]/(t^{m}))^2 [{label:22s}, |X|={len(X_idx):2d}]: "
                f"E_direct={E_direct:.8f}, E_parseval={E_parseval:.8f} (err={err_parseval:.2e}), "
                f"Falconer_Fourier={falconer_fourier_bound:.8f}, Falconer_Phys={phys_bound:.8f}"
            )

    print("  -> C6 PASS")
    return True


# =============================================================================
# Control C7: Local-Similitude Pruning Lemma with Exact Fix r_1 = ceil(L/2) + r_*
# =============================================================================

def run_c7() -> bool:
    print("=" * 78)
    print("C7 (Pos/Neg): Local-Similitude Pruning Lemma & Exact Fix r_1 = ceil(L/2) + r_*")
    print("=" * 78)

    # Part 1: Exact remainder boundary over F_5[[t]]/(t^10) with L=6, r_*=1
    # x1 = 0, x0 = t, x2 = 2*t, M(x) = (x - x1)/(x - x2).
    # Note M(x)/M(x0) = ((x - x1)/(x0 - x1)) / ((x - x2)/(x0 - x2)).
    # For x = x0 + h with v_t(h) > r_*, (x - x1)/(x0 - x1) = 1 + h/(x0 - x1) in F_5[[t]]/(t^10).
    R10 = TruncatedRing(5, 10)
    L_prec = 6
    r_star = 1

    # Represent exact Laurent division by t^{r_*} (shift down by r_* in R11 -> R10)
    R11 = TruncatedRing(5, 11)
    x1 = R11.zero
    x0 = R11.pow(R11.t, r_star)                  # t
    x2 = R11.elem([0, 2])                        # 2*t

    def div_by_t_rstar(poly_r11: Tuple[int, ...], r_s: int) -> Tuple[int, ...]:
        assert all(poly_r11[i] == 0 for i in range(r_s)), "Not divisible by t^{r_*}"
        return R10.elem(poly_r11[r_s:])

    # Unit parts of (x0 - x1) and (x0 - x2) after cancelling t^{r_*}
    d1_unit = div_by_t_rstar(R11.sub(x0, x1), r_star)  # 1
    d2_unit = div_by_t_rstar(R11.sub(x0, x2), r_star)  # -1 = 4 (mod 5)
    # lambda(x0) = (1/(x0 - x1) - 1/(x0 - x2)) = t^{-r_*} * lam_unit
    lam_unit = R10.sub(R10.inv(d1_unit), R10.inv(d2_unit))  # 1 - (-1) = 2

    for r1, label in [(3, "r1 = L/2 = 3 (sharpness catch)"), (4, "r1 = ceil(L/2) + r_* = 4 (fixed)")]:
        h_r11 = R11.pow(R11.t, r1)
        h_scaled = div_by_t_rstar(h_r11, r_star)  # h / t^{r_*} in R10

        # Exact M(x0 + h) / M(x0) = (1 + h/(x0 - x1)) / (1 + h/(x0 - x2))
        num = R10.add(R10.one, R10.div(h_scaled, d1_unit))
        den = R10.add(R10.one, R10.div(h_scaled, d2_unit))
        ratio_exact = R10.div(num, den)

        # Linear approximation 1 + lambda(x0) * h = 1 + lam_unit * (h / t^{r_*})
        lin_approx = R10.add(R10.one, R10.mul(lam_unit, h_scaled))
        R2_h = R10.sub(ratio_exact, lin_approx)
        v_rem = R10.val(R2_h)
        exact_mod_L = (v_rem >= L_prec)

        if r1 == 3:
            assert v_rem == 4 and not exact_mod_L
        else:
            assert v_rem == 6 and exact_mod_L
        print(
            f"  [Boundary] {label}: v_t(R_2(h)) = {v_rem} "
            f"(2*r1 - 2*r_* = {2*r1 - 2*r_star}), exact mod t^{L_prec}: {exact_mod_L}"
        )

    # Part 2A: Real pruning on C_D (D={0,1}) in F_5[[t]]/(t^8) vs T_{2, F_5, 1}(6)
    R8_5 = TruncatedRing(5, 8)
    C_D5 = [tuple(bits) for bits in itertools.product((0, 1), repeat=8)]  # 256 elements
    C_D5_mod6 = sorted({e[:6] for e in C_D5})  # 64 elements in R6_5
    R6_5 = TruncatedRing(5, 6)
    O_F5_6 = monomial_subring(R6_5, d=2)  # F_5[[t^2]]/(t^6), size 125

    # Exact max_{a in R6_5} |C_D5_mod6 cap (a + u * F_5[[t^2]]/(t^6))| over ALL 5^6 shifts a
    u_twists_5 = [
        ("u=1", R6_5.one),
        ("u=1+t", R6_5.elem([1, 1])),
        ("u=(1+t)^-2", R6_5.pow(R6_5.elem([1, 1]), -2)),
        ("u=1+2t", R6_5.elem([1, 2])),
    ]
    max_concrete_5 = 0
    twist_report_5 = []
    for uname, u in u_twists_5:
        u_inv = R6_5.inv(u)
        coset_counts: Dict[Tuple[int, ...], int] = {}
        for x in C_D5_mod6:
            y = R6_5.mul(u_inv, x)
            key = (y[1], y[3], y[5])  # quotient R6_5 / F_5[[t^2]]/(t^6)
            coset_counts[key] = coset_counts.get(key, 0) + 1
        cap = max(coset_counts.values())
        max_concrete_5 = max(max_concrete_5, cap)
        twist_report_5.append(f"{uname}:{cap}/{len(C_D5_mod6)}")

    # Exact universal upper bound over ALL T_{2, F_5, 1}(6) trees computed directly from D5={0,1}
    D5 = {0, 1}
    max_branch_even_5 = max(len(D5 & set(range(5))) for _ in range(1))
    max_branch_odd_5 = max(len(D5 & {c}) for c in range(5))
    universal_cap_5 = (max_branch_even_5 ** 3) * (max_branch_odd_5 ** 3)  # 8
    assert max_concrete_5 <= universal_cap_5 == 8
    print(
        f"  [Pruning F_5] C_{{0,1}} in F_5[[t]]/(t^8) (|C_D|={len(C_D5)}, dim={math.log(2,5):.4f} < 1/2) "
        f"vs T_{{2,F_5,1}}(6):"
    )
    print(
        f"                depth-6 capture <= {universal_cap_5}/{len(C_D5_mod6)} ({100*universal_cap_5/len(C_D5_mod6):.2f}%); "
        f"max over all 5^6 shifts a: {', '.join(twist_report_5)}"
    )

    # Part 2B: Real pruning on non-prime-field F_9[[t]]/(t^6) with D={0, 1, alpha} vs T_{1, F_3, 1}(6)
    # In F_9 = F_3[alpha]/(alpha^2+1), encoding is a + 3*b, so 0->0, 1->1, alpha->3, F_3={0,1,2}.
    R6_9 = TruncatedRing(9, 6)
    F9 = R6_9.F
    F3_sub = [0, 1, 2]
    D9 = [0, 1, 3]  # {0, 1, alpha}

    # Verify directly that NO affine F_3-coset a0 + u0*F_3 contains all 3 digits of D9
    max_coset_hit = 0
    for a0 in range(9):
        for u0 in range(1, 9):
            coset = {F9.add_tbl[a0][F9.mul_tbl[u0][c]] for c in F3_sub}
            hit = len(set(D9) & coset)
            if hit > max_coset_hit:
                max_coset_hit = hit
    assert max_coset_hit == 2, f"Expected max |D cap coset|=2, got {max_coset_hit}"

    C_D9 = [tuple(digits) for digits in itertools.product(D9, repeat=6)]  # 729 elements
    O_F3_6 = monomial_subring(R6_9, d=1, residue_subset=F3_sub)  # F_3[[t]]/(t^6), size 729
    assert len(O_F3_6) == 729

    u_twists_9 = [
        ("u=1", R6_9.one),
        ("u=alpha", R6_9.elem([3])),
        ("u=1+alpha*t", R6_9.elem([1, 3])),
        ("u=(1+alpha*t)^-2", R6_9.pow(R6_9.elem([1, 3]), -2)),
    ]
    universal_cap_9 = max_coset_hit ** 6  # 2^6 = 64
    twist_report_9 = []
    for uname, u in u_twists_9:
        u_inv = R6_9.inv(u)
        coset_counts_9: Dict[Tuple[int, ...], int] = {}
        for x in C_D9:
            y = R6_9.mul(u_inv, x)
            key = tuple(c // 3 for c in y)  # quotient R6_9 / F_3[[t]]/(t^6)
            coset_counts_9[key] = coset_counts_9.get(key, 0) + 1
        cap = max(coset_counts_9.values())
        assert cap <= universal_cap_9
        twist_report_9.append(f"{uname}:{cap}/{len(C_D9)}")
    print(
        f"  [Pruning F_9] C_{{0,1,alpha}} in F_9[[t]]/(t^6) (|C_D|={len(C_D9)}, dim={math.log(3,9):.4f}) "
        f"vs T_{{1,F_3,1}}(6):"
    )
    print(
        f"                max |D cap (a0+u0*F_3)| = {max_coset_hit} < 3 => depth-6 capture <= "
        f"{universal_cap_9}/{len(C_D9)} ({100*universal_cap_9/len(C_D9):.2f}%); max over all 9^6 shifts a: {', '.join(twist_report_9)}"
    )

    # Part 2C: Contrast with 100% local-similitude capture on Mobius circle M(F_5[[t^2]])
    # Work in R12_5 = F_5[[t]]/(t^12), ball B(x0, 5^{-6}) has 6 free digits (indices 6..11) -> L=6!
    R12_5 = TruncatedRing(5, 12)
    u0 = R12_5.one  # basepoint u0 = 1 in F_5[[t^2]]
    x0_mob = R12_5.mobius_standard(u0)
    # Local ball of M(F_5[[t^2]]) inside B(x0, 5^{-6}): u = 1 + t^6 * (c0 + c2*t^2 + c4*t^4)
    ball_u = [
        R12_5.add(u0, R12_5.elem([0, 0, 0, 0, 0, 0, c0, 0, c2, 0, c4, 0]))
        for c0, c2, c4 in itertools.product(range(5), repeat=3)
    ]  # 125 points
    ball_x = [R12_5.mobius_standard(u) for u in ball_u]
    # Local similitude inverse derivative at x0: lam_inv = (1 - t*x0)^{-2} = (1 + t*u0)^2
    # Check directly: M^{-1}(x) = x/(1 - t*x) => (M^{-1})'(x0) = (1 - t*x0)^{-2}
    lam_mob = R12_5.pow(R12_5.sub(R12_5.one, R12_5.mul(R12_5.t, x0_mob)), -2)
    captured = 0
    for x in ball_x:
        dx = R12_5.sub(x, x0_mob)
        assert R12_5.val(dx) >= 6
        lin_u = R12_5.mul(lam_mob, dx)
        # Check if lin_u lies in F_5[[t^2]]/(t^12) (all odd digits == 0!)
        if all(lin_u[j] == 0 for j in range(1, 12, 2)):
            captured += 1
    assert captured == len(ball_x) == 125
    print(
        f"  [Positive Mobius] M(F_5[[t^2]]) in B(M(1), 5^-6) mod t^12 (depth 6 inside ball): "
        f"captured {captured}/{len(ball_x)} (100.00%) by local-similitude twisted tree T_{{2,F_5,1}}(6)!"
    )

    print("  -> C7 PASS")
    return True


# =============================================================================
# Control C8: Sub-1/2 Bourgain Projection Gain on C_D vs Mobius Subfield Circle
# =============================================================================

def run_c8() -> bool:
    print("=" * 78)
    print("C8 (Pos vs Neg): Sub-1/2 Bourgain Projection Gain on C_D vs Mobius Circle")
    print("=" * 78)

    R4 = TruncatedRing(5, 4)  # |R4| = 625, |R4^2| = 390625
    O_F = monomial_subring(R4, d=2)  # F_5[[t^2]]/(t^4), size 25
    assert len(O_F) == 25

    # Straight product G0 = O_F x O_F and Mobius-sheared product GL = L(O_F x O_F), |G|=625, |G|^{1/2}=25
    neg_t = R4.neg(R4.t)
    G0 = [(w1, w2) for w1 in O_F for w2 in O_F]
    GL = [(w1, R4.add(R4.mul(neg_t, w1), w2)) for w1 in O_F for w2 in O_F]
    assert len(set(G0)) == len(set(GL)) == 625

    X_mob = [R4.mobius_standard(u) for u in O_F]             # size 25, dim = 1/2
    X_sub = list(O_F)                                        # size 25, dim = 1/2
    X_cantor = [tuple(bits) for bits in itertools.product((0, 1), repeat=4)]  # size 16, dim = log_5(2) = 0.4307 < 1/2

    def proj_hist(G: List[Tuple[Tuple[int, ...], Tuple[int, ...]]], X: List[Tuple[int, ...]]) -> Tuple[List[int], Dict[int, int]]:
        sizes = [len({R4.proj(y1, y2, x) for (y1, y2) in G}) for x in X]
        dist: Dict[int, int] = {}
        for s in sizes:
            dist[s] = dist.get(s, 0) + 1
        return sizes, dict(sorted(dist.items()))

    sizes_mob_GL, dist_mob_GL = proj_hist(GL, X_mob)
    sizes_can_GL, dist_can_GL = proj_hist(GL, X_cantor)
    sizes_sub_G0, dist_sub_G0 = proj_hist(G0, X_sub)
    sizes_can_G0, dist_can_G0 = proj_hist(G0, X_cantor)

    # Assertions: 0% expansion on subfield/Mobius circles, strong expansion on sub-1/2 Cantor set
    assert min(sizes_mob_GL) == max(sizes_mob_GL) == 25
    assert min(sizes_sub_G0) == max(sizes_sub_G0) == 25
    exp_can_GL = sum(1 for s in sizes_can_GL if s > 25)
    exp_can_G0 = sum(1 for s in sizes_can_G0 if s > 25)
    assert exp_can_GL >= 12 and max(sizes_can_GL) == 625
    assert exp_can_G0 >= 12 and max(sizes_can_G0) == 625

    print(f"  Ambient R_4 = F_5[[t]]/(t^4) (|R_4|=625, |R_4^2|=390625), |G|=625 (sigma=1, |G|^(1/2)=25):")
    print(
        f"  [G_L = L(O_F x O_F)]"
    )
    print(
        f"    (a) X_mob = M(O_F) (|X|=25, dim=0.5000): dist={dist_mob_GL}, "
        f"expanding={sum(s>25 for s in sizes_mob_GL)}/25 (0.0%), mean={sum(sizes_mob_GL)/25:.1f}"
    )
    print(
        f"    (b) X_cantor = C_{{0,1}} (|X|=16, dim={math.log(2,5):.4f} < 1/2): dist={dist_can_GL}, "
        f"expanding={exp_can_GL}/16 ({100*exp_can_GL/16:.1f}%), mean={sum(sizes_can_GL)/16:.1f}"
    )
    print(
        f"  [G_0 = O_F x O_F]"
    )
    print(
        f"    (a') X_sub = O_F (|X|=25, dim=0.5000):   dist={dist_sub_G0}, "
        f"expanding={sum(s>25 for s in sizes_sub_G0)}/25 (0.0%), mean={sum(sizes_sub_G0)/25:.1f}"
    )
    print(
        f"    (b') X_cantor = C_{{0,1}} (|X|=16, dim={math.log(2,5):.4f} < 1/2): dist={dist_can_G0}, "
        f"expanding={exp_can_G0}/16 ({100*exp_can_G0/16:.1f}%), mean={sum(sizes_can_G0)/16:.1f}"
    )

    print("  -> C8 PASS")
    return True


def main() -> int:
    print("==============================================================================")
    print("Deterministic Numerical Dual-Litmus Suite: Projections & Furstenberg in F_q((t))")
    print("==============================================================================")
    controls = [
        ("C1", run_c1),
        ("C2", run_c2),
        ("C3", run_c3),
        ("C4", run_c4),
        ("C5", run_c5),
        ("C6", run_c6),
        ("C7", run_c7),
        ("C8", run_c8),
    ]
    passed = 0
    for name, fn in controls:
        ok = fn()
        if not ok:
            print(f"FAILED: {name}")
            return 1
        passed += 1

    print("=" * 78)
    print(f"SUMMARY: {passed}/{len(controls)} CONTROLS PASSED (ALL EXACT ARITHMETIC & 2D DFT CHECKS OK)")
    print("=" * 78)
    return 0


if __name__ == "__main__":
    sys.exit(main())
