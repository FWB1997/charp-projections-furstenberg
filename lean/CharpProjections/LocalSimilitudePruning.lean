module

public import CharpSumProduct.SubHalfTreeBridge

/-!
# Local Similitude Mod `t^L` and Regular-Branching Projective Tree Pruning

This module formalizes Theorem 1.6(a)–(b) on `TruncPoly F m`, incorporating all three
technical refinements:

1. **Section 1 — Valuation, Shifted Divisibility, and Pole/Zero-Truncated Cross-Ratio Trees**:
   - `polyVal`: exact `t`-adic valuation on `TruncPoly F m` (taking values in `{0, …, m}`).
   - `tPow`, `shiftDiv`, `polyUnit`, and `exists_tPow_mul_unit`: exact shifted unit decomposition
     `x = t^{v(x)} * u` with `u` unique modulo `t^{m - v(x)}`.
   - `sepDomain`: pole/zero-separated domain `S_sep(x₁, x₂, r_*)` where both `polyVal (x - x₁) ≤ r_*`
     and `polyVal (x₂ - x) ≤ r_*`.
   - `mobiusUnit` and `isProjCrossRatioTree`: shell-normalized Möbius unit map in
     `(TruncPoly F (m - r_*))ˣ` and the projective cross-ratio twisted tree predicate
     `P_{d, E, γ}(L; x₁, x₂, r_*)`.

2. **Section 2 — Exact Algebraic Local-Similitude Theorem Mod `t^L`**:
   - `mobius_local_similitude_mod_tL`: with `r₁ := (L + 1) / 2 + r_*` (so `2 * r₁ - 2 * r_* ≥ L`)
     and `L + 2 * r_* ≤ m`, for any `x` with `polyVal (x - x₀) ≥ r₁`, the cross-ratio unit
     `CR(x, x₀) = M_unit(x) * M_unit(x₀)⁻¹` satisfies the exact polynomial identity in
     `TruncPoly F L`:
     `truncMap hL (CR(x, x₀)).val = 1 + λ₀ * shiftDiv (x - x₀)`.
   - `mobius_local_similitude_tPow_mod_tL`: explicit `t^{r₁ - v_a - v_b}` polynomial form when
     `2 * r_* ≤ L`.
   - `mobius_local_similitude_diff_mod_tL` and `mobius_local_similitude_lead_coeff`:
     pairwise difference linearization and leading-coefficient transfer inside `r₁`-balls.

3. **Section 3 — Unconditional Local-Similitude Pruning for Regular-Branching `C_D`**:
   - `cantorFinset` and `cantorFinset_card`: `|C_D(m)| = |D|^m`.
   - `notInProperAffineSubfield`: affine-coset non-containment for `D ⊆ F` over an arbitrary
     finite field `F`.
   - `cantor_proj_tree_ball_bound_of_two_le_d` and `cantor_proj_tree_ball_bound_of_proper_subfield`:
     per-ball branching pruning in both admissible cases (`2 ≤ d` and `d = 1 ∧ E ≠ ⊤`).
   - `cantor_strong_proj_tree_pruning` and `cantor_digit_set_strong_proj_tree_avoidance`:
     unified explicit exponential pruning bound
     `|S| ≤ ((|D| - 1) / |D|)^((W - 1) / 2) * |C_D(m)|` for `W := L - r₁ - 2 * r_*`.
-/

@[expose] public section

open scoped BigOperators
open Finset CharpSumProduct

namespace CharpProjections

/-! ## Section 1: Valuation, Shifted Divisibility, and Projective Cross-Ratio Trees -/

section ValuationAndDivisibility

variable {F : Type*} {m : ℕ}

/-- Exact `t`-adic valuation on `TruncPoly F m`: the least `j < m` with `x.coeff j ≠ 0`,
or `m` if `x = 0`. -/
noncomputable def polyVal [Zero F] (x : TruncPoly F m) : ℕ :=
  letI := Classical.decEq F
  if h : ∃ n : ℕ, ∃ hn : n < m, x.coeff ⟨n, hn⟩ ≠ 0 then Nat.find h else m

lemma polyVal_le [Zero F] (x : TruncPoly F m) : polyVal x ≤ m := by
  classical
  unfold polyVal
  split_ifs with h
  · exact le_of_lt (Nat.find_spec h).1
  · exact le_rfl

lemma coeff_eq_zero_of_lt_polyVal [Zero F] {x : TruncPoly F m} {j : Fin m}
    (hj : j.1 < polyVal x) : x.coeff j = 0 := by
  classical
  unfold polyVal at hj
  split_ifs at hj with h
  · have hmin := Nat.find_min h hj
    by_contra hne
    exact hmin ⟨j.2, hne⟩
  · by_contra hne
    exact h ⟨j.1, j.2, hne⟩

lemma coeff_polyVal_ne_zero [Zero F] {x : TruncPoly F m} (hx : polyVal x < m) :
    x.coeff ⟨polyVal x, hx⟩ ≠ 0 := by
  classical
  have h : ∃ n : ℕ, ∃ hn : n < m, x.coeff ⟨n, hn⟩ ≠ 0 := by
    by_contra hno
    unfold polyVal at hx
    simp [hno] at hx
  have hval : polyVal x = Nat.find h := by
    unfold polyVal
    simp [h]
  have hspec := (Nat.find_spec h).2
  have hfin : (⟨polyVal x, hx⟩ : Fin m) = ⟨Nat.find h, (Nat.find_spec h).1⟩ := Fin.ext hval
  rw [hfin]
  exact hspec

lemma polyVal_eq_m_iff [Zero F] (x : TruncPoly F m) : polyVal x = m ↔ x = 0 := by
  constructor
  · intro h
    ext j
    exact coeff_eq_zero_of_lt_polyVal (by omega : j.1 < polyVal x)
  · rintro rfl
    classical
    unfold polyVal
    simp

@[simp] lemma polyVal_zero [Zero F] : polyVal (0 : TruncPoly F m) = m :=
  (polyVal_eq_m_iff (0 : TruncPoly F m)).mpr rfl

lemma le_polyVal_iff [Zero F] {x : TruncPoly F m} {r : ℕ} (hr : r ≤ m) :
    r ≤ polyVal x ↔ ∀ j : Fin m, j.1 < r → x.coeff j = 0 := by
  constructor
  · intro hle j hj
    exact coeff_eq_zero_of_lt_polyVal (lt_of_lt_of_le hj hle)
  · intro hall
    by_contra hlt
    have hv_lt : polyVal x < r := not_le.mp hlt
    have hv_m : polyVal x < m := lt_of_lt_of_le hv_lt hr
    exact coeff_polyVal_ne_zero hv_m (hall ⟨polyVal x, hv_m⟩ hv_lt)

lemma polyVal_eq_iff [Zero F] {x : TruncPoly F m} {r : ℕ} (hr : r < m) :
    polyVal x = r ↔ (∀ j : Fin m, j.1 < r → x.coeff j = 0) ∧ x.coeff ⟨r, hr⟩ ≠ 0 := by
  constructor
  · rintro rfl
    exact ⟨fun j hj => coeff_eq_zero_of_lt_polyVal hj, coeff_polyVal_ne_zero hr⟩
  · rintro ⟨hzero, hne⟩
    have hle1 : r ≤ polyVal x := (le_polyVal_iff (le_of_lt hr)).mpr hzero
    have hle2 : polyVal x ≤ r := by
      by_contra hgt
      have hlt : r < polyVal x := not_le.mp hgt
      exact hne (coeff_eq_zero_of_lt_polyVal (j := ⟨r, hr⟩) hlt)
    omega

lemma polyVal_one [Field F] (hm : 0 < m) : polyVal (1 : TruncPoly F m) = 0 := by
  rw [polyVal_eq_iff hm]
  refine ⟨fun j hj => by omega, ?_⟩
  simp

lemma polyVal_neg [AddGroup F] (x : TruncPoly F m) : polyVal (-x) = polyVal x := by
  have h1 : polyVal x ≤ polyVal (-x) :=
    (le_polyVal_iff (polyVal_le x)).mpr fun j hj => by
      simp [coeff_eq_zero_of_lt_polyVal hj]
  have h2 : polyVal (-x) ≤ polyVal x :=
    (le_polyVal_iff (polyVal_le (-x))).mpr fun j hj => by
      have h0 : (-x).coeff j = 0 := coeff_eq_zero_of_lt_polyVal hj
      simpa using h0
  omega

lemma polyVal_sub_comm [CommRing F] (x y : TruncPoly F m) :
    polyVal (x - y) = polyVal (y - x) := by
  rw [← neg_sub x y, polyVal_neg]

/-- Ultrametric triangle inequality for `polyVal` on `TruncPoly F m`. -/
lemma min_le_polyVal_add [CommRing F] (x y : TruncPoly F m) :
    min (polyVal x) (polyVal y) ≤ polyVal (x + y) := by
  have hle : min (polyVal x) (polyVal y) ≤ m := le_trans (min_le_left _ _) (polyVal_le x)
  rw [le_polyVal_iff hle]
  intro j hj
  rw [TruncPoly.add_coeff,
    coeff_eq_zero_of_lt_polyVal (lt_of_lt_of_le hj (min_le_left _ _)),
    coeff_eq_zero_of_lt_polyVal (lt_of_lt_of_le hj (min_le_right _ _)), add_zero]

lemma min_le_polyVal_sub [CommRing F] (x y : TruncPoly F m) :
    min (polyVal x) (polyVal y) ≤ polyVal (x - y) := by
  rw [sub_eq_add_neg, ← polyVal_neg y]
  exact min_le_polyVal_add x (-y)

lemma polyVal_add_eq_left_of_lt [CommRing F] {x y : TruncPoly F m}
    (h : polyVal x < polyVal y) : polyVal (x + y) = polyVal x := by
  have hxm : polyVal x < m := lt_of_lt_of_le h (polyVal_le y)
  rw [polyVal_eq_iff hxm]
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [TruncPoly.add_coeff, coeff_eq_zero_of_lt_polyVal hj,
      coeff_eq_zero_of_lt_polyVal (lt_trans hj h), add_zero]
  · rw [TruncPoly.add_coeff, coeff_eq_zero_of_lt_polyVal (j := ⟨polyVal x, hxm⟩) h, add_zero]
    exact coeff_polyVal_ne_zero hxm

lemma polyVal_sub_eq_left_of_lt [CommRing F] {x y : TruncPoly F m}
    (h : polyVal x < polyVal y) : polyVal (x - y) = polyVal x := by
  rw [sub_eq_add_neg]
  exact polyVal_add_eq_left_of_lt (by rwa [polyVal_neg])

lemma polyVal_add_eq_right_of_lt [CommRing F] {x y : TruncPoly F m}
    (h : polyVal y < polyVal x) : polyVal (x + y) = polyVal y := by
  rw [add_comm]
  exact polyVal_add_eq_left_of_lt h

lemma le_polyVal_mul [CommRing F] {x y : TruncPoly F m} {r s : ℕ}
    (hx : r ≤ polyVal x) (hy : s ≤ polyVal y) :
    min m (r + s) ≤ polyVal (x * y) := by
  rw [le_polyVal_iff (min_le_left _ _)]
  intro j hj
  have hj_rs : j.1 < r + s := lt_of_lt_of_le hj (min_le_right _ _)
  exact coeff_mul_eq_zero_of_lower_zero
    (fun i hi => coeff_eq_zero_of_lt_polyVal (lt_of_lt_of_le hi hx))
    (fun l hl => coeff_eq_zero_of_lt_polyVal (lt_of_lt_of_le hl hy)) j hj_rs

lemma polyVal_mul_eq_add [Field F] {x y : TruncPoly F m}
    (h : polyVal x + polyVal y < m) : polyVal (x * y) = polyVal x + polyVal y := by
  rw [polyVal_eq_iff h]
  refine ⟨fun j hj => ?_, ?_⟩
  · exact coeff_mul_eq_zero_of_lower_zero
      (fun i hi => coeff_eq_zero_of_lt_polyVal hi)
      (fun l hl => coeff_eq_zero_of_lt_polyVal hl) j hj
  · have hxm : polyVal x < m := by omega
    have hym : polyVal y < m := by omega
    rw [coeff_mul_lead_of_lower_zero (s := ⟨polyVal x, hxm⟩) (k := ⟨polyVal y, hym⟩)
      (fun i hi => coeff_eq_zero_of_lt_polyVal hi)
      (fun l hl => coeff_eq_zero_of_lt_polyVal hl) h]
    exact mul_ne_zero (coeff_polyVal_ne_zero hxm) (coeff_polyVal_ne_zero hym)

/-- The monomial `t^r` in `TruncPoly F m` (zero if `r ≥ m`). -/
def tPow [Zero F] [One F] (r : ℕ) : TruncPoly F m :=
  ⟨fun j => if j.1 = r then 1 else 0⟩

@[simp] lemma tPow_coeff [Zero F] [One F] (r : ℕ) (j : Fin m) :
    (tPow (m := m) r : TruncPoly F m).coeff j = if j.1 = r then 1 else 0 := rfl

lemma tPow_mul_coeff [CommRing F] (r : ℕ) (x : TruncPoly F m) (k : Fin m) :
    (tPow r * x).coeff k = if h : r ≤ k.1 then x.coeff ⟨k.1 - r, by omega⟩ else 0 := by
  rw [TruncPoly.mul_coeff]
  by_cases hrk : r ≤ k.1
  · have hrm : r < m := lt_of_le_of_lt hrk k.2
    let i₀ : Fin m := ⟨r, hrm⟩
    let j₀ : Fin m := ⟨k.1 - r, by omega⟩
    simp only [hrk, ↓reduceDIte]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · have hsum : i₀.1 + j₀.1 = k.1 := by dsimp [i₀, j₀]; omega
        simp [i₀, j₀, hsum]
      · intro j _ hne
        have hsum : i₀.1 + j.1 ≠ k.1 := by
          intro h
          apply hne
          apply Fin.ext
          dsimp [i₀, j₀] at h ⊢
          omega
        simp [hsum]
      · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
    · intro i _ hne
      refine Finset.sum_eq_zero fun j _ => ?_
      have hir : i.1 ≠ r := fun h => hne (Fin.ext h)
      simp [hir]
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  · simp only [hrk, ↓reduceDIte]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hsum
    · have hir : i.1 ≠ r := by omega
      simp [hir]
    · rfl

/-- Shift-down map `TruncPoly F m → TruncPoly F k` extracting coefficients `j ↦ x.coeff (r + j)`
when `r + k ≤ m`. On elements divisible by `t^r`, this is exact division by `t^r` truncated
to length `k`. -/
def shiftDiv {r k : ℕ} (hrk : r + k ≤ m) (x : TruncPoly F m) : TruncPoly F k :=
  ⟨fun j => x.coeff ⟨r + j.1, by omega⟩⟩

@[simp] lemma shiftDiv_coeff {r k : ℕ} (hrk : r + k ≤ m) (x : TruncPoly F m) (j : Fin k) :
    (shiftDiv hrk x).coeff j = x.coeff ⟨r + j.1, by omega⟩ := rfl

lemma shiftDiv_add [Add F] {r k : ℕ} (hrk : r + k ≤ m) (x y : TruncPoly F m) :
    shiftDiv hrk (x + y) = shiftDiv hrk x + shiftDiv hrk y := by
  ext j; rfl

lemma shiftDiv_sub [Sub F] {r k : ℕ} (hrk : r + k ≤ m) (x y : TruncPoly F m) :
    shiftDiv hrk (x - y) = shiftDiv hrk x - shiftDiv hrk y := by
  ext j; rfl

lemma shiftDiv_neg [Neg F] {r k : ℕ} (hrk : r + k ≤ m) (x : TruncPoly F m) :
    shiftDiv hrk (-x) = -shiftDiv hrk x := by
  ext j; rfl

lemma shiftDiv_zero [Zero F] {r k : ℕ} (hrk : r + k ≤ m) :
    shiftDiv hrk (0 : TruncPoly F m) = 0 := by
  ext j; rfl

lemma truncMap_shiftDiv {r k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hrk₂ : r + k₂ ≤ m) (x : TruncPoly F m) :
    truncMap hk (shiftDiv hrk₂ x) = shiftDiv (by omega : r + k₁ ≤ m) x := by
  ext j; rfl

lemma shiftDiv_zero_eq_truncMap {k : ℕ} (hk : k ≤ m) (x : TruncPoly F m) :
    shiftDiv (r := 0) (k := k) (by omega) x = truncMap hk x := by
  ext j
  simp [shiftDiv, truncMap]

/-- Exact multiplicativity of shifted division: if `r₁ ≤ polyVal a`, `r₂ ≤ polyVal b`, and
`r₁ + r₂ + k ≤ m`, then `shiftDiv (r₁ + r₂) (a * b) = shiftDiv r₁ a * shiftDiv r₂ b`. -/
lemma shiftDiv_mul_shiftDiv [CommRing F] {r₁ r₂ k : ℕ}
    (h : r₁ + r₂ + k ≤ m) {a b : TruncPoly F m}
    (ha : r₁ ≤ polyVal a) (hb : r₂ ≤ polyVal b) :
    shiftDiv h (a * b) =
      shiftDiv (by omega : r₁ + k ≤ m) a * shiftDiv (by omega : r₂ + k ≤ m) b := by
  ext l
  simp only [shiftDiv_coeff, TruncPoly.mul_coeff]
  have hinner :
      ∀ i : Fin m,
        (∑ j : Fin m, if i.1 + j.1 = r₁ + r₂ + l.1 then a.coeff i * b.coeff j else 0) =
          if r₁ ≤ i.1 ∧ i.1 - r₁ < k then
            ∑ j' : Fin k,
              if (i.1 - r₁) + j'.1 = l.1 then
                a.coeff i * b.coeff ⟨r₂ + j'.1, by omega⟩
              else 0
          else 0 := by
    intro i
    split_ifs with hi
    · have hfilt :
          (∑ j : Fin m, if i.1 + j.1 = r₁ + r₂ + l.1 then a.coeff i * b.coeff j else 0) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin m => r₂ ≤ j.1 ∧ j.1 - r₂ < k),
              if i.1 + j.1 = r₁ + r₂ + l.1 then a.coeff i * b.coeff j else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : r₂ ≤ j.1 ∧ j.1 - r₂ < k
        · simp [hj]
        · simp only [hj, ↓reduceIte]
          split_ifs with hsum
          · have hjr₂ : j.1 < r₂ := by omega
            rw [coeff_eq_zero_of_lt_polyVal (lt_of_lt_of_le hjr₂ hb), mul_zero]
          · rfl
      rw [hfilt]
      refine Finset.sum_bij (fun j hj => ⟨j.1 - r₂, (Finset.mem_filter.mp hj).2.2⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 := (Finset.mem_filter.mp hj₁).2.1
        have h2 := (Finset.mem_filter.mp hj₂).2.1
        have hv : j₁.1 - r₂ = j₂.1 - r₂ := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro j' _
        refine ⟨⟨r₂ + j'.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right r₂ j'.1,
            by dsimp only; omega⟩, ?_⟩
        ext
        simp
      · intro j hj
        have hjr₂ : r₂ ≤ j.1 := (Finset.mem_filter.mp hj).2.1
        have hiff : i.1 + j.1 = r₁ + r₂ + l.1 ↔ (i.1 - r₁) + (j.1 - r₂) = l.1 := by omega
        have hfin : (⟨r₂ + (j.1 - r₂), by omega⟩ : Fin m) = j :=
          Fin.ext (by dsimp only; omega)
        simp only [hiff, hfin]
    · refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hsum
      · by_cases hir₁ : i.1 < r₁
        · rw [coeff_eq_zero_of_lt_polyVal (lt_of_lt_of_le hir₁ ha), zero_mul]
        · have hjr₂ : j.1 < r₂ := by omega
          rw [coeff_eq_zero_of_lt_polyVal (lt_of_lt_of_le hjr₂ hb), mul_zero]
      · rfl
  trans ∑ i : Fin m,
        if r₁ ≤ i.1 ∧ i.1 - r₁ < k then
          ∑ j' : Fin k,
            if (i.1 - r₁) + j'.1 = l.1 then
              a.coeff i * b.coeff ⟨r₂ + j'.1, by omega⟩
            else 0
        else 0
  · exact Finset.sum_congr rfl fun i _ => hinner i
  · rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun i hi => ⟨i.1 - r₁, (Finset.mem_filter.mp hi).2.2⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := (Finset.mem_filter.mp hi₁).2.1
      have h2 := (Finset.mem_filter.mp hi₂).2.1
      have hv : i₁.1 - r₁ = i₂.1 - r₁ := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro i' _
      refine ⟨⟨r₁ + i'.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right r₁ i'.1,
          by dsimp only; omega⟩, ?_⟩
      ext
      simp
    · intro i hi
      have hir₁ : r₁ ≤ i.1 := (Finset.mem_filter.mp hi).2.1
      have hfin : (⟨r₁ + (i.1 - r₁), by omega⟩ : Fin m) = i :=
        Fin.ext (by dsimp only; omega)
      simp only [hfin]

/-- Exact unit factor of `x : TruncPoly F m` in `(TruncPoly F k)ˣ` when `polyVal x + k ≤ m`
and `0 < k`, satisfying `(polyUnit hk x hx).val = shiftDiv hx x`. -/
noncomputable def polyUnit [Field F] [Fintype F] {k : ℕ}
    (hk : 0 < k) (x : TruncPoly F m) (hx : polyVal x + k ≤ m) : (TruncPoly F k)ˣ :=
  (isUnit_of_coeff_zero_ne_zero hk
    (show (shiftDiv hx x).coeff ⟨0, hk⟩ ≠ 0 by
      simpa [shiftDiv] using coeff_polyVal_ne_zero (by omega : polyVal x < m))).unit

@[simp] lemma polyUnit_val [Field F] [Fintype F] {k : ℕ}
    (hk : 0 < k) (x : TruncPoly F m) (hx : polyVal x + k ≤ m) :
    (polyUnit hk x hx).val = shiftDiv hx x := by
  unfold polyUnit
  exact IsUnit.unit_spec _

lemma truncUnitHom_polyUnit [Field F] [Fintype F] {k₁ k₂ : ℕ}
    (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂) (x : TruncPoly F m) (hx₂ : polyVal x + k₂ ≤ m) :
    truncUnitHom hk (polyUnit (lt_of_lt_of_le hk₁ hk) x hx₂) =
      polyUnit hk₁ x (by omega) := by
  apply Units.ext
  rw [truncUnitHom_val, polyUnit_val, polyUnit_val, truncMap_shiftDiv]

/-- Shifted unit decomposition in `TruncPoly F m`: if `polyVal x < m`, then `x = t^{v(x)} * u`
for a unit `u : (TruncPoly F m)ˣ`, and `u` is unique modulo `t^{m - v(x)}`. -/
theorem exists_tPow_mul_unit [Field F] [Fintype F] {x : TruncPoly F m}
    (hx : polyVal x < m) :
    ∃ u : (TruncPoly F m)ˣ,
      x = tPow (polyVal x) * u.val ∧
      ∀ v : (TruncPoly F m)ˣ, x = tPow (polyVal x) * v.val →
        truncMap (by omega : m - polyVal x ≤ m) v.val =
          (polyUnit (by omega : 0 < m - polyVal x) x (by omega)).val := by
  have hm : 0 < m := by omega
  set r := polyVal x
  let u0 : TruncPoly F m := ⟨fun j => if h : r + j.1 < m then x.coeff ⟨r + j.1, h⟩ else 0⟩
  have hu0_ne : u0.coeff ⟨0, hm⟩ ≠ 0 := by
    have h0 : u0.coeff ⟨0, hm⟩ = x.coeff ⟨r, hx⟩ := by
      simp [u0, hx]
    rw [h0]
    exact coeff_polyVal_ne_zero hx
  let u : (TruncPoly F m)ˣ := (isUnit_of_coeff_zero_ne_zero hm hu0_ne).unit
  have hu_val : u.val = u0 := (isUnit_of_coeff_zero_ne_zero hm hu0_ne).unit_spec
  refine ⟨u, ?_, ?_⟩
  · ext k
    rw [tPow_mul_coeff, hu_val]
    by_cases hrk : polyVal x ≤ k.1
    · simp only [hrk, ↓reduceDIte]
      have hlt : r + (k.1 - polyVal x) < m := by omega
      have hfin : (⟨r + (k.1 - polyVal x), hlt⟩ : Fin m) = k := Fin.ext (by dsimp only; omega)
      simp only [u0, hlt, ↓reduceDIte, hfin]
    · simp only [hrk, ↓reduceDIte]
      exact coeff_eq_zero_of_lt_polyVal (not_le.mp hrk)
  · intro v hv
    ext j
    rw [truncMap_coeff, polyUnit_val, shiftDiv_coeff]
    have hcoeff := congrArg (fun p : TruncPoly F m => p.coeff ⟨polyVal x + j.1, by omega⟩) hv
    rw [tPow_mul_coeff] at hcoeff
    have hle : polyVal x ≤ (⟨polyVal x + j.1, by omega⟩ : Fin m).1 :=
      Nat.le_add_right (polyVal x) j.1
    simp only [hle, ↓reduceDIte] at hcoeff
    have hsub : (⟨polyVal x + j.1 - polyVal x, by omega⟩ : Fin m) = ⟨j.1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hsub] at hcoeff
    exact hcoeff.symm

/-- Pole/zero-separated domain `S_sep(x₁, x₂, r_*)`: elements `x : TruncPoly F m` whose
`t`-adic valuations to both `x₁` and `x₂` are at most `r_*`. -/
def sepDomain [CommRing F] (x₁ x₂ : TruncPoly F m) (r_star : ℕ) : Set (TruncPoly F m) :=
  { x : TruncPoly F m | polyVal (x - x₁) ≤ r_star ∧ polyVal (x₂ - x) ≤ r_star }

/-- Shell-normalized Möbius unit map `M_unit(x) = a_u(x) * b_u(x)⁻¹ ∈ (TruncPoly F (m - r_*))ˣ`
on `sepDomain x₁ x₂ r_*` (and `1` outside), where `x - x₁ = t^{v_a} a_u` and
`x₂ - x = t^{v_b} b_u`. -/
noncomputable def mobiusUnit [Field F] [Fintype F]
    (r_star : ℕ) (hr : r_star < m) (x₁ x₂ x : TruncPoly F m) :
    (TruncPoly F (m - r_star))ˣ :=
  letI := Classical.dec (x ∈ sepDomain x₁ x₂ r_star)
  if h : x ∈ sepDomain x₁ x₂ r_star then
    polyUnit (by omega : 0 < m - r_star) (x - x₁) (by have := h.1; omega) *
      (polyUnit (by omega : 0 < m - r_star) (x₂ - x) (by have := h.2; omega))⁻¹
  else 1

lemma mobiusUnit_of_mem [Field F] [Fintype F]
    {r_star : ℕ} (hr : r_star < m) {x₁ x₂ x : TruncPoly F m}
    (hx : x ∈ sepDomain x₁ x₂ r_star) :
    mobiusUnit r_star hr x₁ x₂ x =
      polyUnit (by omega : 0 < m - r_star) (x - x₁) (by have := hx.1; omega) *
        (polyUnit (by omega : 0 < m - r_star) (x₂ - x) (by have := hx.2; omega))⁻¹ := by
  classical
  unfold mobiusUnit
  simp [hx]

/-- Exact cross-ratio unit `CR(x, y) = M_unit(x) * M_unit(y)⁻¹ ∈ (TruncPoly F (m - r_*))ˣ`. -/
noncomputable def crossRatioUnit [Field F] [Fintype F]
    (r_star : ℕ) (hr : r_star < m) (x₁ x₂ x y : TruncPoly F m) :
    (TruncPoly F (m - r_star))ˣ :=
  mobiusUnit r_star hr x₁ x₂ x * (mobiusUnit r_star hr x₁ x₂ y)⁻¹

lemma crossRatioUnit_mem_unitQuotientFinset [Field F] [Fintype F] [DecidableEq F]
    {r_star : ℕ} (hr : r_star < m) {x₁ x₂ x y : TruncPoly F m}
    {S : Finset (TruncPoly F m)} (hx : x ∈ S) (hy : y ∈ S) :
    (crossRatioUnit r_star hr x₁ x₂ x y).val ∈
      unitQuotientFinset (S.image (mobiusUnit r_star hr x₁ x₂)) :=
  Finset.mem_image.mpr
    ⟨(mobiusUnit r_star hr x₁ x₂ x, mobiusUnit r_star hr x₁ x₂ y),
      Finset.mem_product.mpr
        ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩, rfl⟩

/-- **Projective Cross-Ratio Twisted Valuation Tree `P_{d, E, γ}(L; x₁, x₂, r_*)`**
(Referee Fix #2):
1. Every `x ∈ S` lies in `sepDomain x₁ x₂ r_*`;
2. All `x, y ∈ S` lie in the same Möbius valuation shell
   `polyVal (x - x₁) + polyVal (x₂ - y) = polyVal (y - x₁) + polyVal (x₂ - x)`;
3. The shell-normalized Möbius unit image `S.image (mobiusUnit r_* hr x₁ x₂)` satisfies
   `isQuotientTwistedTree d E γ L` in `(TruncPoly F (m - r_*))ˣ`. -/
def isProjCrossRatioTree [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) (E : Subfield F) (γ : Fˣ) (L r_star : ℕ) (hr : r_star < m)
    (x₁ x₂ : TruncPoly F m) (S : Finset (TruncPoly F m)) : Prop :=
  (∀ x ∈ S, x ∈ sepDomain x₁ x₂ r_star) ∧
  (∀ x ∈ S, ∀ y ∈ S,
    polyVal (x - x₁) + polyVal (x₂ - y) = polyVal (y - x₁) + polyVal (x₂ - x)) ∧
  isQuotientTwistedTree d E γ L (S.image (mobiusUnit r_star hr x₁ x₂))

lemma isProjCrossRatioTree_mono [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} {E : Subfield F} {γ : Fˣ} {L r_star : ℕ} {hr : r_star < m}
    {x₁ x₂ : TruncPoly F m} {S₁ S₂ : Finset (TruncPoly F m)}
    (hsub : S₁ ⊆ S₂) (hT : isProjCrossRatioTree d E γ L r_star hr x₁ x₂ S₂) :
    isProjCrossRatioTree d E γ L r_star hr x₁ x₂ S₁ := by
  refine ⟨fun x hx => hT.1 x (hsub hx),
    fun x hx y hy => hT.2.1 x (hsub hx) y (hsub hy), ?_⟩
  refine isTwistedValuationTree_mono ?_ hT.2.2
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨⟨u, v⟩, huv, rfl⟩
  rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
  exact Finset.mem_image.mpr
    ⟨(u, v), Finset.mem_product.mpr
      ⟨Finset.image_subset_image hsub hu, Finset.image_subset_image hsub hv⟩, rfl⟩

lemma isProjCrossRatioTree_mono_L [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} {E : Subfield F} {γ : Fˣ} {L₁ L₂ r_star : ℕ} {hr : r_star < m}
    (hL : L₁ ≤ L₂) {x₁ x₂ : TruncPoly F m} {S : Finset (TruncPoly F m)}
    (hT : isProjCrossRatioTree d E γ L₂ r_star hr x₁ x₂ S) :
    isProjCrossRatioTree d E γ L₁ r_star hr x₁ x₂ S :=
  ⟨hT.1, hT.2.1, isQuotientTwistedTree_mono_L hL hT.2.2⟩

end ValuationAndDivisibility

/-! ## Section 2: Exact Algebraic Local-Similitude Theorem Mod `t^L` -/

section LocalSimilitude

variable {F : Type*} {m : ℕ}

/-- Linearization radius `r₁(L, r_*) := (L + 1) / 2 + r_*` satisfying `2 * r₁ - 2 * r_* ≥ L`
(Referee Fix #1). -/
def localSimilitudeRadius (L r_star : ℕ) : ℕ :=
  (L + 1) / 2 + r_star

lemma two_mul_localSimilitudeRadius_sub_ge (L r_star : ℕ) :
    L ≤ 2 * (localSimilitudeRadius L r_star - r_star) := by
  unfold localSimilitudeRadius
  omega

lemma r_star_lt_localSimilitudeRadius {L : ℕ} (hL : 1 ≤ L) (r_star : ℕ) :
    r_star < localSimilitudeRadius L r_star := by
  unfold localSimilitudeRadius
  omega

/-- Points within the `r₁`-ball around `x₀ ∈ sepDomain x₁ x₂ r_*` preserve both
valuations `polyVal (x - x₁) = polyVal (x₀ - x₁)` and `polyVal (x₂ - x) = polyVal (x₂ - x₀)`. -/
lemma ball_preserves_sepDomain_vals [CommRing F]
    {L r_star : ℕ} (hL : 1 ≤ L) {x₁ x₂ x₀ x : TruncPoly F m}
    (hx₀ : x₀ ∈ sepDomain x₁ x₂ r_star)
    (hball : localSimilitudeRadius L r_star ≤ polyVal (x - x₀)) :
    polyVal (x - x₁) = polyVal (x₀ - x₁) ∧
    polyVal (x₂ - x) = polyVal (x₂ - x₀) ∧
    x ∈ sepDomain x₁ x₂ r_star := by
  have hr₁ : r_star < localSimilitudeRadius L r_star := r_star_lt_localSimilitudeRadius hL r_star
  have hva : polyVal (x - x₁) = polyVal (x₀ - x₁) := by
    have hsplit : x - x₁ = (x₀ - x₁) + (x - x₀) := by abel
    rw [hsplit]
    exact polyVal_add_eq_left_of_lt (lt_of_le_of_lt hx₀.1 (lt_of_lt_of_le hr₁ hball))
  have hvb : polyVal (x₂ - x) = polyVal (x₂ - x₀) := by
    have hsplit : x₂ - x = (x₂ - x₀) - (x - x₀) := by abel
    rw [hsplit]
    exact polyVal_sub_eq_left_of_lt (lt_of_le_of_lt hx₀.2 (lt_of_lt_of_le hr₁ hball))
  exact ⟨hva, hvb, hva.symm ▸ hx₀.1, hvb.symm ▸ hx₀.2⟩

/-- Exact shifted Möbius derivative ratio at anchor `x₀` in `TruncPoly F L`:
`λ₀ = shiftDiv (min v_a v_b) (x₂ - x₁) * (a₀ * b₀)⁻¹`. -/
noncomputable def mobiusDerivRatio [Field F] [Fintype F]
    {L r_star : ℕ} (hL : 1 ≤ L) (hLm : L + 2 * r_star ≤ m)
    (x₁ x₂ x₀ : TruncPoly F m) (hx₀ : x₀ ∈ sepDomain x₁ x₂ r_star) :
    TruncPoly F L :=
  let v_a := polyVal (x₀ - x₁)
  let v_b := polyVal (x₂ - x₀)
  let a₀ : (TruncPoly F L)ˣ := polyUnit (by omega : 0 < L) (x₀ - x₁) (by have := hx₀.1; omega)
  let b₀ : (TruncPoly F L)ˣ := polyUnit (by omega : 0 < L) (x₂ - x₀) (by have := hx₀.2; omega)
  shiftDiv (r := min v_a v_b) (k := L) (by have := hx₀.1; omega) (x₂ - x₁) *
    ((a₀ * b₀)⁻¹ : (TruncPoly F L)ˣ).val

/-- **Exact Algebraic Local-Similitude Theorem Mod `t^L`** (Referee Fix #1):
For `1 ≤ L`, `L + 2 * r_* ≤ m`, `r₁ := (L + 1) / 2 + r_*`, anchor `x₀ ∈ sepDomain x₁ x₂ r_*`,
and any `x` in the `r₁`-ball around `x₀` (`r₁ ≤ polyVal (x - x₀)`), the cross-ratio unit
`CR(x, x₀) = M_unit(x) * M_unit(x₀)⁻¹` satisfies the exact polynomial identity in
`TruncPoly F L`:
`truncMap hL (CR(x, x₀)).val = 1 + mobiusDerivRatio * shiftDiv (max v_a v_b) (x - x₀)`. -/
theorem mobius_local_similitude_mod_tL [Field F] [Fintype F]
    {L r_star : ℕ} (hL : 1 ≤ L) (hLm : L + 2 * r_star ≤ m)
    {x₁ x₂ x₀ x : TruncPoly F m}
    (hx₀ : x₀ ∈ sepDomain x₁ x₂ r_star)
    (hball : localSimilitudeRadius L r_star ≤ polyVal (x - x₀)) :
    truncMap (by omega : L ≤ m - r_star)
        (crossRatioUnit r_star (by omega : r_star < m) x₁ x₂ x x₀).val =
      1 + mobiusDerivRatio hL hLm x₁ x₂ x₀ hx₀ *
        shiftDiv (r := max (polyVal (x₀ - x₁)) (polyVal (x₂ - x₀))) (k := L)
          (by have := hx₀.1; have := hx₀.2; omega) (x - x₀) := by
  have hr : r_star < m := by omega
  have hL_eff : L ≤ m - r_star := by omega
  have hL0 : 0 < L := by omega
  obtain ⟨hva_eq, hvb_eq, hx_sep⟩ := ball_preserves_sepDomain_vals hL hx₀ hball
  set v_a := polyVal (x₀ - x₁)
  set v_b := polyVal (x₂ - x₀)
  set r₁ := localSimilitudeRadius L r_star
  let a₀ : (TruncPoly F L)ˣ := polyUnit hL0 (x₀ - x₁) (by have := hx₀.1; omega)
  let b₀ : (TruncPoly F L)ˣ := polyUnit hL0 (x₂ - x₀) (by have := hx₀.2; omega)
  let a_x : (TruncPoly F L)ˣ := polyUnit hL0 (x - x₁) (by have := hx_sep.1; omega)
  let b_x : (TruncPoly F L)ˣ := polyUnit hL0 (x₂ - x) (by have := hx_sep.2; omega)
  have hCR_trunc :
      truncMap hL_eff (crossRatioUnit r_star hr x₁ x₂ x x₀).val =
        ((a_x * b₀) * (b_x * a₀)⁻¹ : (TruncPoly F L)ˣ).val := by
    change (truncUnitHom hL_eff (crossRatioUnit r_star hr x₁ x₂ x x₀)).val = _
    congr 1
    unfold crossRatioUnit
    rw [mobiusUnit_of_mem hr hx_sep, mobiusUnit_of_mem hr hx₀]
    simp only [map_mul, map_inv, truncUnitHom_polyUnit hL0 hL_eff]
    change (a_x * b_x⁻¹) * (a₀ * b₀⁻¹)⁻¹ = (a_x * b₀) * (b_x * a₀)⁻¹
    rw [mul_inv, inv_inv, mul_inv]
    ac_rfl
  rw [hCR_trunc]
  -- Core numerator identity: `a_x * b₀ - b_x * a₀ = shiftDiv (v_a + v_b) ((x₂ - x₁) * (x - x₀))`.
  set Δ : TruncPoly F L :=
    shiftDiv (r := v_a + v_b) (k := L) (by have := hx₀.1; have := hx₀.2; omega)
      ((x₂ - x₁) * (x - x₀))
  have hnum : a_x.val * b₀.val - b_x.val * a₀.val = Δ := by
    have h1 : a_x.val * b₀.val =
        shiftDiv (r := v_a + v_b) (k := L) (by have := hx₀.1; have := hx₀.2; omega)
          ((x - x₁) * (x₂ - x₀)) := by
      have ha_eq : a_x.val = shiftDiv (r := v_a) (k := L) (by have := hx₀.1; omega) (x - x₁) := by
        ext j; simp [a_x, polyUnit_val, shiftDiv, hva_eq, v_a]
      rw [ha_eq]
      exact (shiftDiv_mul_shiftDiv (by have := hx₀.1; have := hx₀.2; omega)
        (by rw [hva_eq]) le_rfl).symm
    have h2 : b_x.val * a₀.val =
        shiftDiv (r := v_a + v_b) (k := L) (by have := hx₀.1; have := hx₀.2; omega)
          ((x₀ - x₁) * (x₂ - x)) := by
      have hb_eq : b_x.val = shiftDiv (r := v_b) (k := L) (by have := hx₀.2; omega) (x₂ - x) := by
        ext j; simp [b_x, polyUnit_val, shiftDiv, hvb_eq, v_b]
      rw [hb_eq, mul_comm]
      exact (shiftDiv_mul_shiftDiv (by have := hx₀.1; have := hx₀.2; omega)
        le_rfl (by rw [hvb_eq])).symm
    rw [h1, h2, ← shiftDiv_sub]
    congr 1
    ring
  -- Factor `Δ = shiftDiv (min v_a v_b) (x₂ - x₁) * shiftDiv (max v_a v_b) (x - x₀)`.
  have hmin_vd : min v_a v_b ≤ polyVal (x₂ - x₁) := by
    have hsplit : x₂ - x₁ = (x₀ - x₁) + (x₂ - x₀) := by abel
    rw [hsplit]
    exact min_le_polyVal_add (x₀ - x₁) (x₂ - x₀)
  have hmax_r₁ : max v_a v_b ≤ polyVal (x - x₀) := by
    have := hx₀.1
    have := hx₀.2
    have := r_star_lt_localSimilitudeRadius hL r_star
    omega
  have hΔ_fac :
      Δ = shiftDiv (r := min v_a v_b) (k := L) (by have := hx₀.1; omega) (x₂ - x₁) *
            shiftDiv (r := max v_a v_b) (k := L)
              (by have := hx₀.1; have := hx₀.2; omega) (x - x₀) := by
    have hsum : min v_a v_b + max v_a v_b = v_a + v_b := min_add_max v_a v_b
    have hmul := shiftDiv_mul_shiftDiv (r₁ := min v_a v_b) (r₂ := max v_a v_b) (k := L)
      (by have := hx₀.1; have := hx₀.2; omega) hmin_vd hmax_r₁
    rw [← hmul]
    ext j
    simp only [Δ, shiftDiv_coeff]
    congr 1
    ext
    dsimp only
    omega
  -- Quadratic error term `Δ * (b₀ - b_x) = 0` in `TruncPoly F L` because `2 * r₁ - 2 * r_* ≥ L`!
  have hΔ_zero : ∀ i : Fin L, i.1 < r₁ - max v_a v_b → Δ.coeff i = 0 := by
    intro i hi
    rw [shiftDiv_coeff]
    have hprod_val : min m (min v_a v_b + r₁) ≤ polyVal ((x₂ - x₁) * (x - x₀)) :=
      le_polyVal_mul hmin_vd hball
    have hlt : v_a + v_b + i.1 < min m (min v_a v_b + r₁) := by
      have hsm := min_add_max v_a v_b
      have := hx₀.1; have := hx₀.2
      omega
    exact coeff_eq_zero_of_lt_polyVal (lt_of_lt_of_le hlt hprod_val)
  have hb_diff_zero : ∀ j : Fin L, j.1 < r₁ - v_b → (b₀.val - b_x.val).coeff j = 0 := by
    intro j hj
    have hb_eq : b_x.val = shiftDiv (r := v_b) (k := L) (by have := hx₀.2; omega) (x₂ - x) := by
      ext l; simp [b_x, polyUnit_val, shiftDiv, hvb_eq, v_b]
    rw [hb_eq]
    change (shiftDiv (r := v_b) (k := L) (by have := hx₀.2; omega) (x₂ - x₀) -
      shiftDiv (r := v_b) (k := L) (by have := hx₀.2; omega) (x₂ - x)).coeff j = 0
    rw [← shiftDiv_sub, shiftDiv_coeff]
    have hsub : (x₂ - x₀) - (x₂ - x) = x - x₀ := by abel
    rw [hsub]
    exact coeff_eq_zero_of_lt_polyVal (by omega : v_b + j.1 < polyVal (x - x₀))
  have herr_zero : Δ * (b₀.val - b_x.val) = 0 := by
    ext k
    have hk_lt : k.1 < (r₁ - max v_a v_b) + (r₁ - v_b) := by
      have h2 := two_mul_localSimilitudeRadius_sub_ge L r_star
      have := hx₀.1; have := hx₀.2
      have hkL : k.1 < L := k.2
      omega
    exact coeff_mul_eq_zero_of_lower_zero hΔ_zero hb_diff_zero k hk_lt
  -- Final exact ring identity in `TruncPoly F L`.
  have hinv_diff :
      ((b_x * a₀)⁻¹ : (TruncPoly F L)ˣ).val - ((a₀ * b₀)⁻¹ : (TruncPoly F L)ˣ).val =
        (b₀.val - b_x.val) * ((b_x * b₀ * a₀)⁻¹ : (TruncPoly F L)ˣ).val := by
    have hmul :
        (((b_x * a₀)⁻¹ : (TruncPoly F L)ˣ).val - ((a₀ * b₀)⁻¹ : (TruncPoly F L)ˣ).val) *
          (b_x * b₀ * a₀ : (TruncPoly F L)ˣ).val = b₀.val - b_x.val := by
      rw [sub_mul]
      have h1 : ((b_x * a₀)⁻¹ : (TruncPoly F L)ˣ).val * (b_x * b₀ * a₀ : (TruncPoly F L)ˣ).val =
          b₀.val := by
        rw [← Units.val_mul]
        congr 1
        have hcomm : b_x * b₀ * a₀ = (b_x * a₀) * b₀ := by ac_rfl
        rw [hcomm, ← mul_assoc, inv_mul_cancel, one_mul]
      have h2 : ((a₀ * b₀)⁻¹ : (TruncPoly F L)ˣ).val * (b_x * b₀ * a₀ : (TruncPoly F L)ˣ).val =
          b_x.val := by
        rw [← Units.val_mul]
        congr 1
        have hcomm : b_x * b₀ * a₀ = (a₀ * b₀) * b_x := by ac_rfl
        rw [hcomm, ← mul_assoc, inv_mul_cancel, one_mul]
      rw [h1, h2]
    calc
      ((b_x * a₀)⁻¹ : (TruncPoly F L)ˣ).val - ((a₀ * b₀)⁻¹ : (TruncPoly F L)ˣ).val
          = (((b_x * a₀)⁻¹ : (TruncPoly F L)ˣ).val - ((a₀ * b₀)⁻¹ : (TruncPoly F L)ˣ).val) *
              ((b_x * b₀ * a₀ : (TruncPoly F L)ˣ).val *
                ((b_x * b₀ * a₀)⁻¹ : (TruncPoly F L)ˣ).val) := by
            rw [Units.mul_inv, mul_one]
      _ = ((((b_x * a₀)⁻¹ : (TruncPoly F L)ˣ).val - ((a₀ * b₀)⁻¹ : (TruncPoly F L)ˣ).val) *
              (b_x * b₀ * a₀ : (TruncPoly F L)ˣ).val) *
              ((b_x * b₀ * a₀)⁻¹ : (TruncPoly F L)ˣ).val := by ring
      _ = (b₀.val - b_x.val) * ((b_x * b₀ * a₀)⁻¹ : (TruncPoly F L)ˣ).val := by rw [hmul]
  have hCR_sub :
      ((a_x * b₀) * (b_x * a₀)⁻¹ : (TruncPoly F L)ˣ).val - 1 =
        Δ * ((b_x * a₀)⁻¹ : (TruncPoly F L)ˣ).val := by
    have h1 : (1 : TruncPoly F L) = (b_x.val * a₀.val) * ((b_x * a₀)⁻¹ : (TruncPoly F L)ˣ).val := by
      change (1 : TruncPoly F L) = (b_x * a₀ : (TruncPoly F L)ˣ).val * _
      rw [Units.mul_inv]
    rw [Units.val_mul, Units.val_mul, h1, ← sub_mul, hnum]
  have hlin :
      Δ * ((b_x * a₀)⁻¹ : (TruncPoly F L)ˣ).val = Δ * ((a₀ * b₀)⁻¹ : (TruncPoly F L)ˣ).val := by
    apply sub_eq_zero.mp
    rw [← mul_sub, hinv_diff, ← mul_assoc, herr_zero, zero_mul]
  have hgoal :
      ((a_x * b₀) * (b_x * a₀)⁻¹ : (TruncPoly F L)ˣ).val =
        1 + Δ * ((a₀ * b₀)⁻¹ : (TruncPoly F L)ˣ).val := by
    rw [← hlin, ← hCR_sub]
    ring
  rw [hgoal, hΔ_fac]
  unfold mobiusDerivRatio
  ring

/-- Explicit `t^{r₁ - v_a - v_b}` polynomial form of `mobius_local_similitude_mod_tL`
when `2 * r_* ≤ L` (so `r₁ ≥ v_a + v_b` and no negative powers of `t` appear):
letting `h_tilde := shiftDiv r₁ (x - x₀)` (at length `L - (r₁ - v_a - v_b)` padded to `L`),
`truncMap hL (CR(x, x₀)).val =
  1 + t^{r₁ - v_a - v_b} * truncMap hL (x₂ - x₁) * (a₀ * b₀)⁻¹ * h_tilde`. -/
theorem mobius_local_similitude_tPow_mod_tL [Field F] [Fintype F]
    {L r_star : ℕ} (hL : 1 ≤ L) (h2r : 2 * r_star ≤ L) (hLm : L + 2 * r_star ≤ m)
    {x₁ x₂ x₀ x : TruncPoly F m}
    (hx₀ : x₀ ∈ sepDomain x₁ x₂ r_star)
    (hball : localSimilitudeRadius L r_star ≤ polyVal (x - x₀)) :
    let v_a := polyVal (x₀ - x₁)
    let v_b := polyVal (x₂ - x₀)
    let r₁ := localSimilitudeRadius L r_star
    let a₀ : (TruncPoly F L)ˣ := polyUnit (by omega : 0 < L) (x₀ - x₁) (by have := hx₀.1; omega)
    let b₀ : (TruncPoly F L)ˣ := polyUnit (by omega : 0 < L) (x₂ - x₀) (by have := hx₀.2; omega)
    let h_tilde : TruncPoly F L :=
      ⟨fun j => if h : r₁ + j.1 < m then (x - x₀).coeff ⟨r₁ + j.1, h⟩ else 0⟩
    truncMap (by omega : L ≤ m - r_star)
        (crossRatioUnit r_star (by omega : r_star < m) x₁ x₂ x x₀).val =
      1 + tPow (r₁ - v_a - v_b) *
            truncMap (by omega : L ≤ m) (x₂ - x₁) *
            ((a₀ * b₀)⁻¹ : (TruncPoly F L)ˣ).val * h_tilde := by
  intro v_a v_b r₁ a₀ b₀ h_tilde
  rw [mobius_local_similitude_mod_tL hL hLm hx₀ hball]
  unfold mobiusDerivRatio
  congr 1
  have hr₁_ge : v_a + v_b ≤ r₁ := by
    have := hx₀.1; have := hx₀.2
    dsimp only [r₁, localSimilitudeRadius]
    omega
  have hmin_vd : min v_a v_b ≤ polyVal (x₂ - x₁) := by
    have hsplit : x₂ - x₁ = (x₀ - x₁) + (x₂ - x₀) := by abel
    rw [hsplit]
    exact min_le_polyVal_add (x₀ - x₁) (x₂ - x₀)
  have hmax_r₁ : max v_a v_b ≤ polyVal (x - x₀) := by
    have := hx₀.1; have := hx₀.2
    have := r_star_lt_localSimilitudeRadius hL r_star
    omega
  -- Both sides equal `((a₀ * b₀)⁻¹).val * shiftDiv (v_a + v_b) ((x₂ - x₁) * (x - x₀))`.
  have hmatch :
      shiftDiv (r := min v_a v_b) (k := L) (by have := hx₀.1; omega) (x₂ - x₁) *
          shiftDiv (r := max v_a v_b) (k := L)
            (by have := hx₀.1; have := hx₀.2; omega) (x - x₀) =
        tPow (r₁ - v_a - v_b) * truncMap (by omega : L ≤ m) (x₂ - x₁) * h_tilde := by
    have hlhs :
        shiftDiv (r := min v_a v_b) (k := L) (by have := hx₀.1; omega) (x₂ - x₁) *
            shiftDiv (r := max v_a v_b) (k := L)
              (by have := hx₀.1; have := hx₀.2; omega) (x - x₀) =
          shiftDiv (r := v_a + v_b) (k := L) (by have := hx₀.1; have := hx₀.2; omega)
            ((x₂ - x₁) * (x - x₀)) := by
      have hmul := shiftDiv_mul_shiftDiv (r₁ := min v_a v_b) (r₂ := max v_a v_b) (k := L)
        (by have := hx₀.1; have := hx₀.2; omega) hmin_vd hmax_r₁
      rw [← hmul]
      ext j
      simp only [shiftDiv_coeff]
      congr 1
      apply Fin.ext
      dsimp only
      have := min_add_max v_a v_b
      omega
    rw [hlhs, mul_assoc]
    ext k
    rw [shiftDiv_coeff, tPow_mul_coeff]
    by_cases hshift : r₁ - v_a - v_b ≤ k.1
    · simp only [hshift, ↓reduceDIte, TruncPoly.mul_coeff]
      have hfilt :
          (∑ i : Fin m, ∑ j : Fin m,
              if i.1 + j.1 = v_a + v_b + k.1 then (x₂ - x₁).coeff i * (x - x₀).coeff j else 0) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < L),
              ∑ j ∈ Finset.univ.filter (fun j : Fin m => r₁ ≤ j.1 ∧ j.1 - r₁ < L),
                if i.1 + j.1 = v_a + v_b + k.1 then
                  (x₂ - x₁).coeff i * (x - x₀).coeff j
                else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i.1 < L
        · simp only [hi, ↓reduceIte]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : r₁ ≤ j.1 ∧ j.1 - r₁ < L
          · simp [hj]
          · simp only [hj, ↓reduceIte]
            split_ifs with hsum
            · have hjlt : j.1 < r₁ := by omega
              rw [coeff_eq_zero_of_lt_polyVal (lt_of_lt_of_le hjlt hball), mul_zero]
            · rfl
        · simp only [hi, ↓reduceIte]
          refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs with hsum
          · have hjlt : j.1 < r₁ := by omega
            rw [coeff_eq_zero_of_lt_polyVal (lt_of_lt_of_le hjlt hball), mul_zero]
          · rfl
      rw [hfilt]
      refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun i _ => ⟨⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩) ?_
      intro i hi
      have hsub_j :
          (∑ j ∈ Finset.univ.filter (fun j : Fin m => r₁ ≤ j.1 ∧ j.1 - r₁ < L),
              if i.1 + j.1 = v_a + v_b + k.1 then
                (x₂ - x₁).coeff i * (x - x₀).coeff j
              else 0) =
            ∑ j' ∈ Finset.univ.filter (fun j' : Fin L => r₁ + j'.1 < m),
              if i.1 + j'.1 = k.1 - (r₁ - v_a - v_b) then
                (truncMap (by omega : L ≤ m) (x₂ - x₁)).coeff ⟨i.1, (Finset.mem_filter.mp hi).2⟩ *
                  h_tilde.coeff j'
              else 0 := by
        refine Finset.sum_bij (fun j hj => ⟨j.1 - r₁, (Finset.mem_filter.mp hj).2.2⟩) ?_ ?_ ?_ ?_
        · intro j hj
          have hj1 := (Finset.mem_filter.mp hj).2.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1 := (Finset.mem_filter.mp hj₁).2.1
          have h2 := (Finset.mem_filter.mp hj₂).2.1
          have hv : j₁.1 - r₁ = j₂.1 - r₁ := congrArg Fin.val heq
          exact Fin.ext (by omega)
        · intro j' hj'
          have hjm := (Finset.mem_filter.mp hj').2
          refine ⟨⟨r₁ + j'.1, hjm⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right r₁ j'.1,
              by dsimp only; omega⟩, ?_⟩
          ext; simp
        · intro j hj
          have hj1 := (Finset.mem_filter.mp hj).2.1
          have hjm : r₁ + (j.1 - r₁) < m := by omega
          have hfin : (⟨r₁ + (j.1 - r₁), hjm⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
          have hiff : i.1 + j.1 = v_a + v_b + k.1 ↔ i.1 + (j.1 - r₁) = k.1 - (r₁ - v_a - v_b) := by
            omega
          simp only [hiff, truncMap_coeff, h_tilde, hjm, ↓reduceDIte, hfin]
      rw [hsub_j]
      symm
      rw [← Finset.sum_subset (Finset.filter_subset (fun j' : Fin L => r₁ + j'.1 < m) Finset.univ)]
      intro j' _ hj'not
      have hj'ge : ¬ (r₁ + j'.1 < m) := fun h =>
        hj'not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp only [h_tilde, hj'ge, ↓reduceDIte, mul_zero, ite_self]
    · simp only [hshift, ↓reduceDIte]
      have hprod_val : min m (0 + r₁) ≤ polyVal ((x₂ - x₁) * (x - x₀)) :=
        le_polyVal_mul (Nat.zero_le _) hball
      have hlt : v_a + v_b + k.1 < min m (0 + r₁) := by
        have := hx₀.1; have := hx₀.2
        omega
      exact coeff_eq_zero_of_lt_polyVal (lt_of_lt_of_le hlt hprod_val)
  calc
    shiftDiv (r := min v_a v_b) (k := L) (by have := hx₀.1; omega) (x₂ - x₁) *
        ((a₀ * b₀)⁻¹ : (TruncPoly F L)ˣ).val *
        shiftDiv (r := max v_a v_b) (k := L)
          (by have := hx₀.1; have := hx₀.2; omega) (x - x₀)
        = (shiftDiv (r := min v_a v_b) (k := L) (by have := hx₀.1; omega) (x₂ - x₁) *
            shiftDiv (r := max v_a v_b) (k := L)
              (by have := hx₀.1; have := hx₀.2; omega) (x - x₀)) *
            ((a₀ * b₀)⁻¹ : (TruncPoly F L)ˣ).val := by ring
    _ = (tPow (r₁ - v_a - v_b) * truncMap (by omega : L ≤ m) (x₂ - x₁) * h_tilde) *
          ((a₀ * b₀)⁻¹ : (TruncPoly F L)ˣ).val := by rw [hmatch]
    _ = tPow (r₁ - v_a - v_b) * truncMap (by omega : L ≤ m) (x₂ - x₁) *
          ((a₀ * b₀)⁻¹ : (TruncPoly F L)ˣ).val * h_tilde := by ring

/-- Pairwise difference linearization inside an `r₁`-ball around `x₀`:
`truncMap hL (CR(x, x₀) - CR(y, x₀)) = mobiusDerivRatio * shiftDiv (max v_a v_b) (x - y)`. -/
theorem mobius_local_similitude_diff_mod_tL [Field F] [Fintype F]
    {L r_star : ℕ} (hL : 1 ≤ L) (hLm : L + 2 * r_star ≤ m)
    {x₁ x₂ x₀ x y : TruncPoly F m}
    (hx₀ : x₀ ∈ sepDomain x₁ x₂ r_star)
    (hx_ball : localSimilitudeRadius L r_star ≤ polyVal (x - x₀))
    (hy_ball : localSimilitudeRadius L r_star ≤ polyVal (y - x₀)) :
    truncMap (by omega : L ≤ m - r_star)
        ((crossRatioUnit r_star (by omega : r_star < m) x₁ x₂ x x₀).val -
          (crossRatioUnit r_star (by omega : r_star < m) x₁ x₂ y x₀).val) =
      mobiusDerivRatio hL hLm x₁ x₂ x₀ hx₀ *
        shiftDiv (r := max (polyVal (x₀ - x₁)) (polyVal (x₂ - x₀))) (k := L)
          (by have := hx₀.1; have := hx₀.2; omega) (x - y) := by
  have h1 := mobius_local_similitude_mod_tL hL hLm hx₀ hx_ball
  have h2 := mobius_local_similitude_mod_tL hL hLm hx₀ hy_ball
  have hsub_tr :
      truncMap (by omega : L ≤ m - r_star)
          ((crossRatioUnit r_star (by omega : r_star < m) x₁ x₂ x x₀).val -
            (crossRatioUnit r_star (by omega : r_star < m) x₁ x₂ y x₀).val) =
        truncMap (by omega : L ≤ m - r_star)
            (crossRatioUnit r_star (by omega : r_star < m) x₁ x₂ x x₀).val -
          truncMap (by omega : L ≤ m - r_star)
            (crossRatioUnit r_star (by omega : r_star < m) x₁ x₂ y x₀).val := rfl
  rw [hsub_tr, h1, h2]
  have hxy : (x - x₀) - (y - x₀) = x - y := by abel
  calc
    (1 + mobiusDerivRatio hL hLm x₁ x₂ x₀ hx₀ *
          shiftDiv (r := max (polyVal (x₀ - x₁)) (polyVal (x₂ - x₀))) (k := L)
            (by have := hx₀.1; have := hx₀.2; omega) (x - x₀)) -
        (1 + mobiusDerivRatio hL hLm x₁ x₂ x₀ hx₀ *
          shiftDiv (r := max (polyVal (x₀ - x₁)) (polyVal (x₂ - x₀))) (k := L)
            (by have := hx₀.1; have := hx₀.2; omega) (y - x₀))
        = mobiusDerivRatio hL hLm x₁ x₂ x₀ hx₀ *
            (shiftDiv (r := max (polyVal (x₀ - x₁)) (polyVal (x₂ - x₀))) (k := L)
              (by have := hx₀.1; have := hx₀.2; omega) (x - x₀) -
            shiftDiv (r := max (polyVal (x₀ - x₁)) (polyVal (x₂ - x₀))) (k := L)
              (by have := hx₀.1; have := hx₀.2; omega) (y - x₀)) := by ring
    _ = mobiusDerivRatio hL hLm x₁ x₂ x₀ hx₀ *
          shiftDiv (r := max (polyVal (x₀ - x₁)) (polyVal (x₂ - x₀))) (k := L)
            (by have := hx₀.1; have := hx₀.2; omega) (x - y) := by
          rw [← shiftDiv_sub, hxy]

/-- Valuation and leading coefficient of `mobiusDerivRatio`: when `polyVal (x₂ - x₁) ≤ r_* < L`,
`mobiusDerivRatio` has exact valuation `s := polyVal (x₂ - x₁) - min v_a v_b ≤ r_*` and
nonzero leading coefficient `c₀ : Fˣ`. -/
lemma mobiusDerivRatio_val_and_lead [Field F] [Fintype F]
    {L r_star : ℕ} (hL : 1 ≤ L) (hrL : r_star < L) (hLm : L + 2 * r_star ≤ m)
    {x₁ x₂ x₀ : TruncPoly F m}
    (hx₀ : x₀ ∈ sepDomain x₁ x₂ r_star)
    (hx12 : polyVal (x₂ - x₁) ≤ r_star) :
    let v_a := polyVal (x₀ - x₁)
    let v_b := polyVal (x₂ - x₀)
    let s := polyVal (x₂ - x₁) - min v_a v_b
    s ≤ r_star ∧
    s < L ∧
    (∀ j : Fin L, j.1 < s → (mobiusDerivRatio hL hLm x₁ x₂ x₀ hx₀).coeff j = 0) ∧
    (mobiusDerivRatio hL hLm x₁ x₂ x₀ hx₀).coeff ⟨s, by omega⟩ ≠ 0 := by
  intro v_a v_b s
  have hs_le : s ≤ r_star := by dsimp only [s]; omega
  have hs_lt : s < L := lt_of_le_of_lt hs_le hrL
  have hmin_vd : min v_a v_b ≤ polyVal (x₂ - x₁) := by
    have hsplit : x₂ - x₁ = (x₀ - x₁) + (x₂ - x₀) := by abel
    rw [hsplit]
    exact min_le_polyVal_add (x₀ - x₁) (x₂ - x₀)
  have hd_zero : ∀ j : Fin L, j.1 < s →
      (shiftDiv (r := min v_a v_b) (k := L) (by have := hx₀.1; omega) (x₂ - x₁)).coeff j = 0 := by
    intro j hj
    rw [shiftDiv_coeff]
    exact coeff_eq_zero_of_lt_polyVal (by dsimp only [s] at hj ⊢; omega)
  have hd_ne :
      (shiftDiv (r := min v_a v_b) (k := L) (by have := hx₀.1; omega) (x₂ - x₁)).coeff ⟨s, hs_lt⟩ ≠ 0 := by
    rw [shiftDiv_coeff]
    have hvd_m : polyVal (x₂ - x₁) < m := by omega
    have hfin : (⟨min v_a v_b + s, by have := hx₀.1; omega⟩ : Fin m) =
        ⟨polyVal (x₂ - x₁), hvd_m⟩ := Fin.ext (by dsimp only [s]; omega)
    rw [hfin]
    exact coeff_polyVal_ne_zero hvd_m
  let a₀ : (TruncPoly F L)ˣ := polyUnit (by omega : 0 < L) (x₀ - x₁) (by have := hx₀.1; omega)
  let b₀ : (TruncPoly F L)ˣ := polyUnit (by omega : 0 < L) (x₂ - x₀) (by have := hx₀.2; omega)
  let u : (TruncPoly F L)ˣ := (a₀ * b₀)⁻¹
  have hu0 : u.val.coeff ⟨0, by omega⟩ ≠ 0 := by
    intro h0
    have h1 : (u.val * (u⁻¹ : (TruncPoly F L)ˣ).val).coeff ⟨0, by omega⟩ = 1 := by
      rw [Units.mul_inv]; simp
    have hz : (u.val * (u⁻¹ : (TruncPoly F L)ˣ).val).coeff ⟨0, by omega⟩ = 0 := by
      rw [TruncPoly.mul_coeff]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hsum
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only at hsum ⊢; omega)
        rw [hi0, h0, zero_mul]
      · rfl
    exact zero_ne_one (hz.symm.trans h1)
  refine ⟨hs_le, hs_lt, ?_, ?_⟩
  · intro j hj
    unfold mobiusDerivRatio
    exact coeff_mul_eq_zero_of_lower_zero (s := s) (k := 0) hd_zero (fun _ hl => by omega) j
      (by simpa using hj)
  · unfold mobiusDerivRatio
    have hsum_lt : (⟨s, hs_lt⟩ : Fin L).1 + (⟨0, by omega⟩ : Fin L).1 < L := by simpa using hs_lt
    have hlead := coeff_mul_lead_of_lower_zero
      (b := shiftDiv (r := min v_a v_b) (k := L) (by have := hx₀.1; omega) (x₂ - x₁))
      (x := u.val) (s := ⟨s, hs_lt⟩) (k := ⟨0, by omega⟩)
      hd_zero (fun _ hl => by dsimp only at hl; omega) hsum_lt
    have hfin : (⟨s + 0, hsum_lt⟩ : Fin L) = ⟨s, hs_lt⟩ := Fin.ext (Nat.add_zero s)
    rw [hfin] at hlead
    change (shiftDiv (r := min v_a v_b) (k := L) _ (x₂ - x₁) * u.val).coeff ⟨s, hs_lt⟩ ≠ 0
    rw [hlead]
    exact mul_ne_zero hd_ne hu0

/-- Leading-coefficient transfer under local similitude inside an `r₁`-ball:
if `x, y` lie in the `r₁`-ball around `x₀`, agree strictly below level `k` (`r₁ ≤ k < L - r_*`),
and differ at level `k`, then `CR(x, x₀) - CR(y, x₀)` vanishes strictly below
`v' := (polyVal (x₂ - x₁) - min v_a v_b) + (k - max v_a v_b) < L` and has nonzero
leading coefficient `c₀ * (x.coeff k - y.coeff k)` at coordinate `v'`, where `c₀ ≠ 0` depends
only on `(x₁, x₂, x₀)`. -/
theorem mobius_local_similitude_lead_coeff [Field F] [Fintype F]
    {L r_star : ℕ} (hL : 1 ≤ L) (hrL : r_star < L) (hLm : L + 2 * r_star ≤ m)
    {x₁ x₂ x₀ x y : TruncPoly F m}
    (hx₀ : x₀ ∈ sepDomain x₁ x₂ r_star)
    (hx12 : polyVal (x₂ - x₁) ≤ r_star)
    (hx_ball : localSimilitudeRadius L r_star ≤ polyVal (x - x₀))
    (hy_ball : localSimilitudeRadius L r_star ≤ polyVal (y - x₀))
    {k : ℕ} (hk_lo : localSimilitudeRadius L r_star ≤ k) (hk_hi : k < L - r_star)
    (hagree : ∀ j : Fin m, j.1 < k → (x - y).coeff j = 0) :
    let v_a := polyVal (x₀ - x₁)
    let v_b := polyVal (x₂ - x₀)
    let s := polyVal (x₂ - x₁) - min v_a v_b
    let v' := s + (k - max v_a v_b)
    let c₀ : F := (mobiusDerivRatio hL hLm x₁ x₂ x₀ hx₀).coeff ⟨s, by omega⟩
    c₀ ≠ 0 ∧
    v' < L ∧
    (∀ j : Fin (m - r_star), j.1 < v' →
      ((crossRatioUnit r_star (by omega : r_star < m) x₁ x₂ x x₀).val -
        (crossRatioUnit r_star (by omega : r_star < m) x₁ x₂ y x₀).val).coeff j = 0) ∧
    ((crossRatioUnit r_star (by omega : r_star < m) x₁ x₂ x x₀).val -
      (crossRatioUnit r_star (by omega : r_star < m) x₁ x₂ y x₀).val).coeff ⟨v', by omega⟩ =
      c₀ * (x - y).coeff ⟨k, by omega⟩ := by
  intro v_a v_b s v' c₀
  obtain ⟨hs_le, hs_lt, hlam_zero, hc₀_ne⟩ :=
    mobiusDerivRatio_val_and_lead hL hrL hLm hx₀ hx12
  have hv'_lt : v' < L := by
    dsimp only [v', s]
    omega
  have hmax_lt_k : max v_a v_b < k := by
    have := hx₀.1; have := hx₀.2
    have := r_star_lt_localSimilitudeRadius hL r_star
    omega
  have hk_shift_lt : k - max v_a v_b < L := by omega
  have hdiff := mobius_local_similitude_diff_mod_tL hL hLm hx₀ hx_ball hy_ball
  set h_xy : TruncPoly F L :=
    shiftDiv (r := max v_a v_b) (k := L) (by have := hx₀.1; have := hx₀.2; omega) (x - y)
  have hh_zero : ∀ j : Fin L, j.1 < k - max v_a v_b → h_xy.coeff j = 0 := by
    intro j hj
    rw [shiftDiv_coeff]
    exact hagree ⟨max v_a v_b + j.1, by have := hx₀.1; have := hx₀.2; omega⟩ (by dsimp only; omega)
  refine ⟨hc₀_ne, hv'_lt, ?_, ?_⟩
  · intro j hj
    have hjL : j.1 < L := lt_trans hj hv'_lt
    have htr := congrArg (fun p : TruncPoly F L => p.coeff ⟨j.1, hjL⟩) hdiff
    have hfin : (⟨j.1, lt_of_lt_of_le hjL (by omega : L ≤ m - r_star)⟩ : Fin (m - r_star)) = j :=
      Fin.ext rfl
    rw [truncMap_coeff, hfin] at htr
    rw [htr]
    exact coeff_mul_eq_zero_of_lower_zero hlam_zero hh_zero ⟨j.1, hjL⟩ hj
  · have htr := congrArg (fun p : TruncPoly F L => p.coeff ⟨v', hv'_lt⟩) hdiff
    rw [truncMap_coeff] at htr
    rw [htr]
    have hlead := coeff_mul_lead_of_lower_zero
      (b := mobiusDerivRatio hL hLm x₁ x₂ x₀ hx₀) (x := h_xy)
      (s := ⟨s, hs_lt⟩) (k := ⟨k - max v_a v_b, hk_shift_lt⟩)
      hlam_zero hh_zero hv'_lt
    rw [hlead]
    congr 1
    dsimp only [h_xy]
    rw [shiftDiv_coeff]
    congr 1
    ext
    dsimp only
    omega

end LocalSimilitude

/-! ## Section 3: Unconditional Local-Similitude Pruning for Regular-Branching `C_D` -/

section CantorLocalSimilitudePruning

variable {F : Type*} {m : ℕ}

/-- Regular-branching digit Cantor set `C_D(m) := { x ∈ F[[t]]/(t^m) | ∀ j < m, x_j ∈ D }`. -/
def cantorFinset [Fintype F] [DecidableEq F] (D : Finset F) (m : ℕ) :
    Finset (TruncPoly F m) :=
  Finset.univ.filter (fun x : TruncPoly F m => ∀ j : Fin m, x.coeff j ∈ D)

/-- Exact cardinality `|C_D(m)| = |D|^m`. -/
theorem cantorFinset_card [Fintype F] [DecidableEq F] (D : Finset F) (m : ℕ) :
    (cantorFinset D m).card = D.card ^ m := by
  let e : {x : TruncPoly F m // x ∈ cantorFinset D m} ≃ (Fin m → {d : F // d ∈ D}) :=
    { toFun := fun ⟨x, hx⟩ j => ⟨x.coeff j, (Finset.mem_filter.mp hx).2 j⟩
      invFun := fun f =>
        ⟨⟨fun j => (f j).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => (f j).2⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have h1 : (cantorFinset D m).card = Fintype.card {x : TruncPoly F m // x ∈ cantorFinset D m} :=
    (Fintype.card_coe (cantorFinset D m)).symm
  rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]

/-- Affine-coset non-containment condition over an arbitrary finite field `F` (Referee Fix #3):
`D` is not contained in any affine translate `a + c⁻¹ • E` of any proper subfield `E < F`. -/
def notInProperAffineSubfield [Field F] (D : Finset F) : Prop :=
  ∀ (E : Subfield F), E ≠ ⊤ → ∀ (a : F) (c : Fˣ), ¬ (∀ d ∈ D, (c : F) * (d - a) ∈ E)

private lemma card_le_sub_one_of_affine_coset [Field F] [DecidableEq F]
    {D D' : Finset F} (hD : notInProperAffineSubfield D) (hsub : D' ⊆ D)
    {E : Subfield F} (hE : E ≠ ⊤) {a : F} {c : Fˣ}
    (hmem : ∀ d ∈ D', (c : F) * (d - a) ∈ E) :
    D'.card ≤ D.card - 1 := by
  have hlt : D'.card < D.card := by
    by_contra hge
    have heq : D' = D := Finset.eq_of_subset_of_card_le hsub (not_lt.mp hge)
    exact hD E hE a c (heq ▸ hmem)
  omega

/-- Generic level-wise digit-branching cardinality bound on a subset `B` sharing a fixed
length-`r₁` prefix `y`: if at each level `k ≥ r₁` every prefix fiber has at most `f k` next
digits, then `|B| ≤ ∏_{r₁ ≤ k < m} f k`. -/
private lemma ball_card_le_prod_digit_bounds [DecidableEq F]
    {r₁ : ℕ} (hr₁ : r₁ ≤ m) {B : Finset (TruncPoly F m)} {y : TruncPoly F r₁}
    (hB : ∀ x ∈ B, truncMap hr₁ x = y)
    (f : Fin m → ℕ)
    (hf : ∀ (k : Fin m), r₁ ≤ k.1 → ∀ (p : TruncPoly F k.1),
      ((B.filter (fun x => truncMap (le_of_lt k.2) x = p)).image
        (fun x => x.coeff k)).card ≤ f k) :
    B.card ≤ ∏ k ∈ Finset.univ.filter (fun k : Fin m => r₁ ≤ k.1), f k := by
  have hind : ∀ (n : ℕ) (hn_lo : r₁ ≤ n) (hn_hi : n ≤ m),
      (B.image (truncMap hn_hi)).card ≤
        ∏ k ∈ Finset.univ.filter (fun k : Fin m => r₁ ≤ k.1 ∧ k.1 < n), f k := by
    intro n
    induction n with
    | zero =>
      intro hn_lo hn_hi
      have hr0 : r₁ = 0 := by omega
      subst hr0
      have hcard : (B.image (truncMap hn_hi)).card ≤ 1 :=
        Finset.card_le_one.mpr fun a _ b _ => Subsingleton.elim a b
      have hemp : Finset.univ.filter (fun k : Fin m => 0 ≤ k.1 ∧ k.1 < 0) = ∅ := by
        ext k; simp
      rw [hemp, Finset.prod_empty]
      exact hcard
    | succ n ih =>
      intro hn_lo hn_hi
      by_cases hnr : n < r₁
      · have heq : n + 1 = r₁ := by omega
        subst heq
        have hcard : (B.image (truncMap hn_hi)).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun a ha b hb => ?_
          rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
          rcases Finset.mem_image.mp hb with ⟨z, hz, rfl⟩
          exact (hB x hx).trans (hB z hz).symm
        have hemp : Finset.univ.filter (fun k : Fin m => n + 1 ≤ k.1 ∧ k.1 < n + 1) = ∅ := by
          ext k; simp
        rw [hemp, Finset.prod_empty]
        exact hcard
      · have hn_ge : r₁ ≤ n := not_lt.mp hnr
        have hn_m : n ≤ m := Nat.le_of_succ_le hn_hi
        let step : TruncPoly F (n + 1) → TruncPoly F n := truncMap (Nat.le_succ n)
        set Bn := B.image (truncMap hn_m)
        set Bn1 := B.image (truncMap hn_hi)
        have hcomp : Bn1.image step = Bn := by
          ext p
          simp only [Bn1, Bn, Finset.mem_image, step]
          constructor
          · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
          · rintro ⟨x, hx, rfl⟩; exact ⟨truncMap hn_hi x, ⟨x, hx, rfl⟩, rfl⟩
        have hdecomp : Bn1.card = ∑ p ∈ Bn, (Bn1.filter (fun z => step z = p)).card := by
          rw [← hcomp]
          exact Finset.card_eq_sum_card_image step Bn1
        have hfib : ∀ p ∈ Bn,
            (Bn1.filter (fun z => step z = p)).card ≤ f ⟨n, hn_hi⟩ := by
          intro p _
          let lastCoeff : TruncPoly F (n + 1) → F := fun z => z.coeff ⟨n, Nat.lt_succ_self n⟩
          have hinj : Set.InjOn lastCoeff (Bn1.filter (fun z => step z = p) : Set (TruncPoly F (n + 1))) := by
            intro z₁ hz₁ z₂ hz₂ hlast
            have h1 : step z₁ = p := (Finset.mem_filter.mp hz₁).2
            have h2 : step z₂ = p := (Finset.mem_filter.mp hz₂).2
            ext j
            by_cases hjn : j.1 < n
            · have hc := congrArg (fun q : TruncPoly F n => q.coeff ⟨j.1, hjn⟩) (h1.trans h2.symm)
              simpa [step, truncMap] using hc
            · have hjeq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
              rw [hjeq]
              exact hlast
          have hsub :
              (Bn1.filter (fun z => step z = p)).image lastCoeff ⊆
                (B.filter (fun x => truncMap hn_m x = p)).image (fun x => x.coeff ⟨n, hn_hi⟩) := by
            intro c hc
            rcases Finset.mem_image.mp hc with ⟨z, hz, rfl⟩
            rcases Finset.mem_filter.mp hz with ⟨hzB, hzp⟩
            rcases Finset.mem_image.mp hzB with ⟨x, hx, rfl⟩
            refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hzp⟩, rfl⟩
          calc
            (Bn1.filter (fun z => step z = p)).card
                = ((Bn1.filter (fun z => step z = p)).image lastCoeff).card :=
                  (Finset.card_image_of_injOn hinj).symm
            _ ≤ ((B.filter (fun x => truncMap hn_m x = p)).image
                  (fun x => x.coeff ⟨n, hn_hi⟩)).card := Finset.card_le_card hsub
            _ ≤ f ⟨n, hn_hi⟩ := hf ⟨n, hn_hi⟩ hn_ge p
        have hstep_le : Bn1.card ≤ Bn.card * f ⟨n, hn_hi⟩ := by
          rw [hdecomp]
          calc
            ∑ p ∈ Bn, (Bn1.filter (fun z => step z = p)).card
                ≤ ∑ _p ∈ Bn, f ⟨n, hn_hi⟩ := Finset.sum_le_sum hfib
            _ = Bn.card * f ⟨n, hn_hi⟩ := by simp
        have hfilt_eq :
            Finset.univ.filter (fun k : Fin m => r₁ ≤ k.1 ∧ k.1 < n + 1) =
              insert ⟨n, hn_hi⟩ (Finset.univ.filter (fun k : Fin m => r₁ ≤ k.1 ∧ k.1 < n)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem :
            (⟨n, hn_hi⟩ : Fin m) ∉ Finset.univ.filter (fun k : Fin m => r₁ ≤ k.1 ∧ k.1 < n) := by
          simp
        rw [hfilt_eq, Finset.prod_insert hnotmem, mul_comm]
        exact le_trans hstep_le (Nat.mul_le_mul_right _ (ih hn_ge hn_m))
  have hm_eq : B.image (truncMap (le_rfl : m ≤ m)) = B := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hx; exact ⟨x, hx, rfl⟩
  have hfilt_m :
      Finset.univ.filter (fun k : Fin m => r₁ ≤ k.1 ∧ k.1 < m) =
        Finset.univ.filter (fun k : Fin m => r₁ ≤ k.1) := by
    ext k
    simp
  have hres := hind m hr₁ le_rfl
  rwa [hm_eq, hfilt_m] at hres

/-- Among any `W` consecutive integers starting at `v₀`, at least `W / 2` are not divisible by
`d ≥ 2`. -/
private lemma card_not_dvd_interval_ge {d : ℕ} (hd : 2 ≤ d) (v₀ W : ℕ) :
    W / 2 ≤ ((Finset.range W).filter (fun i => ¬ (d ∣ v₀ + i))).card := by
  let pick : Fin (W / 2) → ℕ := fun j =>
    if d ∣ v₀ + 2 * j.1 then 2 * j.1 + 1 else 2 * j.1
  have hmem : ∀ j : Fin (W / 2), pick j ∈ (Finset.range W).filter (fun i => ¬ (d ∣ v₀ + i)) := by
    intro j
    dsimp only [pick]
    split_ifs with hd0
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun hd1 => ?_⟩
      have h1 : d ∣ 1 := by
        have hsub : (v₀ + (2 * j.1 + 1)) - (v₀ + 2 * j.1) = 1 := by omega
        rw [← hsub]
        exact Nat.dvd_sub hd1 hd0
      have := Nat.le_of_dvd Nat.one_pos h1
      omega
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hd0⟩
  have hinj : Function.Injective pick := by
    intro j₁ j₂ heq
    dsimp only [pick] at heq
    apply Fin.ext
    split_ifs at heq <;> omega
  have hcard :
      (Finset.univ.image pick).card ≤ ((Finset.range W).filter (fun i => ¬ (d ∣ v₀ + i))).card :=
    Finset.card_le_card fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact hmem j
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

/-- Per-ball pruning bound in Case 1 (`2 ≤ d`): every `r₁`-ball fiber `B ⊆ S` has cardinality
at most `|D| ^ (m - r₁ - W / 2)`, where `r₁ := (L + 1) / 2 + r_*` and `W := L - r₁ - 2 * r_*`. -/
theorem cantor_proj_tree_ball_bound_of_two_le_d
    [Field F] [Fintype F] [DecidableEq F]
    (D : Finset F) {d : ℕ} (hd : 2 ≤ d) (E : Subfield F) (γ : Fˣ)
    {L r_star : ℕ} (hLm : L + 2 * r_star ≤ m) (hLr : 6 * r_star + 6 ≤ L)
    {x₁ x₂ : TruncPoly F m} (hx12 : polyVal (x₂ - x₁) ≤ r_star)
    {S : Finset (TruncPoly F m)} (hS_sub : S ⊆ cantorFinset D m)
    (hS_tree : isProjCrossRatioTree d E γ L r_star (by omega : r_star < m) x₁ x₂ S)
    (y : TruncPoly F (localSimilitudeRadius L r_star)) :
    let r₁ := localSimilitudeRadius L r_star
    let W := L - r₁ - 2 * r_star
    (S.filter (fun x => truncMap (by dsimp only [r₁, localSimilitudeRadius]; omega) x = y)).card ≤
      D.card ^ (m - r₁ - W / 2) := by
  intro r₁ W
  have hr₁_le : r₁ ≤ m := by dsimp only [r₁, localSimilitudeRadius]; omega
  set B := S.filter (fun x => truncMap hr₁_le x = y)
  by_cases hB_ne : B.Nonempty
  · obtain ⟨x₀, hx₀B⟩ := hB_ne
    have hx₀S : x₀ ∈ S := (Finset.mem_filter.mp hx₀B).1
    have hx₀_sep : x₀ ∈ sepDomain x₁ x₂ r_star := hS_tree.1 x₀ hx₀S
    have hx₀_tr : truncMap hr₁_le x₀ = y := (Finset.mem_filter.mp hx₀B).2
    have hB_ball : ∀ x ∈ B, r₁ ≤ polyVal (x - x₀) := by
      intro x hxB
      rw [le_polyVal_iff hr₁_le]
      intro j hj
      have hx_tr : truncMap hr₁_le x = truncMap hr₁_le x₀ :=
        (Finset.mem_filter.mp hxB).2.trans hx₀_tr.symm
      have hc := congrArg (fun p : TruncPoly F r₁ => p.coeff ⟨j.1, hj⟩) hx_tr
      rw [TruncPoly.sub_coeff, sub_eq_zero]
      simpa [truncMap] using hc
    set v_a := polyVal (x₀ - x₁)
    set v_b := polyVal (x₂ - x₀)
    set s := polyVal (x₂ - x₁) - min v_a v_b
    let I : Finset (Fin m) :=
      Finset.univ.filter (fun k : Fin m => r₁ + r_star ≤ k.1 ∧ k.1 < L - r_star)
    let I_forb : Finset (Fin m) :=
      I.filter (fun k => ¬ (d ∣ s + (k.1 - max v_a v_b)))
    let f : Fin m → ℕ := fun k => if k ∈ I_forb then 1 else D.card
    have hf : ∀ (k : Fin m) (hk : r₁ ≤ k.1) (p : TruncPoly F k.1),
        ((B.filter (fun x => truncMap (le_of_lt k.2) x = p)).image
          (fun x => x.coeff k)).card ≤ f k := by
      intro k hk p
      dsimp only [f]
      split_ifs with hk_forb
      · rcases Finset.mem_filter.mp hk_forb with ⟨hkI, hndvd⟩
        rcases Finset.mem_filter.mp hkI with ⟨_, hk_lo, hk_hi⟩
        rw [Finset.card_le_one]
        intro c₁ hc₁ c₂ hc₂
        rcases Finset.mem_image.mp hc₁ with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hc₂ with ⟨z, hz, rfl⟩
        rcases Finset.mem_filter.mp hx with ⟨hxB, hxp⟩
        rcases Finset.mem_filter.mp hz with ⟨hzB, hzp⟩
        by_contra hne
        have hagree : ∀ j : Fin m, j.1 < k.1 → (x - z).coeff j = 0 := by
          intro j hj
          have hc := congrArg (fun q : TruncPoly F k.1 => q.coeff ⟨j.1, hj⟩) (hxp.trans hzp.symm)
          rw [TruncPoly.sub_coeff, sub_eq_zero]
          simpa [truncMap] using hc
        have hlead := mobius_local_similitude_lead_coeff (by omega : 1 ≤ L) (by omega : r_star < L)
          hLm hx₀_sep hx12 (hB_ball x hxB) (hB_ball z hzB) (by omega : r₁ ≤ k.1) hk_hi hagree
        rcases hlead with ⟨hc₀_ne, hv'_lt, hv'_zero, hv'_eq⟩
        have hsub_ne : (x - z).coeff ⟨k.1, by omega⟩ ≠ 0 := by
          rw [TruncPoly.sub_coeff]
          exact sub_ne_zero.mpr hne
        have hcr_ne :
            ((crossRatioUnit r_star (by omega : r_star < m) x₁ x₂ x x₀).val -
              (crossRatioUnit r_star (by omega : r_star < m) x₁ x₂ z x₀).val).coeff
              ⟨s + (k.1 - max v_a v_b), by omega⟩ ≠ 0 := by
          rw [hv'_eq]
          exact mul_ne_zero hc₀_ne hsub_ne
        have hdvd := (hS_tree.2.2
          (crossRatioUnit r_star (by omega : r_star < m) x₁ x₂ x x₀).val
          (crossRatioUnit_mem_unitQuotientFinset _ (Finset.mem_filter.mp hxB).1 hx₀S)
          (crossRatioUnit r_star (by omega : r_star < m) x₁ x₂ z x₀).val
          (crossRatioUnit_mem_unitQuotientFinset _ (Finset.mem_filter.mp hzB).1 hx₀S)
          ⟨s + (k.1 - max v_a v_b), by omega⟩ hv'_lt hv'_zero hcr_ne).1
        exact hndvd hdvd
      · have hsub :
            (B.filter (fun x => truncMap (le_of_lt k.2) x = p)).image (fun x => x.coeff k) ⊆ D := by
          intro c hc
          rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
          have hxC : x ∈ cantorFinset D m := hS_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
          exact (Finset.mem_filter.mp hxC).2 k
        exact Finset.card_le_card hsub
    have hball_prod := ball_card_le_prod_digit_bounds hr₁_le
      (fun x hx => (Finset.mem_filter.mp hx).2) f hf
    set Tail := Finset.univ.filter (fun k : Fin m => r₁ ≤ k.1)
    have hTail_card : Tail.card = m - r₁ := by
      rw [← Finset.card_range (m - r₁)]
      refine Finset.card_bij (fun (k : Fin m) _ => k.1 - r₁) ?_ ?_ ?_
      · intro k hk
        have hkr := (Finset.mem_filter.mp hk).2
        exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := (Finset.mem_filter.mp hk₁).2
        have h2 := (Finset.mem_filter.mp hk₂).2
        exact Fin.ext (by omega)
      · intro i hi
        have him := Finset.mem_range.mp hi
        exact ⟨⟨r₁ + i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right r₁ i⟩,
          by dsimp only; omega⟩
    have hIforb_sub : I_forb ⊆ Tail := by
      intro k hk
      have hkI := (Finset.mem_filter.mp hk).1
      have hlo := (Finset.mem_filter.mp hkI).2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hprod_eq : ∏ k ∈ Tail, f k = D.card ^ (Tail.card - I_forb.card) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Tail (fun k => k ∈ I_forb)]
      have hf1 : Tail.filter (fun k => k ∈ I_forb) = I_forb := by
        ext k
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hIforb_sub h, h⟩⟩
      have hf2 : Tail.filter (fun k => k ∉ I_forb) = Tail \ I_forb := by
        ext k; simp
      rw [hf1, hf2]
      have hp1 : ∏ k ∈ I_forb, f k = 1 :=
        Finset.prod_eq_one fun k hk => by simp [f, hk]
      have hp2 : ∏ k ∈ Tail \ I_forb, f k = D.card ^ (Tail \ I_forb).card := by
        calc
          ∏ k ∈ Tail \ I_forb, f k
              = ∏ _k ∈ Tail \ I_forb, D.card :=
                Finset.prod_congr rfl fun k hk => by simp [f, (Finset.mem_sdiff.mp hk).2]
          _ = D.card ^ (Tail \ I_forb).card := by simp
      rw [hp1, one_mul, hp2, Finset.card_sdiff_of_subset hIforb_sub]
    -- Count `W / 2 ≤ I_forb.card` via the consecutive interval `[r₁ + r_*, L - r_*)`.
    have hW_half : W / 2 ≤ I_forb.card := by
      set v₀ := s + (r₁ + r_star - max v_a v_b)
      have hcnt := card_not_dvd_interval_ge hd v₀ W
      have hm0 : 0 < m := by omega
      let emb : ℕ → Fin m := fun i =>
        if h : r₁ + r_star + i < m then ⟨r₁ + r_star + i, h⟩ else ⟨0, hm0⟩
      have hinj :
          ((Finset.range W).filter (fun i => ¬ (d ∣ v₀ + i))).card ≤ I_forb.card := by
        refine Finset.card_le_card_of_injOn emb ?_ ?_
        · intro i hi
          rcases Finset.mem_filter.mp hi with ⟨hiW, hnd⟩
          have hi_lt : i < W := Finset.mem_range.mp hiW
          have hW_eq : r₁ + r_star + W = L - r_star := by
            dsimp only [W, r₁, localSimilitudeRadius]; omega
          have him : r₁ + r_star + i < m := by omega
          have hemb : emb i = ⟨r₁ + r_star + i, him⟩ := by simp [emb, him]
          rw [hemb]
          have hmemI : (⟨r₁ + r_star + i, him⟩ : Fin m) ∈ I :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
          refine Finset.mem_filter.mpr ⟨hmemI, ?_⟩
          have heq_v : s + ((⟨r₁ + r_star + i, him⟩ : Fin m).1 - max v_a v_b) = v₀ + i := by
            have := hx₀_sep.1; have := hx₀_sep.2
            dsimp only [v₀, r₁, localSimilitudeRadius]; omega
          rwa [heq_v]
        · intro i₁ hi₁ i₂ hi₂ heq
          have hi₁_lt : i₁ < W := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
          have hi₂_lt : i₂ < W := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
          have h1m : r₁ + r_star + i₁ < m := by
            dsimp only [W, r₁, localSimilitudeRadius] at hi₁_lt ⊢; omega
          have h2m : r₁ + r_star + i₂ < m := by
            dsimp only [W, r₁, localSimilitudeRadius] at hi₂_lt ⊢; omega
          have he1 : emb i₁ = ⟨r₁ + r_star + i₁, h1m⟩ := by simp [emb, h1m]
          have he2 : emb i₂ = ⟨r₁ + r_star + i₂, h2m⟩ := by simp [emb, h2m]
          rw [he1, he2] at heq
          have hv : r₁ + r_star + i₁ = r₁ + r_star + i₂ := congrArg Fin.val heq
          omega
      exact le_trans hcnt hinj
    rw [hprod_eq, hTail_card] at hball_prod
    have hDpos : 1 ≤ D.card := by
      have hx₀C : x₀ ∈ cantorFinset D m := hS_sub hx₀S
      have hm0 : 0 < m := by omega
      exact Finset.card_pos.mpr ⟨x₀.coeff ⟨0, hm0⟩, (Finset.mem_filter.mp hx₀C).2 ⟨0, hm0⟩⟩
    exact le_trans hball_prod (Nat.pow_le_pow_right hDpos (by omega))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB_ne, Finset.card_empty]
    exact Nat.zero_le _

/-- Per-ball pruning bound in Case 2 (`d = 1 ∧ E ≠ ⊤`): every `r₁`-ball fiber `B ⊆ S` has
cardinality at most `(|D| - 1) ^ W * |D| ^ (m - r₁ - W)`, where `r₁ := (L + 1) / 2 + r_*`
and `W := L - r₁ - 2 * r_*`. -/
theorem cantor_proj_tree_ball_bound_of_proper_subfield
    [Field F] [Fintype F] [DecidableEq F]
    (D : Finset F) (hD_affine : notInProperAffineSubfield D)
    {E : Subfield F} (hE : E ≠ ⊤) (γ : Fˣ)
    {L r_star : ℕ} (hLm : L + 2 * r_star ≤ m) (hLr : 6 * r_star + 6 ≤ L)
    {x₁ x₂ : TruncPoly F m} (hx12 : polyVal (x₂ - x₁) ≤ r_star)
    {S : Finset (TruncPoly F m)} (hS_sub : S ⊆ cantorFinset D m)
    (hS_tree : isProjCrossRatioTree 1 E γ L r_star (by omega : r_star < m) x₁ x₂ S)
    (y : TruncPoly F (localSimilitudeRadius L r_star)) :
    let r₁ := localSimilitudeRadius L r_star
    let W := L - r₁ - 2 * r_star
    (S.filter (fun x => truncMap (by dsimp only [r₁, localSimilitudeRadius]; omega) x = y)).card ≤
      (D.card - 1) ^ W * D.card ^ (m - r₁ - W) := by
  intro r₁ W
  have hr₁_le : r₁ ≤ m := by dsimp only [r₁, localSimilitudeRadius]; omega
  set B := S.filter (fun x => truncMap hr₁_le x = y)
  by_cases hB_ne : B.Nonempty
  · obtain ⟨x₀, hx₀B⟩ := hB_ne
    have hx₀S : x₀ ∈ S := (Finset.mem_filter.mp hx₀B).1
    have hx₀_sep : x₀ ∈ sepDomain x₁ x₂ r_star := hS_tree.1 x₀ hx₀S
    have hx₀_tr : truncMap hr₁_le x₀ = y := (Finset.mem_filter.mp hx₀B).2
    have hB_ball : ∀ x ∈ B, r₁ ≤ polyVal (x - x₀) := by
      intro x hxB
      rw [le_polyVal_iff hr₁_le]
      intro j hj
      have hx_tr : truncMap hr₁_le x = truncMap hr₁_le x₀ :=
        (Finset.mem_filter.mp hxB).2.trans hx₀_tr.symm
      have hc := congrArg (fun p : TruncPoly F r₁ => p.coeff ⟨j.1, hj⟩) hx_tr
      rw [TruncPoly.sub_coeff, sub_eq_zero]
      simpa [truncMap] using hc
    set v_a := polyVal (x₀ - x₁)
    set v_b := polyVal (x₂ - x₀)
    set s := polyVal (x₂ - x₁) - min v_a v_b
    let I : Finset (Fin m) :=
      Finset.univ.filter (fun k : Fin m => r₁ + r_star ≤ k.1 ∧ k.1 < L - r_star)
    let f : Fin m → ℕ := fun k => if k ∈ I then D.card - 1 else D.card
    have hf : ∀ (k : Fin m) (hk : r₁ ≤ k.1) (p : TruncPoly F k.1),
        ((B.filter (fun x => truncMap (le_of_lt k.2) x = p)).image
          (fun x => x.coeff k)).card ≤ f k := by
      intro k hk p
      set Dp := (B.filter (fun x => truncMap (le_of_lt k.2) x = p)).image (fun x => x.coeff k)
      have hDp_sub : Dp ⊆ D := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
        have hxC : x ∈ cantorFinset D m := hS_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
        exact (Finset.mem_filter.mp hxC).2 k
      dsimp only [f]
      split_ifs with hkI
      · by_cases hDp_ne : Dp.Nonempty
        · obtain ⟨a, ha⟩ := hDp_ne
          rcases Finset.mem_image.mp ha with ⟨z, hz, rfl⟩
          rcases Finset.mem_filter.mp hz with ⟨hzB, hzp⟩
          rcases Finset.mem_filter.mp hkI with ⟨_, hk_lo, hk_hi⟩
          have hc₀_ne :
              (mobiusDerivRatio (by omega : 1 ≤ L) hLm x₁ x₂ x₀ hx₀_sep).coeff
                ⟨s, by have := hx₀_sep.1; omega⟩ ≠ 0 :=
            (mobiusDerivRatio_val_and_lead (by omega : 1 ≤ L) (by omega : r_star < L)
              hLm hx₀_sep hx12).2.2.2
          let c₀_u : Fˣ := Units.mk0 _ hc₀_ne
          let v' : ℕ := s + (k.1 - max v_a v_b)
          let c_k : Fˣ := (γ⁻¹) ^ v' * c₀_u
          refine card_le_sub_one_of_affine_coset hD_affine hDp_sub hE (a := z.coeff k) (c := c_k) ?_
          intro d hd
          rcases Finset.mem_image.mp hd with ⟨x, hx, rfl⟩
          rcases Finset.mem_filter.mp hx with ⟨hxB, hxp⟩
          by_cases heq : x.coeff k = z.coeff k
          · rw [heq, sub_self, mul_zero]
            exact E.zero_mem
          · have hagree : ∀ j : Fin m, j.1 < k.1 → (x - z).coeff j = 0 := by
              intro j hj
              have hc := congrArg (fun q : TruncPoly F k.1 => q.coeff ⟨j.1, hj⟩) (hxp.trans hzp.symm)
              rw [TruncPoly.sub_coeff, sub_eq_zero]
              simpa [truncMap] using hc
            have hlead := mobius_local_similitude_lead_coeff (by omega : 1 ≤ L)
              (by omega : r_star < L) hLm hx₀_sep hx12 (hB_ball x hxB) (hB_ball z hzB)
              (by omega : r₁ ≤ k.1) hk_hi hagree
            rcases hlead with ⟨_, hv'_lt, hv'_zero, hv'_eq⟩
            have hsub_ne : (x - z).coeff ⟨k.1, by omega⟩ ≠ 0 := by
              rw [TruncPoly.sub_coeff]
              exact sub_ne_zero.mpr heq
            have hcr_ne :
                ((crossRatioUnit r_star (by omega : r_star < m) x₁ x₂ x x₀).val -
                  (crossRatioUnit r_star (by omega : r_star < m) x₁ x₂ z x₀).val).coeff
                  ⟨v', by omega⟩ ≠ 0 := by
              rw [hv'_eq]
              exact mul_ne_zero hc₀_ne hsub_ne
            have hmemE := (hS_tree.2.2
              (crossRatioUnit r_star (by omega : r_star < m) x₁ x₂ x x₀).val
              (crossRatioUnit_mem_unitQuotientFinset _ (Finset.mem_filter.mp hxB).1 hx₀S)
              (crossRatioUnit r_star (by omega : r_star < m) x₁ x₂ z x₀).val
              (crossRatioUnit_mem_unitQuotientFinset _ (Finset.mem_filter.mp hzB).1 hx₀S)
              ⟨v', by omega⟩ hv'_lt hv'_zero hcr_ne).2
            rw [Nat.div_one, hv'_eq] at hmemE
            have hval : (c_k : F) * (x.coeff k - z.coeff k) =
                ((γ⁻¹ : Fˣ) : F) ^ v' *
                  ((mobiusDerivRatio (by omega : 1 ≤ L) hLm x₁ x₂ x₀ hx₀_sep).coeff
                    ⟨s, by have := hx₀_sep.1; omega⟩ * (x - z).coeff ⟨k.1, by omega⟩) := by
              simp only [c_k, c₀_u, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0,
                TruncPoly.sub_coeff]
              ring
            rw [hval]
            exact hmemE
        · rw [Finset.not_nonempty_iff_eq_empty.mp hDp_ne, Finset.card_empty]
          exact Nat.zero_le _
      · exact Finset.card_le_card hDp_sub
    have hball_prod := ball_card_le_prod_digit_bounds hr₁_le
      (fun x hx => (Finset.mem_filter.mp hx).2) f hf
    set Tail := Finset.univ.filter (fun k : Fin m => r₁ ≤ k.1)
    have hTail_card : Tail.card = m - r₁ := by
      rw [← Finset.card_range (m - r₁)]
      refine Finset.card_bij (fun (k : Fin m) _ => k.1 - r₁) ?_ ?_ ?_
      · intro k hk
        have hkr := (Finset.mem_filter.mp hk).2
        exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := (Finset.mem_filter.mp hk₁).2
        have h2 := (Finset.mem_filter.mp hk₂).2
        exact Fin.ext (by omega)
      · intro i hi
        have him := Finset.mem_range.mp hi
        exact ⟨⟨r₁ + i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right r₁ i⟩,
          by dsimp only; omega⟩
    have hI_card : I.card = W := by
      rw [← Finset.card_range W]
      refine Finset.card_bij (fun (k : Fin m) _ => k.1 - (r₁ + r_star)) ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨_, hlo, hhi⟩
        exact Finset.mem_range.mpr (by dsimp only [W, r₁, localSimilitudeRadius] at *; omega)
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := (Finset.mem_filter.mp hk₁).2.1
        have h2 := (Finset.mem_filter.mp hk₂).2.1
        exact Fin.ext (by omega)
      · intro i hi
        have hiW := Finset.mem_range.mp hi
        have hW_eq : r₁ + r_star + W = L - r_star := by
          dsimp only [W, r₁, localSimilitudeRadius]; omega
        have him : r₁ + r_star + i < m := by omega
        refine ⟨⟨r₁ + r_star + i, him⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
          by dsimp only; omega⟩
    have hI_sub : I ⊆ Tail := by
      intro k hk
      have hlo := (Finset.mem_filter.mp hk).2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hprod_eq : ∏ k ∈ Tail, f k = (D.card - 1) ^ W * D.card ^ (m - r₁ - W) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Tail (fun k => k ∈ I)]
      have hf1 : Tail.filter (fun k => k ∈ I) = I := by
        ext k
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hI_sub h, h⟩⟩
      have hf2 : Tail.filter (fun k => k ∉ I) = Tail \ I := by
        ext k; simp
      rw [hf1, hf2]
      have hp1 : ∏ k ∈ I, f k = (D.card - 1) ^ W := by
        calc
          ∏ k ∈ I, f k = ∏ _k ∈ I, (D.card - 1) :=
            Finset.prod_congr rfl fun k hk => by simp [f, hk]
          _ = (D.card - 1) ^ I.card := by simp
          _ = (D.card - 1) ^ W := by rw [hI_card]
      have hp2 : ∏ k ∈ Tail \ I, f k = D.card ^ (m - r₁ - W) := by
        calc
          ∏ k ∈ Tail \ I, f k = ∏ _k ∈ Tail \ I, D.card :=
            Finset.prod_congr rfl fun k hk => by simp [f, (Finset.mem_sdiff.mp hk).2]
          _ = D.card ^ (Tail \ I).card := by simp
          _ = D.card ^ (m - r₁ - W) := by
            rw [Finset.card_sdiff_of_subset hI_sub, hTail_card, hI_card]
      rw [hp1, hp2]
    rwa [hprod_eq] at hball_prod
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB_ne, Finset.card_empty]
    exact Nat.zero_le _

/-- **Theorem 1.6(b) — Unified Strong Local-Similitude Pruning for Regular-Branching `C_D`**
(Referee Fixes #1, #2, #3):
Over an arbitrary finite field `F`, let `D : Finset F` satisfy `2 ≤ D.card` and
`notInProperAffineSubfield D`. For every admissible `(d, E, γ)` (`isAdmissibleTreeParam d E`),
every `L, r_*` with `L + 2 * r_* ≤ m` and `6 * r_* + 6 ≤ L`, every `x₁, x₂ : TruncPoly F m`
with `polyVal (x₂ - x₁) ≤ r_*`, and every `S ⊆ cantorFinset D m` satisfying
`isProjCrossRatioTree d E γ L r_* _ x₁ x₂ S`:
with `r₁ := (L + 1) / 2 + r_*` and `W := L - r₁ - 2 * r_*`,
`(S.card : ℝ) ≤ ((D.card - 1 : ℝ) / (D.card : ℝ)) ^ ((W - 1) / 2) * ((cantorFinset D m).card : ℝ)`. -/
theorem cantor_strong_proj_tree_pruning
    [Field F] [Fintype F] [DecidableEq F]
    (D : Finset F) (hD_card : 2 ≤ D.card) (hD_affine : notInProperAffineSubfield D)
    {d : ℕ} {E : Subfield F} (hadm : isAdmissibleTreeParam d E) (γ : Fˣ)
    {L r_star : ℕ} (hLm : L + 2 * r_star ≤ m) (hLr : 6 * r_star + 6 ≤ L)
    {x₁ x₂ : TruncPoly F m} (hx12 : polyVal (x₂ - x₁) ≤ r_star)
    {S : Finset (TruncPoly F m)} (hS_sub : S ⊆ cantorFinset D m)
    (hS_tree : isProjCrossRatioTree d E γ L r_star (by omega : r_star < m) x₁ x₂ S) :
    let r₁ := localSimilitudeRadius L r_star
    let W := L - r₁ - 2 * r_star
    (S.card : ℝ) ≤
      ((D.card - 1 : ℝ) / (D.card : ℝ)) ^ ((W - 1) / 2) * ((cantorFinset D m).card : ℝ) := by
  intro r₁ W
  have hr₁_le : r₁ ≤ m := by dsimp only [r₁, localSimilitudeRadius]; omega
  have hW_le : W ≤ m - r₁ := by dsimp only [W, r₁, localSimilitudeRadius]; omega
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast (by omega : 0 < D.card)
  have hD_ge2 : (2 : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hD_card
  have hratio_pos : (0 : ℝ) < ((D.card - 1 : ℝ) / (D.card : ℝ)) := by
    have : (0 : ℝ) < (D.card : ℝ) - 1 := by linarith
    exact div_pos this hD_pos
  have hratio_le1 : ((D.card - 1 : ℝ) / (D.card : ℝ)) ≤ 1 := by
    rw [div_le_one hD_pos]
    linarith
  have hballs_sub : S.image (truncMap hr₁_le) ⊆ cantorFinset D r₁ := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
    exact (Finset.mem_filter.mp (hS_sub hx)).2 ⟨j.1, lt_of_lt_of_le j.2 hr₁_le⟩
  have hballs_card : (S.image (truncMap hr₁_le)).card ≤ D.card ^ r₁ := by
    calc
      (S.image (truncMap hr₁_le)).card ≤ (cantorFinset D r₁).card :=
        Finset.card_le_card hballs_sub
      _ = D.card ^ r₁ := cantorFinset_card D r₁
  have hdecomp : S.card = ∑ y ∈ S.image (truncMap hr₁_le),
      (S.filter (fun x => truncMap hr₁_le x = y)).card :=
    Finset.card_eq_sum_card_image (truncMap hr₁_le) S
  rw [cantorFinset_card]
  rcases hadm with hd2 | ⟨rfl, hE⟩
  · -- Case 1: `2 ≤ d`
    have hS_nat : S.card ≤ D.card ^ (m - W / 2) := by
      rw [hdecomp]
      calc
        ∑ y ∈ S.image (truncMap hr₁_le),
            (S.filter (fun x => truncMap hr₁_le x = y)).card
            ≤ ∑ _y ∈ S.image (truncMap hr₁_le), D.card ^ (m - r₁ - W / 2) :=
              Finset.sum_le_sum fun y _ =>
                cantor_proj_tree_ball_bound_of_two_le_d D hd2 E γ hLm hLr hx12 hS_sub hS_tree y
        _ = (S.image (truncMap hr₁_le)).card * D.card ^ (m - r₁ - W / 2) := by simp
        _ ≤ D.card ^ r₁ * D.card ^ (m - r₁ - W / 2) :=
              Nat.mul_le_mul_right _ hballs_card
        _ = D.card ^ (r₁ + (m - r₁ - W / 2)) := (pow_add _ _ _).symm
        _ = D.card ^ (m - W / 2) := by
              congr 1
              omega
    have hS_real : (S.card : ℝ) ≤ (D.card : ℝ) ^ (m - W / 2) := by exact_mod_cast hS_nat
    have hpow_split : (D.card : ℝ) ^ (m - W / 2) =
        (1 / (D.card : ℝ)) ^ (W / 2) * (D.card : ℝ) ^ m := by
      have hm_eq : (m - W / 2) + W / 2 = m := by omega
      have hne : (D.card : ℝ) ^ (W / 2) ≠ 0 := pow_ne_zero _ hD_pos.ne'
      rw [one_div, inv_pow, mul_comm]
      conv_rhs => rw [← hm_eq, pow_add]
      field_simp [hne]
    have h1_le_ratio : (1 / (D.card : ℝ)) ≤ ((D.card - 1 : ℝ) / (D.card : ℝ)) := by
      exact div_le_div_of_nonneg_right (by linarith) hD_pos.le
    calc
      (S.card : ℝ) ≤ (D.card : ℝ) ^ (m - W / 2) := hS_real
      _ = (1 / (D.card : ℝ)) ^ (W / 2) * (D.card : ℝ) ^ m := hpow_split
      _ ≤ ((D.card - 1 : ℝ) / (D.card : ℝ)) ^ (W / 2) * (D.card : ℝ) ^ m := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hD_pos.le _)
            exact pow_le_pow_left₀ (by positivity) h1_le_ratio _
      _ ≤ ((D.card - 1 : ℝ) / (D.card : ℝ)) ^ ((W - 1) / 2) * (D.card : ℝ) ^ m := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hD_pos.le _)
            exact pow_le_pow_of_le_one hratio_pos.le hratio_le1 (by omega)
      _ = ((D.card - 1 : ℝ) / (D.card : ℝ)) ^ ((W - 1) / 2) * ((D.card ^ m : ℕ) : ℝ) := by
            push_cast; rfl
  · -- Case 2: `d = 1 ∧ E ≠ ⊤`
    have hS_nat : S.card ≤ (D.card - 1) ^ W * D.card ^ (m - W) := by
      rw [hdecomp]
      calc
        ∑ y ∈ S.image (truncMap hr₁_le),
            (S.filter (fun x => truncMap hr₁_le x = y)).card
            ≤ ∑ _y ∈ S.image (truncMap hr₁_le), (D.card - 1) ^ W * D.card ^ (m - r₁ - W) :=
              Finset.sum_le_sum fun y _ =>
                cantor_proj_tree_ball_bound_of_proper_subfield D hD_affine hE γ hLm hLr hx12
                  hS_sub hS_tree y
        _ = (S.image (truncMap hr₁_le)).card * ((D.card - 1) ^ W * D.card ^ (m - r₁ - W)) := by
              simp
        _ ≤ D.card ^ r₁ * ((D.card - 1) ^ W * D.card ^ (m - r₁ - W)) :=
              Nat.mul_le_mul_right _ hballs_card
        _ = (D.card - 1) ^ W * (D.card ^ r₁ * D.card ^ (m - r₁ - W)) := by ring
        _ = (D.card - 1) ^ W * D.card ^ (r₁ + (m - r₁ - W)) := by rw [pow_add]
        _ = (D.card - 1) ^ W * D.card ^ (m - W) := by
              congr 2
              omega
    have hS_real : (S.card : ℝ) ≤ ((D.card - 1 : ℝ) ^ W) * ((D.card : ℝ) ^ (m - W)) := by
      have hsub_cast : ((D.card - 1 : ℕ) : ℝ) = (D.card : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ D.card)
      have hcast : (S.card : ℝ) ≤ (((D.card - 1 : ℕ) : ℝ) ^ W) * ((D.card : ℝ) ^ (m - W)) := by
        exact_mod_cast hS_nat
      rwa [hsub_cast] at hcast
    have hpow_split :
        ((D.card - 1 : ℝ) ^ W) * ((D.card : ℝ) ^ (m - W)) =
          ((D.card - 1 : ℝ) / (D.card : ℝ)) ^ W * (D.card : ℝ) ^ m := by
      have hm_eq : (m - W) + W = m := by omega
      have hne : (D.card : ℝ) ^ W ≠ 0 := pow_ne_zero _ hD_pos.ne'
      rw [div_pow]
      conv_rhs => rw [← hm_eq, pow_add]
      field_simp [hne]
    calc
      (S.card : ℝ) ≤ ((D.card - 1 : ℝ) ^ W) * ((D.card : ℝ) ^ (m - W)) := hS_real
      _ = ((D.card - 1 : ℝ) / (D.card : ℝ)) ^ W * (D.card : ℝ) ^ m := hpow_split
      _ ≤ ((D.card - 1 : ℝ) / (D.card : ℝ)) ^ ((W - 1) / 2) * (D.card : ℝ) ^ m := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hD_pos.le _)
            exact pow_le_pow_of_le_one hratio_pos.le hratio_le1 (by omega)
      _ = ((D.card - 1 : ℝ) / (D.card : ℝ)) ^ ((W - 1) / 2) * ((D.card ^ m : ℕ) : ℝ) := by
            push_cast; rfl

/-- Mass-ratio avoidance formulation of Theorem 1.6(b):
for the uniform probability measure on `cantorFinset D m`, every projective cross-ratio tree
`S ⊆ cantorFinset D m` carries relative mass at most `((|D| - 1) / |D|)^((W - 1) / 2)`. -/
theorem cantor_digit_set_strong_proj_tree_avoidance
    [Field F] [Fintype F] [DecidableEq F]
    (D : Finset F) (hD_card : 2 ≤ D.card) (hD_affine : notInProperAffineSubfield D)
    {d : ℕ} {E : Subfield F} (hadm : isAdmissibleTreeParam d E) (γ : Fˣ)
    {L r_star : ℕ} (hLm : L + 2 * r_star ≤ m) (hLr : 6 * r_star + 6 ≤ L)
    {x₁ x₂ : TruncPoly F m} (hx12 : polyVal (x₂ - x₁) ≤ r_star)
    {S : Finset (TruncPoly F m)} (hS_sub : S ⊆ cantorFinset D m)
    (hS_tree : isProjCrossRatioTree d E γ L r_star (by omega : r_star < m) x₁ x₂ S) :
    let r₁ := localSimilitudeRadius L r_star
    let W := L - r₁ - 2 * r_star
    (S.card : ℝ) / ((cantorFinset D m).card : ℝ) ≤
      ((D.card - 1 : ℝ) / (D.card : ℝ)) ^ ((W - 1) / 2) := by
  intro r₁ W
  have hcard_pos : (0 : ℝ) < ((cantorFinset D m).card : ℝ) := by
    rw [cantorFinset_card]
    have hD_pos : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast (by omega : 0 < D.card)
    exact_mod_cast pow_pos (by omega : 0 < D.card) m
  rw [div_le_iff₀ hcard_pos]
  exact cantor_strong_proj_tree_pruning D hD_card hD_affine hadm γ hLm hLr hx12 hS_sub hS_tree

end CantorLocalSimilitudePruning

end CharpProjections
