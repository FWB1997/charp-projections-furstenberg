module

public import CharpSumProduct.SubHalfTreeBridge

/-!
# Obstruction Atlas for Discretized Projections and Furstenberg Sets over `𝔽_q((t))`

This module formalizes the finite-ring cores of Proposition 1.1 and Theorem 1.4 on
`CharpSumProduct.TruncPoly F m` (`F[[t]]/(t^m)`), reusing the existing `TruncPoly`,
`sharpSubring`, `subfieldSubalgebra`, and `isQuotientTwistedTree` APIs:

1. **Universal Proper-Subfield Ratio `≤ 1/2`** (`universal_proper_subfield_ratio_le_half`):
   For every prime `p`, finite field `F` of characteristic `p`, and proper subfield `E ≠ ⊤`,
   `[E : 𝔽_p] / [F : 𝔽_p] ≤ 1/2`.
2. **Exact Möbius Subfield Circle Projection Saturation**
   (`mobius_subfield_circle_projection_sharp`):
   On `R_d = F[[t^d]]/(t^m)`, the Möbius map `u ↦ u (1 + t u)⁻¹` and linear shear
   `(z₁, z₂) ↦ (z₁, z₂ - t z₁)` produce `X_mob`, `G_mob` with `|X_mob| = |R_d|`,
   `|G_mob| = |R_d|²`, and exact saturation `|π_x(G_mob)| = |R_d|` for every `x ∈ X_mob`.
3. **Exact Odd-Valuation 7 Escape of Multiplicative Quotient Trees**
   (`mobius_circle_escapes_Q2`, `mobius_circle_not_quotient_twisted_tree`):
   For every field `F` (arbitrary characteristic `p ≥ 2`) and every `m ≥ 8`, the four Möbius
   circle units `x₁, x₂, x₃, x₄` coming from `u₁ = 1`, `u₂ = 1 + t²`, `u₃ = 1 + t⁴`,
   `u₄ = (1 + t²)(1 + t⁴)` satisfy `x₁ x₂⁻¹ - x₃ x₄⁻¹ = -t⁷ + O(t⁸)` (valuation `7`,
   leading coefficient `-1 ≠ 0`), escaping `Q_{2, E, γ}(8)` for every subfield `E` and `γ : Fˣ`.
4. **Non-Monomial Closed Subring `𝔽_2[[t² + t³]]/(t^m)`**
   (`nonmonomial_f2_subring_card_and_projection`):
   The `𝔽_2`-span `R_nm` of `{(t² + t³)^k : 0 ≤ k < (m + 1) / 2}` is a genuine closed subring
   of `TruncPoly (ZMod 2) m` with exact cardinality `2 ^ ((m + 1) / 2)` and zero Bourgain
   expansion `|(R_nm × R_nm).image (p ↦ p.1 + x * p.2)| = |R_nm|` for every `x ∈ R_nm`.
5. **Truncated `R_d`-Module Progression Triples**
   (`truncated_module_triple_abc_and_furstenberg_failure`,
   `truncated_module_triple_abc_superhalf_example`,
   `truncated_module_triple_furstenberg_2s_sharp`):
   For `m = d * k_blocks` and `a₁, b ≥ 1` with `a₁ + b - 1 < d`, the residue-filtered sets
   `M₁, S_mod, M₂` achieve exact cardinalities `q^(a₁ k)`, `q^(b k)`, `q^((a₁ + b - 1) k)`,
   exact zero ABC sum-product expansion `M₂ + c · M₁ = M₂` for all `c ∈ S_mod` (even with
   `b / d > 1/2`), and exact Furstenberg saturation on `P = M₁ × M₂`, `L = S_mod × M₂`
   (including `a₁ = d - 1, b = 1` hitting `2s` at `s = 1 - 1/d, t = 1`).
-/

@[expose] public section

open CharpSumProduct
open scoped BigOperators

namespace CharpProjections

/-! ### Section 0: Shared Indeterminate `tShift` and Nilpotent-Unit Helpers -/

section TruncPolyHelpers

/-- The indeterminate `t ∈ F[[t]]/(t^m)` inside `TruncPoly F m`. -/
def tShift {F : Type*} [Zero F] [One F] {m : ℕ} : TruncPoly F m :=
  ⟨fun k => if k.1 = 1 then 1 else 0⟩

@[simp] lemma tShift_coeff {F : Type*} [Zero F] [One F] {m : ℕ} (k : Fin m) :
    (tShift (F := F) (m := m)).coeff k = if k.1 = 1 then 1 else 0 := rfl

lemma coeff_zero_mul {F : Type*} [CommRing F] {m : ℕ} (hm : 0 < m)
    (a b : TruncPoly F m) :
    (a * b).coeff ⟨0, hm⟩ = a.coeff ⟨0, hm⟩ * b.coeff ⟨0, hm⟩ := by
  rw [TruncPoly.mul_coeff]
  rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
  · rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
    · simp
    · intro j _ hj
      have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
      simp [hj0]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
    simp [hi0]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma coeff_zero_pow {F : Type*} [CommRing F] {m : ℕ} (hm : 0 < m)
    (a : TruncPoly F m) (n : ℕ) :
    (a ^ n).coeff ⟨0, hm⟩ = (a.coeff ⟨0, hm⟩) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, coeff_zero_mul hm, ih, pow_succ]

lemma coeff_zero_unit_inv {F : Type*} [CommRing F] {m : ℕ} (hm : 0 < m)
    (u : (TruncPoly F m)ˣ) (hu0 : u.val.coeff ⟨0, hm⟩ = 1) :
    ((u⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m).coeff ⟨0, hm⟩ = 1 := by
  have h1 : (((u⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m) * u.val).coeff ⟨0, hm⟩ = 1 := by
    rw [Units.inv_mul]
    simp
  rw [coeff_zero_mul hm, hu0, mul_one] at h1
  exact h1

lemma tShift_mul_coeff {F : Type*} [CommRing F] {m : ℕ} (a : TruncPoly F m) (k : Fin m) :
    (tShift * a).coeff k = if hk : 1 ≤ k.1 then a.coeff ⟨k.1 - 1, by omega⟩ else 0 := by
  rw [TruncPoly.mul_coeff]
  split_ifs with hk
  · have h1m : 1 < m := by omega
    rw [Finset.sum_eq_single (⟨1, h1m⟩ : Fin m)]
    · rw [Finset.sum_eq_single (⟨k.1 - 1, by omega⟩ : Fin m)]
      · have hsum : 1 + (k.1 - 1) = k.1 := by omega
        simp [tShift, hsum]
      · intro j _ hjne
        have hne : 1 + j.1 ≠ k.1 := fun h => hjne (Fin.ext (by dsimp; omega))
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro i _ hi1
      refine Finset.sum_eq_zero fun j _ => ?_
      have hi : i.1 ≠ 1 := fun h => hi1 (Fin.ext h)
      simp [tShift, hi]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hsum
    · have hi : i.1 ≠ 1 := by omega
      simp [tShift, hi]
    · rfl

lemma tShift_pow_coeff {F : Type*} [CommRing F] {m : ℕ} (r : ℕ) (k : Fin m) :
    ((tShift : TruncPoly F m) ^ r).coeff k = if k.1 = r then 1 else 0 := by
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', tShift_mul_coeff]
    by_cases hk : 1 ≤ k.1
    · simp only [hk, ↓reduceDIte, ih]
      split_ifs <;> first | rfl | omega
    · have hne : k.1 ≠ r + 1 := by omega
      simp [hk, hne]

lemma tShift_pow_eq_zero {F : Type*} [CommRing F] {m : ℕ} {r : ℕ} (hr : m ≤ r) :
    (tShift : TruncPoly F m) ^ r = 0 := by
  ext k
  rw [tShift_pow_coeff, TruncPoly.zero_coeff]
  have hne : k.1 ≠ r := by omega
  simp [hne]

lemma tShift_mul_pow_eq_zero {F : Type*} [CommRing F] {m : ℕ} (a : TruncPoly F m) :
    (tShift * a) ^ m = 0 := by
  rw [mul_pow, tShift_pow_eq_zero le_rfl, zero_mul]

private lemma one_sub_mul_geom_sum {R : Type*} [CommRing R] (y : R) (n : ℕ) :
    (1 - y) * (∑ i ∈ Finset.range n, y ^ i) = 1 - y ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Explicit unit `1 - y` in `TruncPoly F m` whenever `y ^ m = 0`. -/
def oneSubNilpotentUnit {F : Type*} [CommRing F] {m : ℕ}
    (y : TruncPoly F m) (hy : y ^ m = 0) : (TruncPoly F m)ˣ where
  val := 1 - y
  inv := ∑ i ∈ Finset.range m, y ^ i
  val_inv := by
    rw [one_sub_mul_geom_sum, hy, sub_zero]
  inv_val := by
    rw [mul_comm, one_sub_mul_geom_sum, hy, sub_zero]

@[simp] lemma oneSubNilpotentUnit_val {F : Type*} [CommRing F] {m : ℕ}
    (y : TruncPoly F m) (hy : y ^ m = 0) :
    ((oneSubNilpotentUnit y hy : (TruncPoly F m)ˣ) : TruncPoly F m) = 1 - y := rfl

end TruncPolyHelpers

/-! ### Section 1: Universal Proper-Subfield Ratio `≤ 1/2` -/

section UniversalProperSubfieldRatio

/-- **Universal Proper-Subfield Ratio Bound**:
For every prime `p`, finite field `F` of characteristic `p`, and proper subfield `E ≠ ⊤`,
`[E : 𝔽_p] / [F : 𝔽_p] ≤ 1/2`. -/
theorem universal_proper_subfield_ratio_le_half
    (p : ℕ) [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (E : Subfield F) (hE : E ≠ ⊤) :
    ((Module.finrank (ZMod p) (subfieldSubalgebra p E) : ℝ) /
      (Module.finrank (ZMod p) F : ℝ)) ≤ 1 / 2 := by
  have htower := finrank_subfield_mul_finrank_eq p E
  have h2 : 2 ≤ Module.finrank E F := (subfield_ne_top_iff_two_le_finrank E).mp hE
  have hmul : 2 * Module.finrank (ZMod p) (subfieldSubalgebra p E) ≤ Module.finrank (ZMod p) F := by
    rw [← htower]
    calc
      2 * Module.finrank (ZMod p) (subfieldSubalgebra p E)
          = Module.finrank (ZMod p) (subfieldSubalgebra p E) * 2 := by ring
      _ ≤ Module.finrank (ZMod p) (subfieldSubalgebra p E) * Module.finrank E F :=
            Nat.mul_le_mul_left _ h2
  have hmul_r :
      2 * (Module.finrank (ZMod p) (subfieldSubalgebra p E) : ℝ) ≤
        (Module.finrank (ZMod p) F : ℝ) := by
    exact_mod_cast hmul
  have hf_pos : (0 : ℝ) < (Module.finrank (ZMod p) F : ℝ) :=
    Nat.cast_pos.mpr Module.finrank_pos
  rw [div_le_div_iff₀ hf_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

end UniversalProperSubfieldRatio

/-! ### Section 2: Exact Möbius Subfield Circle Projection Saturation -/

section MobiusSubfieldCircle

/-- The finite subring `R_d = {x : TruncPoly F m | ∀ j, ¬ (d ∣ j) → x.coeff j = 0}`
as a `Finset (TruncPoly F m)`. -/
def subringRdFinset {F : Type*} [Zero F] [Fintype F] [DecidableEq F] {m : ℕ} (d : ℕ) :
    Finset (TruncPoly F m) :=
  Finset.univ.filter (fun x : TruncPoly F m => ∀ j : Fin m, ¬ (d ∣ j.1) → x.coeff j = 0)

lemma mem_subringRdFinset_iff_sharpSubring {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {m : ℕ} (d : ℕ) {x : TruncPoly F m} :
    x ∈ subringRdFinset (F := F) (m := m) d ↔ x ∈ sharpSubring (F := F) (m := m) d := by
  simp [subringRdFinset, sharpSubring]

/-- The Möbius denominator `1 + t u` in `TruncPoly F m`. -/
def mobiusDenom {F : Type*} [CommRing F] {m : ℕ} (u : TruncPoly F m) : TruncPoly F m :=
  1 + tShift * u

/-- The Möbius denominator `1 + t u` packaged as a unit in `(TruncPoly F m)ˣ`. -/
def mobiusDenomUnit {F : Type*} [CommRing F] {m : ℕ} (u : TruncPoly F m) :
    (TruncPoly F m)ˣ :=
  oneSubNilpotentUnit (-(tShift * u)) (by
    rw [neg_pow, tShift_mul_pow_eq_zero, mul_zero])

lemma mobiusDenomUnit_val {F : Type*} [CommRing F] {m : ℕ} (u : TruncPoly F m) :
    ((mobiusDenomUnit u : (TruncPoly F m)ˣ) : TruncPoly F m) = mobiusDenom u := by
  change 1 - (-(tShift * u)) = 1 + tShift * u
  ring

/-- The inverse Möbius denominator `1 - t x` packaged as a unit in `(TruncPoly F m)ˣ`. -/
def mobiusInvDenomUnit {F : Type*} [CommRing F] {m : ℕ} (x : TruncPoly F m) :
    (TruncPoly F m)ˣ :=
  oneSubNilpotentUnit (tShift * x) (tShift_mul_pow_eq_zero x)

lemma mobiusInvDenomUnit_val {F : Type*} [CommRing F] {m : ℕ} (x : TruncPoly F m) :
    ((mobiusInvDenomUnit x : (TruncPoly F m)ˣ) : TruncPoly F m) = 1 - tShift * x := rfl

/-- The Möbius map `u ↦ u (1 + t u)⁻¹` on `TruncPoly F m`. -/
def mobiusT {F : Type*} [CommRing F] {m : ℕ} (u : TruncPoly F m) : TruncPoly F m :=
  u * ((mobiusDenomUnit u)⁻¹ : (TruncPoly F m)ˣ)

/-- The inverse Möbius map `x ↦ x (1 - t x)⁻¹` on `TruncPoly F m`. -/
def mobiusTInv {F : Type*} [CommRing F] {m : ℕ} (x : TruncPoly F m) : TruncPoly F m :=
  x * ((mobiusInvDenomUnit x)⁻¹ : (TruncPoly F m)ˣ)

/-- The Möbius map restricted to units `(TruncPoly F m)ˣ → (TruncPoly F m)ˣ`. -/
def mobiusTUnit {F : Type*} [CommRing F] {m : ℕ} (u : (TruncPoly F m)ˣ) :
    (TruncPoly F m)ˣ :=
  u * (mobiusDenomUnit u.val)⁻¹

lemma mobiusTUnit_val {F : Type*} [CommRing F] {m : ℕ} (u : (TruncPoly F m)ˣ) :
    ((mobiusTUnit u : (TruncPoly F m)ˣ) : TruncPoly F m) = mobiusT u.val := rfl

/-- The linear shear `(z₁, z₂) ↦ (z₁, z₂ - t z₁)` on `TruncPoly F m × TruncPoly F m`. -/
def shearL {F : Type*} [CommRing F] {m : ℕ}
    (p : TruncPoly F m × TruncPoly F m) : TruncPoly F m × TruncPoly F m :=
  (p.1, p.2 - tShift * p.1)

lemma mobiusTInv_mobiusT {F : Type*} [CommRing F] {m : ℕ} (u : TruncPoly F m) :
    mobiusTInv (mobiusT u) = u := by
  set x := mobiusT u
  set d := mobiusDenomUnit u
  set e := mobiusInvDenomUnit x
  have hxd : x * (d : TruncPoly F m) = u := by
    change (u * ((d⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m)) * (d : TruncPoly F m) = u
    rw [mul_assoc, Units.inv_mul, mul_one]
  have hux : u * (e : TruncPoly F m) = x := by
    rw [mobiusInvDenomUnit_val]
    have hd : (d : TruncPoly F m) = 1 + tShift * u := mobiusDenomUnit_val u
    rw [hd] at hxd
    calc
      u * (1 - tShift * x) = u - tShift * u * x := by ring
      _ = x * (1 + tShift * u) - tShift * u * x := by rw [hxd]
      _ = x := by ring
  change x * ((e⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m) = u
  rw [← hux, mul_assoc, Units.mul_inv, mul_one]

lemma mobiusT_injective {F : Type*} [CommRing F] {m : ℕ} :
    Function.Injective (mobiusT (F := F) (m := m)) :=
  Function.LeftInverse.injective mobiusTInv_mobiusT

lemma shearL_injective {F : Type*} [CommRing F] {m : ℕ} :
    Function.Injective (shearL (F := F) (m := m)) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h1 : a₁ = a₂ := congrArg Prod.fst h
  have h2 : b₁ - tShift * a₁ = b₂ - tShift * a₂ := congrArg Prod.snd h
  subst h1
  exact Prod.ext rfl (sub_left_inj.mp h2)

/-- **Exact Möbius Subfield Circle Projection Saturation**:
For any finite field `F`, `d ≥ 2`, `m ≥ 1`, let `R_d = subringRdFinset d`,
`X_mob = R_d.image mobiusT`, and `G_mob = (R_d ×ˢ R_d).image shearL`. Then:
(a) `X_mob.card = R_d.card`;
(b) `G_mob.card = R_d.card ^ 2`;
(c) for every `x ∈ X_mob`, `(G_mob.image (fun p => p.1 + x * p.2)).card = R_d.card`
    (exact zero Bourgain expansion `|π_x(G_mob)|² = |G_mob|`). -/
theorem mobius_subfield_circle_projection_sharp
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d m : ℕ} (_hd : 2 ≤ d) (_hm : 1 ≤ m) :
    let R_d : Finset (TruncPoly F m) := subringRdFinset d
    let X_mob : Finset (TruncPoly F m) := R_d.image mobiusT
    let G_mob : Finset (TruncPoly F m × TruncPoly F m) := (R_d ×ˢ R_d).image shearL
    X_mob.card = R_d.card ∧
    G_mob.card = R_d.card ^ 2 ∧
    (∀ x ∈ X_mob, (G_mob.image (fun p => p.1 + x * p.2)).card = R_d.card) := by
  intro R_d X_mob G_mob
  have hX : X_mob.card = R_d.card := Finset.card_image_of_injective R_d mobiusT_injective
  have hG : G_mob.card = R_d.card ^ 2 := by
    rw [Finset.card_image_of_injective _ shearL_injective, Finset.card_product, sq]
  refine ⟨hX, hG, ?_⟩
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨u, huRd, rfl⟩
  set du : (TruncPoly F m)ˣ := mobiusDenomUnit u
  have hproj_eq : ∀ z₁ z₂ : TruncPoly F m,
      (shearL (z₁, z₂)).1 + mobiusT u * (shearL (z₁, z₂)).2 =
        ((du⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m) * (z₁ + u * z₂) := by
    intro z₁ z₂
    have hmul :
        (du : TruncPoly F m) * ((shearL (z₁, z₂)).1 + mobiusT u * (shearL (z₁, z₂)).2) =
          z₁ + u * z₂ := by
      have hdu_mob : (du : TruncPoly F m) * mobiusT u = u := by
        change (du : TruncPoly F m) * (u * ((du⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m)) = u
        rw [mul_left_comm, Units.mul_inv, mul_one]
      have hdu_val : (du : TruncPoly F m) = 1 + tShift * u := mobiusDenomUnit_val u
      calc
        (du : TruncPoly F m) * (z₁ + mobiusT u * (z₂ - tShift * z₁))
            = (du : TruncPoly F m) * z₁ + ((du : TruncPoly F m) * mobiusT u) * (z₂ - tShift * z₁) := by
              ring
        _ = (1 + tShift * u) * z₁ + u * (z₂ - tShift * z₁) := by rw [hdu_mob, hdu_val]
        _ = z₁ + u * z₂ := by ring
    calc
      (shearL (z₁, z₂)).1 + mobiusT u * (shearL (z₁, z₂)).2
          = ((du⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m) *
              ((du : TruncPoly F m) * ((shearL (z₁, z₂)).1 + mobiusT u * (shearL (z₁, z₂)).2)) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ((du⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m) * (z₁ + u * z₂) := by rw [hmul]
  have himage_eq :
      G_mob.image (fun p => p.1 + mobiusT u * p.2) =
        R_d.image (fun w => ((du⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m) * w) := by
    ext y
    simp only [G_mob, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨_, ⟨⟨z₁, z₂⟩, ⟨hz₁, hz₂⟩, rfl⟩, rfl⟩
      refine ⟨z₁ + u * z₂, ?_, (hproj_eq z₁ z₂).symm⟩
      rw [mem_subringRdFinset_iff_sharpSubring] at huRd hz₁ hz₂ ⊢
      exact (sharpSubring d).add_mem hz₁ (mul_mem_sharpSubring d huRd hz₂)
    · rintro ⟨w, hw, rfl⟩
      have h0 : (0 : TruncPoly F m) ∈ R_d := by
        rw [mem_subringRdFinset_iff_sharpSubring]
        exact (sharpSubring d).zero_mem
      refine ⟨shearL (w, 0), ⟨(w, 0), ⟨hw, h0⟩, rfl⟩, ?_⟩
      rw [hproj_eq w 0, mul_zero, add_zero]
  rw [himage_eq]
  refine Finset.card_image_of_injective R_d ?_
  intro w₁ w₂ h
  have h' := congrArg (fun z => (du : TruncPoly F m) * z) h
  simpa [← mul_assoc, Units.mul_inv] using h'

end MobiusSubfieldCircle

/-! ### Section 3: Exact Odd-Valuation 7 Escape of Multiplicative Quotient Trees -/

section OddValuationSevenEscape

/-- The four unit inputs `u₁ = 1`, `u₂ = 1 + t²`, `u₃ = 1 + t⁴`, `u₄ = (1 + t²)(1 + t⁴)`
in `(TruncPoly F m)ˣ` (all lying in `R_2ˣ`). -/
def mobiusWitnessU1 {F : Type*} [CommRing F] {m : ℕ} : (TruncPoly F m)ˣ := 1

def mobiusWitnessU2 {F : Type*} [CommRing F] {m : ℕ} : (TruncPoly F m)ˣ :=
  oneSubNilpotentUnit (-(tShift ^ 2)) (by
    rw [neg_pow, ← pow_mul, tShift_pow_eq_zero (by omega), mul_zero])

def mobiusWitnessU3 {F : Type*} [CommRing F] {m : ℕ} : (TruncPoly F m)ˣ :=
  oneSubNilpotentUnit (-(tShift ^ 4)) (by
    rw [neg_pow, ← pow_mul, tShift_pow_eq_zero (by omega), mul_zero])

def mobiusWitnessU4 {F : Type*} [CommRing F] {m : ℕ} : (TruncPoly F m)ˣ :=
  mobiusWitnessU2 * mobiusWitnessU3

lemma mobiusWitnessU1_val {F : Type*} [CommRing F] {m : ℕ} :
    ((mobiusWitnessU1 (F := F) (m := m) : (TruncPoly F m)ˣ) : TruncPoly F m) = 1 := rfl

lemma mobiusWitnessU2_val {F : Type*} [CommRing F] {m : ℕ} :
    ((mobiusWitnessU2 (F := F) (m := m) : (TruncPoly F m)ˣ) : TruncPoly F m) = 1 + tShift ^ 2 := by
  change 1 - (-(tShift ^ 2)) = 1 + tShift ^ 2
  ring

lemma mobiusWitnessU3_val {F : Type*} [CommRing F] {m : ℕ} :
    ((mobiusWitnessU3 (F := F) (m := m) : (TruncPoly F m)ˣ) : TruncPoly F m) = 1 + tShift ^ 4 := by
  change 1 - (-(tShift ^ 4)) = 1 + tShift ^ 4
  ring

lemma mobiusWitnessU4_val {F : Type*} [CommRing F] {m : ℕ} :
    ((mobiusWitnessU4 (F := F) (m := m) : (TruncPoly F m)ˣ) : TruncPoly F m) =
      (1 + tShift ^ 2) * (1 + tShift ^ 4) := by
  rw [mobiusWitnessU4, Units.val_mul, mobiusWitnessU2_val, mobiusWitnessU3_val]

lemma mobiusWitnessU_mem_sharpSubring2 {F : Type*} [CommRing F] {m : ℕ} :
    (mobiusWitnessU1 (F := F) (m := m) : TruncPoly F m) ∈ sharpSubring (F := F) (m := m) 2 ∧
    (mobiusWitnessU2 (F := F) (m := m) : TruncPoly F m) ∈ sharpSubring (F := F) (m := m) 2 ∧
    (mobiusWitnessU3 (F := F) (m := m) : TruncPoly F m) ∈ sharpSubring (F := F) (m := m) 2 ∧
    (mobiusWitnessU4 (F := F) (m := m) : TruncPoly F m) ∈ sharpSubring (F := F) (m := m) 2 := by
  have ht2 : (tShift (F := F) (m := m)) ^ 2 ∈ sharpSubring (F := F) (m := m) 2 := by
    intro j hj
    rw [tShift_pow_coeff]
    have hne : j.1 ≠ 2 := by
      intro h
      apply hj
      rw [h]
    simp [hne]
  have ht4 : (tShift (F := F) (m := m)) ^ 4 ∈ sharpSubring (F := F) (m := m) 2 := by
    intro j hj
    rw [tShift_pow_coeff]
    have hne : j.1 ≠ 4 := by
      intro h
      apply hj
      rw [h]
      decide
    simp [hne]
  have h1 : (mobiusWitnessU1 (F := F) (m := m) : TruncPoly F m) ∈ sharpSubring (F := F) (m := m) 2 :=
    one_mem_sharpSubring 2
  have h2 : (mobiusWitnessU2 (F := F) (m := m) : TruncPoly F m) ∈ sharpSubring (F := F) (m := m) 2 := by
    rw [mobiusWitnessU2_val]
    exact (sharpSubring 2).add_mem (one_mem_sharpSubring 2) ht2
  have h3 : (mobiusWitnessU3 (F := F) (m := m) : TruncPoly F m) ∈ sharpSubring (F := F) (m := m) 2 := by
    rw [mobiusWitnessU3_val]
    exact (sharpSubring 2).add_mem (one_mem_sharpSubring 2) ht4
  have h4 : (mobiusWitnessU4 (F := F) (m := m) : TruncPoly F m) ∈ sharpSubring (F := F) (m := m) 2 := by
    rw [mobiusWitnessU4_val, ← mobiusWitnessU2_val, ← mobiusWitnessU3_val]
    exact mul_mem_sharpSubring 2 h2 h3
  exact ⟨h1, h2, h3, h4⟩

/-- The four Möbius circle witness units `xᵢ = mobiusTUnit uᵢ` in `(TruncPoly F m)ˣ`. -/
def mobiusWitnessX1 {F : Type*} [CommRing F] {m : ℕ} : (TruncPoly F m)ˣ :=
  mobiusTUnit mobiusWitnessU1

def mobiusWitnessX2 {F : Type*} [CommRing F] {m : ℕ} : (TruncPoly F m)ˣ :=
  mobiusTUnit mobiusWitnessU2

def mobiusWitnessX3 {F : Type*} [CommRing F] {m : ℕ} : (TruncPoly F m)ˣ :=
  mobiusTUnit mobiusWitnessU3

def mobiusWitnessX4 {F : Type*} [CommRing F] {m : ℕ} : (TruncPoly F m)ˣ :=
  mobiusTUnit mobiusWitnessU4

/-- **Exact Odd-Valuation 7 Algebraic Identity**:
For ANY field `F` (arbitrary characteristic `p ≥ 2`, any `q = p^f`) and ANY `m ≥ 8`,
the quotient difference `x₁ x₂⁻¹ - x₃ x₄⁻¹` vanishes identically below degree `7` and has
degree-`7` coefficient `-1 ≠ 0`. -/
theorem mobius_circle_escapes_Q2
    {F : Type*} [Field F] {m : ℕ} (hm : 8 ≤ m) :
    let x₁ : (TruncPoly F m)ˣ := mobiusWitnessX1
    let x₂ : (TruncPoly F m)ˣ := mobiusWitnessX2
    let x₃ : (TruncPoly F m)ˣ := mobiusWitnessX3
    let x₄ : (TruncPoly F m)ˣ := mobiusWitnessX4
    let Δ : TruncPoly F m :=
      ((x₁ * x₂⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m) -
        ((x₃ * x₄⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m)
    (∀ j : Fin m, j.1 < 7 → Δ.coeff j = 0) ∧
    Δ.coeff ⟨7, by omega⟩ = -1 ∧
    Δ.coeff ⟨7, by omega⟩ ≠ 0 := by
  intro x₁ x₂ x₃ x₄ Δ
  set u₁ : (TruncPoly F m)ˣ := mobiusWitnessU1
  set u₂ : (TruncPoly F m)ˣ := mobiusWitnessU2
  set u₃ : (TruncPoly F m)ˣ := mobiusWitnessU3
  set u₄ : (TruncPoly F m)ˣ := mobiusWitnessU4
  set d₁ : (TruncPoly F m)ˣ := mobiusDenomUnit u₁.val
  set d₂ : (TruncPoly F m)ˣ := mobiusDenomUnit u₂.val
  set d₃ : (TruncPoly F m)ˣ := mobiusDenomUnit u₃.val
  set d₄ : (TruncPoly F m)ˣ := mobiusDenomUnit u₄.val
  set W : (TruncPoly F m)ˣ := u₂ * d₁ * d₃
  have hterm1 : (W : TruncPoly F m) * ((x₁ * x₂⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m) =
      (d₃ : TruncPoly F m) * (d₂ : TruncPoly F m) := by
    have hunit : W * (x₁ * x₂⁻¹) = d₃ * d₂ := by
      have hx1 : x₁ = d₁⁻¹ := by
        change mobiusWitnessU1 * d₁⁻¹ = d₁⁻¹
        rw [mobiusWitnessU1, one_mul]
      have hx2 : x₂ = u₂ * d₂⁻¹ := rfl
      rw [hx1, hx2, mul_inv, inv_inv]
      calc
        u₂ * d₁ * d₃ * (d₁⁻¹ * (u₂⁻¹ * d₂))
            = (u₂ * u₂⁻¹) * (d₁ * d₁⁻¹) * (d₃ * d₂) := by ac_rfl
        _ = d₃ * d₂ := by simp
    simpa [Units.val_mul] using congrArg Units.val hunit
  have hterm2 : (W : TruncPoly F m) * ((x₃ * x₄⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m) =
      (d₁ : TruncPoly F m) * (d₄ : TruncPoly F m) := by
    have hunit : W * (x₃ * x₄⁻¹) = d₁ * d₄ := by
      have hx3 : x₃ = u₃ * d₃⁻¹ := rfl
      have hx4 : x₄ = (u₂ * u₃) * d₄⁻¹ := rfl
      rw [hx3, hx4, mul_inv, mul_inv, inv_inv]
      calc
        u₂ * d₁ * d₃ * (u₃ * d₃⁻¹ * (u₂⁻¹ * u₃⁻¹ * d₄))
            = (u₂ * u₂⁻¹) * (u₃ * u₃⁻¹) * (d₃ * d₃⁻¹) * (d₁ * d₄) := by ac_rfl
        _ = d₁ * d₄ := by simp
    simpa [Units.val_mul] using congrArg Units.val hunit
  have hWΔ : (W : TruncPoly F m) * Δ = -(tShift ^ 7) := by
    dsimp only [Δ]
    rw [mul_sub, hterm1, hterm2]
    have hd1 : (d₁ : TruncPoly F m) = 1 + tShift := by
      rw [mobiusDenomUnit_val, mobiusDenom, mobiusWitnessU1_val, mul_one]
    have hd2 : (d₂ : TruncPoly F m) = 1 + tShift * (1 + tShift ^ 2) := by
      rw [mobiusDenomUnit_val, mobiusDenom, mobiusWitnessU2_val]
    have hd3 : (d₃ : TruncPoly F m) = 1 + tShift * (1 + tShift ^ 4) := by
      rw [mobiusDenomUnit_val, mobiusDenom, mobiusWitnessU3_val]
    have hd4 : (d₄ : TruncPoly F m) = 1 + tShift * ((1 + tShift ^ 2) * (1 + tShift ^ 4)) := by
      rw [mobiusDenomUnit_val, mobiusDenom, mobiusWitnessU4_val]
    rw [hd1, hd2, hd3, hd4]
    ring
  have hΔ_eq : Δ = ((W⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m) * (-(tShift ^ 7)) := by
    calc
      Δ = ((W⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m) * ((W : TruncPoly F m) * Δ) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ((W⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m) * (-(tShift ^ 7)) := by rw [hWΔ]
  have hm0 : 0 < m := by omega
  have hW0 : (W : TruncPoly F m).coeff ⟨0, hm0⟩ = 1 := by
    have hu2_0 : (u₂ : TruncPoly F m).coeff ⟨0, hm0⟩ = 1 := by
      rw [mobiusWitnessU2_val, TruncPoly.add_coeff, TruncPoly.one_coeff, tShift_pow_coeff]
      simp
    have hd1_0 : (d₁ : TruncPoly F m).coeff ⟨0, hm0⟩ = 1 := by
      rw [mobiusDenomUnit_val, mobiusDenom, TruncPoly.add_coeff, TruncPoly.one_coeff, tShift_mul_coeff]
      simp
    have hd3_0 : (d₃ : TruncPoly F m).coeff ⟨0, hm0⟩ = 1 := by
      rw [mobiusDenomUnit_val, mobiusDenom, TruncPoly.add_coeff, TruncPoly.one_coeff, tShift_mul_coeff]
      simp
    change (((u₂ : TruncPoly F m) * (d₁ : TruncPoly F m)) * (d₃ : TruncPoly F m)).coeff ⟨0, hm0⟩ = 1
    rw [coeff_zero_mul hm0, coeff_zero_mul hm0, hu2_0, hd1_0, hd3_0, mul_one, mul_one]
  have hWinv0 : ((W⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m).coeff ⟨0, hm0⟩ = 1 :=
    coeff_zero_unit_inv hm0 W hW0
  have hneg7_lt : ∀ j : Fin m, j.1 < 7 → (-(tShift (F := F) (m := m) ^ 7)).coeff j = 0 := by
    intro j hj
    rw [TruncPoly.neg_coeff, tShift_pow_coeff]
    have hne : j.1 ≠ 7 := by omega
    simp [hne]
  have hneg7_at : (-(tShift (F := F) (m := m) ^ 7)).coeff ⟨7, by omega⟩ = -1 := by
    rw [TruncPoly.neg_coeff, tShift_pow_coeff]
    simp
  have hlt : ∀ j : Fin m, j.1 < 7 → Δ.coeff j = 0 := by
    intro j hj
    rw [hΔ_eq]
    exact coeff_mul_eq_zero_of_lower_zero (s := 0) (k := 7)
      (fun _ hi => by omega) hneg7_lt j (by simpa using hj)
  have hat : Δ.coeff ⟨7, by omega⟩ = -1 := by
    rw [hΔ_eq]
    have hsum : (⟨0, hm0⟩ : Fin m).1 + (⟨7, by omega⟩ : Fin m).1 < m := by dsimp; omega
    have hlead := coeff_mul_lead_of_lower_zero
      (b := ((W⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m))
      (x := -(tShift ^ 7))
      (s := ⟨0, hm0⟩) (k := ⟨7, by omega⟩)
      (fun _ hi => by dsimp at hi; omega) hneg7_lt hsum
    simpa [hWinv0, hneg7_at] using hlead
  exact ⟨hlt, hat, by rw [hat]; exact neg_ne_zero.mpr one_ne_zero⟩

/-- **Multiplicative Quotient-Tree Escape (`¬ Q_{2, E, γ}(8)`)**:
For EVERY field `F`, `m ≥ 8`, subfield `E : Subfield F`, `γ : Fˣ`, and every finite set of
units `S : Finset (TruncPoly F m)ˣ` containing `{x₁, x₂, x₃, x₄}`,
`¬ isQuotientTwistedTree 2 E γ 8 S`. -/
theorem mobius_circle_not_quotient_twisted_tree
    {F : Type*} [Field F] [DecidableEq F] {m : ℕ} (hm : 8 ≤ m)
    (E : Subfield F) (γ : Fˣ) (S : Finset (TruncPoly F m)ˣ)
    (hx₁ : mobiusWitnessX1 ∈ S) (hx₂ : mobiusWitnessX2 ∈ S)
    (hx₃ : mobiusWitnessX3 ∈ S) (hx₄ : mobiusWitnessX4 ∈ S) :
    ¬ isQuotientTwistedTree 2 E γ 8 S := by
  intro hQ
  have h12 : ((mobiusWitnessX1 * mobiusWitnessX2⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m) ∈
      unitQuotientFinset S :=
    Finset.mem_image.mpr ⟨(mobiusWitnessX1, mobiusWitnessX2),
      Finset.mem_product.mpr ⟨hx₁, hx₂⟩, rfl⟩
  have h34 : ((mobiusWitnessX3 * mobiusWitnessX4⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m) ∈
      unitQuotientFinset S :=
    Finset.mem_image.mpr ⟨(mobiusWitnessX3, mobiusWitnessX4),
      Finset.mem_product.mpr ⟨hx₃, hx₄⟩, rfl⟩
  obtain ⟨hlt, _, hne⟩ := mobius_circle_escapes_Q2 (F := F) hm
  have hdvd : 2 ∣ 7 := (hQ _ h12 _ h34 ⟨7, by omega⟩ (by dsimp; omega) hlt hne).1
  omega

end OddValuationSevenEscape

/-! ### Section 4: Non-Monomial Closed Subring `𝔽_2[[t² + t³]]/(t^m)` -/

section NonMonomialF2Subring

/-- The non-monomial generator `u_nm = t² + t³ ∈ TruncPoly (ZMod 2) m`. -/
def nonmonomialGen (m : ℕ) : TruncPoly (ZMod 2) m :=
  tShift ^ 2 + tShift ^ 3

/-- Linear combination evaluation `(Fin ((m + 1) / 2) → ZMod 2) → TruncPoly (ZMod 2) m`
mapping `c ↦ ∑ k, c k • u_nm ^ k`. -/
def nonmonomialEval (m : ℕ) (c : Fin ((m + 1) / 2) → ZMod 2) : TruncPoly (ZMod 2) m :=
  ∑ k : Fin ((m + 1) / 2), c k • (nonmonomialGen m) ^ k.1

/-- The non-monomial subring `R_nm = 𝔽_2[[t² + t³]] / (t^m)` as a `Finset`. -/
def nonmonomialF2Subring (m : ℕ) : Finset (TruncPoly (ZMod 2) m) :=
  Finset.univ.image (nonmonomialEval m)

lemma nonmonomialGen_eq_factor (m : ℕ) :
    nonmonomialGen m = (tShift : TruncPoly (ZMod 2) m) ^ 2 * (1 + tShift) := by
  unfold nonmonomialGen
  ring

lemma nonmonomialGen_pow_coeff_lt (m n : ℕ) (j : Fin m) (hj : j.1 < 2 * n) :
    ((nonmonomialGen m) ^ n).coeff j = 0 := by
  rw [nonmonomialGen_eq_factor, mul_pow, ← pow_mul]
  refine coeff_mul_eq_zero_of_lower_zero (s := 2 * n) (k := 0) ?_ (fun _ h => by omega) j (by omega)
  intro i hi
  rw [tShift_pow_coeff]
  have hne : i.1 ≠ 2 * n := by omega
  simp [hne]

lemma nonmonomialGen_pow_eq_zero {m n : ℕ} (hn : (m + 1) / 2 ≤ n) :
    (nonmonomialGen m) ^ n = 0 := by
  ext j
  rw [TruncPoly.zero_coeff]
  exact nonmonomialGen_pow_coeff_lt m n j (by omega)

lemma nonmonomialGen_pow_lead_coeff {m n : ℕ} (hn : 2 * n < m) :
    ((nonmonomialGen m) ^ n).coeff ⟨2 * n, hn⟩ = 1 := by
  have hm0 : 0 < m := by omega
  rw [nonmonomialGen_eq_factor, mul_pow, ← pow_mul]
  have hsum : (⟨2 * n, hn⟩ : Fin m).1 + (⟨0, hm0⟩ : Fin m).1 < m := by dsimp; omega
  have hlead := coeff_mul_lead_of_lower_zero
    (b := (tShift : TruncPoly (ZMod 2) m) ^ (2 * n))
    (x := (1 + tShift : TruncPoly (ZMod 2) m) ^ n)
    (s := ⟨2 * n, hn⟩) (k := ⟨0, hm0⟩)
    (fun i hi => by
      rw [tShift_pow_coeff]
      have hne : i.1 ≠ 2 * n := by dsimp at hi; omega
      simp [hne])
    (fun _ hi => by dsimp at hi; omega)
    hsum
  have ht2n : ((tShift : TruncPoly (ZMod 2) m) ^ (2 * n)).coeff ⟨2 * n, hn⟩ = 1 := by
    rw [tShift_pow_coeff]; simp
  have h1t0 : ((1 + tShift : TruncPoly (ZMod 2) m) ^ n).coeff ⟨0, hm0⟩ = 1 := by
    rw [coeff_zero_pow hm0]
    have hbase : (1 + tShift : TruncPoly (ZMod 2) m).coeff ⟨0, hm0⟩ = 1 := by
      rw [TruncPoly.add_coeff, TruncPoly.one_coeff, tShift_coeff]
      simp
    rw [hbase, one_pow]
  have hidx : (⟨2 * n, hn⟩ : Fin m) = ⟨2 * n + 0, hsum⟩ := Fin.ext (by simp)
  rw [hidx, hlead, ht2n, h1t0, mul_one]

private lemma sum_coeff_truncPoly {F : Type*} [CommRing F] {m : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → TruncPoly F m) (j : Fin m) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, TruncPoly.add_coeff, ih]

lemma nonmonomialEval_injective (m : ℕ) :
    Function.Injective (nonmonomialEval m) := by
  intro c₁ c₂ heq
  have hsub : nonmonomialEval m (c₁ - c₂) = 0 := by
    unfold nonmonomialEval at heq ⊢
    calc
      ∑ k : Fin ((m + 1) / 2), (c₁ - c₂) k • (nonmonomialGen m) ^ k.1
          = (∑ k : Fin ((m + 1) / 2), c₁ k • (nonmonomialGen m) ^ k.1) -
              ∑ k : Fin ((m + 1) / 2), c₂ k • (nonmonomialGen m) ^ k.1 := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp [sub_smul]
      _ = 0 := sub_eq_zero.mpr heq
  suffices hz : ∀ i : ℕ, ∀ hi : i < (m + 1) / 2, (c₁ - c₂) ⟨i, hi⟩ = 0 by
    funext k
    exact sub_eq_zero.mp (hz k.1 k.2)
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have h2i : 2 * i < m := by omega
    have hcoef : (nonmonomialEval m (c₁ - c₂)).coeff ⟨2 * i, h2i⟩ = 0 := by
      rw [hsub]; rfl
    rw [nonmonomialEval, sum_coeff_truncPoly] at hcoef
    rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin ((m + 1) / 2))] at hcoef
    · rw [TruncPoly.smul_coeff, nonmonomialGen_pow_lead_coeff h2i] at hcoef
      simpa using hcoef
    · intro k _ hki
      rw [TruncPoly.smul_coeff]
      by_cases hlt : k.1 < i
      · rw [ih k.1 hlt k.2, zero_smul]
      · have hgt : i < k.1 := lt_of_le_of_ne (not_lt.mp hlt) (fun h => hki (Fin.ext h.symm))
        rw [nonmonomialGen_pow_coeff_lt m k.1 ⟨2 * i, h2i⟩ (by dsimp; omega), smul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

lemma zero_mem_nonmonomialF2Subring (m : ℕ) :
    (0 : TruncPoly (ZMod 2) m) ∈ nonmonomialF2Subring m := by
  refine Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ?_⟩
  simp [nonmonomialEval]

lemma add_mem_nonmonomialF2Subring {m : ℕ} {x y : TruncPoly (ZMod 2) m}
    (hx : x ∈ nonmonomialF2Subring m) (hy : y ∈ nonmonomialF2Subring m) :
    x + y ∈ nonmonomialF2Subring m := by
  rcases Finset.mem_image.mp hx with ⟨c₁, _, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨c₂, _, rfl⟩
  refine Finset.mem_image.mpr ⟨c₁ + c₂, Finset.mem_univ _, ?_⟩
  unfold nonmonomialEval
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [add_smul]

lemma mul_mem_nonmonomialF2Subring {m : ℕ} {x y : TruncPoly (ZMod 2) m}
    (hx : x ∈ nonmonomialF2Subring m) (hy : y ∈ nonmonomialF2Subring m) :
    x * y ∈ nonmonomialF2Subring m := by
  rcases Finset.mem_image.mp hx with ⟨c₁, _, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨c₂, _, rfl⟩
  let c : Fin ((m + 1) / 2) → ZMod 2 := fun k =>
    ∑ i : Fin ((m + 1) / 2), ∑ j : Fin ((m + 1) / 2), if i.1 + j.1 = k.1 then c₁ i * c₂ j else 0
  refine Finset.mem_image.mpr ⟨c, Finset.mem_univ _, ?_⟩
  unfold nonmonomialEval
  have hrhs :
      (∑ i : Fin ((m + 1) / 2), c₁ i • (nonmonomialGen m) ^ i.1) *
          (∑ j : Fin ((m + 1) / 2), c₂ j • (nonmonomialGen m) ^ j.1) =
        ∑ i : Fin ((m + 1) / 2), ∑ j : Fin ((m + 1) / 2),
          (c₁ i * c₂ j) • (nonmonomialGen m) ^ (i.1 + j.1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm, pow_add]
  rw [hrhs]
  have hlhs :
      (∑ k : Fin ((m + 1) / 2), c k • (nonmonomialGen m) ^ k.1) =
        ∑ k : Fin ((m + 1) / 2), ∑ i : Fin ((m + 1) / 2), ∑ j : Fin ((m + 1) / 2),
          if i.1 + j.1 = k.1 then (c₁ i * c₂ j) • (nonmonomialGen m) ^ k.1 else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [c]
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i.1 + j.1 < (m + 1) / 2
  · rw [Finset.sum_eq_single (⟨i.1 + j.1, hij⟩ : Fin ((m + 1) / 2))]
    · simp
    · intro k _ hkne
      have hne : i.1 + j.1 ≠ k.1 := fun h => hkne (Fin.ext h.symm)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · have hzero : (nonmonomialGen m) ^ (i.1 + j.1) = 0 :=
      nonmonomialGen_pow_eq_zero (not_lt.mp hij)
    rw [hzero, smul_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : i.1 + j.1 ≠ k.1 := by omega
    simp [hne]

/-- **Non-Monomial Closed Subring `𝔽_2[[t² + t³]]/(t^m)`**:
For every `m ≥ 1`, `R_nm = nonmonomialF2Subring m` satisfies:
(a) `R_nm` is closed under `+` and `*` (a genuine subring containing `0` and `1`);
(b) `R_nm.card = 2 ^ ((m + 1) / 2)` (exact Ahlfors `1/2`-regularity);
(c) for every `x ∈ R_nm`, `((R_nm ×ˢ R_nm).image (fun p => p.1 + x * p.2)).card = R_nm.card`
    (zero Bourgain expansion). -/
theorem nonmonomial_f2_subring_card_and_projection {m : ℕ} (hm : 1 ≤ m) :
    let R_nm := nonmonomialF2Subring m
    (0 ∈ R_nm ∧ 1 ∈ R_nm ∧
      (∀ a ∈ R_nm, ∀ b ∈ R_nm, a + b ∈ R_nm) ∧
      (∀ a ∈ R_nm, ∀ b ∈ R_nm, a * b ∈ R_nm)) ∧
    R_nm.card = 2 ^ ((m + 1) / 2) ∧
    (∀ x ∈ R_nm, ((R_nm ×ˢ R_nm).image (fun p => p.1 + x * p.2)).card = R_nm.card) := by
  intro R_nm
  have h0 : (0 : TruncPoly (ZMod 2) m) ∈ R_nm := zero_mem_nonmonomialF2Subring m
  have h1 : (1 : TruncPoly (ZMod 2) m) ∈ R_nm := by
    have hN : 0 < (m + 1) / 2 := by omega
    let c₀ : Fin ((m + 1) / 2) → ZMod 2 := fun k => if k.1 = 0 then 1 else 0
    refine Finset.mem_image.mpr ⟨c₀, Finset.mem_univ _, ?_⟩
    unfold nonmonomialEval
    rw [Finset.sum_eq_single (⟨0, hN⟩ : Fin ((m + 1) / 2))]
    · simp [c₀]
    · intro k _ hk
      have hk0 : k.1 ≠ 0 := fun h => hk (Fin.ext h)
      simp [c₀, hk0]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hcard : R_nm.card = 2 ^ ((m + 1) / 2) := by
    dsimp only [R_nm, nonmonomialF2Subring]
    rw [Finset.card_image_of_injective _ (nonmonomialEval_injective m),
      Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  refine ⟨⟨h0, h1, fun a ha b hb => add_mem_nonmonomialF2Subring ha hb,
      fun a ha b hb => mul_mem_nonmonomialF2Subring ha hb⟩, hcard, ?_⟩
  intro x hx
  have heq : (R_nm ×ˢ R_nm).image (fun p => p.1 + x * p.2) = R_nm := by
    ext y
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
      exact add_mem_nonmonomialF2Subring ha (mul_mem_nonmonomialF2Subring hx hb)
    · intro hy
      exact ⟨y, 0, ⟨hy, h0⟩, by rw [mul_zero, add_zero]⟩
  rw [heq]

/-- Sanity check: for `m ≥ 4`, the generator `t² + t³ ∈ R_nm` has nonzero degree-`3`
coefficient, so `R_nm` is genuinely non-monomial (`t² + t³ ∉ sharpSubring 2`). -/
lemma nonmonomialGen_not_mem_sharpSubring2 {m : ℕ} (hm : 4 ≤ m) :
    nonmonomialGen m ∈ nonmonomialF2Subring m ∧
    nonmonomialGen m ∉ sharpSubring (F := ZMod 2) (m := m) 2 := by
  constructor
  · have hN : 1 < (m + 1) / 2 := by omega
    let c₁ : Fin ((m + 1) / 2) → ZMod 2 := fun k => if k.1 = 1 then 1 else 0
    refine Finset.mem_image.mpr ⟨c₁, Finset.mem_univ _, ?_⟩
    unfold nonmonomialEval
    rw [Finset.sum_eq_single (⟨1, hN⟩ : Fin ((m + 1) / 2))]
    · simp [c₁]
    · intro k _ hk
      have hk1 : k.1 ≠ 1 := fun h => hk (Fin.ext h)
      simp [c₁, hk1]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro hmem
    have h3 : (nonmonomialGen m).coeff ⟨3, by omega⟩ = 0 := hmem ⟨3, by omega⟩ (by dsimp; decide)
    have h3' : (nonmonomialGen m).coeff ⟨3, by omega⟩ = 1 := by
      unfold nonmonomialGen
      rw [TruncPoly.add_coeff, tShift_pow_coeff, tShift_pow_coeff]
      simp
    exact one_ne_zero (h3'.symm.trans h3)

end NonMonomialF2Subring

/-! ### Section 5: Truncated `R_d`-Module Progression Triples -/

section TruncatedModuleTriples

/-- Residue-filtered `R_d`-module finset:
`{x : TruncPoly F m | ∀ j : Fin m, r ≤ j % d → x.coeff j = 0}`. -/
def truncModFinset {F : Type*} [Zero F] [Fintype F] [DecidableEq F] {m : ℕ} (d r : ℕ) :
    Finset (TruncPoly F m) :=
  Finset.univ.filter (fun x : TruncPoly F m => ∀ j : Fin m, r ≤ j.1 % d → x.coeff j = 0)

lemma zero_mem_truncModFinset {F : Type*} [Zero F] [Fintype F] [DecidableEq F] {m : ℕ}
    (d r : ℕ) :
    (0 : TruncPoly F m) ∈ truncModFinset (F := F) (m := m) d r := by
  simp [truncModFinset]

lemma add_mem_truncModFinset {F : Type*} [AddZeroClass F] [Fintype F] [DecidableEq F] {m : ℕ}
    {d r : ℕ} {a b : TruncPoly F m}
    (ha : a ∈ truncModFinset (F := F) (m := m) d r)
    (hb : b ∈ truncModFinset (F := F) (m := m) d r) :
    a + b ∈ truncModFinset (F := F) (m := m) d r := by
  rw [truncModFinset, Finset.mem_filter] at ha hb ⊢
  refine ⟨Finset.mem_univ _, fun j hj => ?_⟩
  rw [TruncPoly.add_coeff, ha.2 j hj, hb.2 j hj, add_zero]

/-- Exact cardinality of `truncModFinset d r` at `m = d * k_blocks`:
`|truncModFinset d r| = |F| ^ (r * k_blocks)` whenever `1 ≤ d` and `r ≤ d`. -/
lemma card_truncModFinset {F : Type*} [Zero F] [Fintype F] [DecidableEq F]
    {d k_blocks r : ℕ} (hd : 1 ≤ d) (hr : r ≤ d) :
    (truncModFinset (F := F) (m := d * k_blocks) d r).card =
      (Fintype.card F) ^ (r * k_blocks) := by
  have hd0 : 0 < d := by omega
  let eIdx : {j : Fin (d * k_blocks) // j.1 % d < r} ≃ Fin r × Fin k_blocks :=
    { toFun := fun j =>
        (⟨j.1.1 % d, j.2⟩,
         ⟨j.1.1 / d, (Nat.div_lt_iff_lt_mul hd0).mpr (by simp [mul_comm])⟩)
      invFun := fun p =>
        ⟨⟨d * p.2.1 + p.1.1, by
          have h1 : p.2.1 + 1 ≤ k_blocks := p.2.2
          have h2 : d * (p.2.1 + 1) ≤ d * k_blocks := Nat.mul_le_mul_left d h1
          have h3 : p.1.1 < d := lt_of_lt_of_le p.1.2 hr
          rw [Nat.mul_add, mul_one] at h2
          omega⟩, by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_of_lt_of_le p.1.2 hr)]
          exact p.1.2⟩
      left_inv := fun ⟨⟨j, hj⟩, hmod⟩ => by
        apply Subtype.ext
        ext
        dsimp only
        exact Nat.div_add_mod j d
      right_inv := fun ⟨⟨rem, hrem⟩, ⟨q, hq⟩⟩ => by
        apply Prod.ext
        · ext
          dsimp only
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_of_lt_of_le hrem hr)]
        · ext
          dsimp only
          rw [Nat.mul_add_div hd0, Nat.div_eq_of_lt (lt_of_lt_of_le hrem hr), add_zero] }
  let eElem :
      {x : TruncPoly F (d * k_blocks) // ∀ j : Fin (d * k_blocks), r ≤ j.1 % d → x.coeff j = 0} ≃
      ({j : Fin (d * k_blocks) // j.1 % d < r} → F) :=
    { toFun := fun x j => x.1.coeff j.1
      invFun := fun f =>
        ⟨⟨fun j => if h : j.1 % d < r then f ⟨j, h⟩ else 0⟩,
          fun j hj => by simp [not_lt.mpr hj]⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        ext j
        by_cases h : j.1 % d < r
        · simp [h]
        · simp [h, hx j (not_lt.mp h)]
      right_inv := fun f => by
        funext ⟨j, hj⟩
        simp [hj] }
  have hcard_idx : Fintype.card {j : Fin (d * k_blocks) // j.1 % d < r} = r * k_blocks := by
    rw [Fintype.card_congr eIdx, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  calc
    (truncModFinset (F := F) (m := d * k_blocks) d r).card
        = Fintype.card {x : TruncPoly F (d * k_blocks) //
            ∀ j : Fin (d * k_blocks), r ≤ j.1 % d → x.coeff j = 0} := by
          rw [truncModFinset, Fintype.card_subtype]
    _ = Fintype.card ({j : Fin (d * k_blocks) // j.1 % d < r} → F) := Fintype.card_congr eElem
    _ = (Fintype.card F) ^ (r * k_blocks) := by rw [Fintype.card_fun, hcard_idx]

/-- No-carry multiplication closure: for `a₁, b ≥ 1` with `a₁ + b - 1 ≤ d`,
`truncModFinset d b * truncModFinset d a₁ ⊆ truncModFinset d (a₁ + b - 1)`. -/
lemma mul_mem_truncModFinset {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {m : ℕ}
    {d a₁ b : ℕ} (ha₁ : 1 ≤ a₁) (hb : 1 ≤ b) (hsum_le : a₁ + b - 1 ≤ d)
    {c x : TruncPoly F m}
    (hc : c ∈ truncModFinset (F := F) (m := m) d b)
    (hx : x ∈ truncModFinset (F := F) (m := m) d a₁) :
    c * x ∈ truncModFinset (F := F) (m := m) d (a₁ + b - 1) := by
  rw [truncModFinset, Finset.mem_filter] at hc hx ⊢
  refine ⟨Finset.mem_univ _, fun k hk => ?_⟩
  rw [TruncPoly.mul_coeff]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hsum
  · by_cases hi : b ≤ i.1 % d
    · rw [hc.2 i hi, zero_mul]
    · by_cases hj : a₁ ≤ j.1 % d
      · rw [hx.2 j hj, mul_zero]
      · exfalso
        have hi' : i.1 % d < b := not_le.mp hi
        have hj' : j.1 % d < a₁ := not_le.mp hj
        have hrem_lt : i.1 % d + j.1 % d < d := by omega
        have hkmod : k.1 % d = i.1 % d + j.1 % d := by
          rw [← hsum, Nat.add_mod, Nat.mod_eq_of_lt hrem_lt]
        omega
  · rfl

/-- **Truncated `R_d`-Module Progression Triples (Exact ABC Zero Expansion & Furstenberg
Saturation)**:
For any finite field `F`, `d ≥ 2`, `k_blocks ≥ 1`, `m = d * k_blocks`, and `a₁, b ≥ 1` with
`a₁ + b - 1 < d`, let:
- `M₁ = truncModFinset d a₁`,
- `S_mod = truncModFinset d b`,
- `M₂ = truncModFinset d (a₁ + b - 1)`.

Then:
(a) `M₁.card = q ^ (a₁ * k_blocks)`, `S_mod.card = q ^ (b * k_blocks)`,
    `M₂.card = q ^ ((a₁ + b - 1) * k_blocks)`;
(b) for every `c ∈ S_mod`, `(M₂ ×ˢ M₁).image (fun p => p.1 + c * p.2) = M₂`
    (hence cardinality `= M₂.card`, zero ABC sum-product expansion);
(c) exact Furstenberg saturation:
    - `(M₁ ×ˢ M₂).card = q ^ ((2 * a₁ + b - 1) * k_blocks)` (point-set size),
    - `(S_mod ×ˢ M₂).card = q ^ ((a₁ + 2 * b - 1) * k_blocks)` (line-set size),
    - for every `(c, z) ∈ S_mod ×ˢ M₂` and every `x ∈ M₁`, `(x, c * x + z) ∈ M₁ ×ˢ M₂`,
      and `(M₁.image (fun x => (x, c * x + z))).card = q ^ (a₁ * k_blocks)`. -/
theorem truncated_module_triple_abc_and_furstenberg_failure
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d k_blocks a₁ b : ℕ} (hd : 2 ≤ d) (_hk : 1 ≤ k_blocks)
    (ha₁ : 1 ≤ a₁) (hb : 1 ≤ b) (hsum_lt : a₁ + b - 1 < d) :
    let m := d * k_blocks
    let q := Fintype.card F
    let M₁ : Finset (TruncPoly F m) := truncModFinset d a₁
    let S_mod : Finset (TruncPoly F m) := truncModFinset d b
    let M₂ : Finset (TruncPoly F m) := truncModFinset d (a₁ + b - 1)
    (M₁.card = q ^ (a₁ * k_blocks) ∧
      S_mod.card = q ^ (b * k_blocks) ∧
      M₂.card = q ^ ((a₁ + b - 1) * k_blocks)) ∧
    (∀ c ∈ S_mod,
      (M₂ ×ˢ M₁).image (fun p => p.1 + c * p.2) = M₂ ∧
      ((M₂ ×ˢ M₁).image (fun p => p.1 + c * p.2)).card = M₂.card) ∧
    ((M₁ ×ˢ M₂).card = q ^ ((2 * a₁ + b - 1) * k_blocks) ∧
      (S_mod ×ˢ M₂).card = q ^ ((a₁ + 2 * b - 1) * k_blocks) ∧
      (∀ p ∈ S_mod ×ˢ M₂, ∀ x ∈ M₁, (x, p.1 * x + p.2) ∈ M₁ ×ˢ M₂) ∧
      (∀ p ∈ S_mod ×ˢ M₂,
        (M₁.image (fun x => (x, p.1 * x + p.2))).card = q ^ (a₁ * k_blocks))) := by
  intro m q M₁ S_mod M₂
  have hd1 : 1 ≤ d := by omega
  have ha₁_le : a₁ ≤ d := by omega
  have hb_le : b ≤ d := by omega
  have hsum_le : a₁ + b - 1 ≤ d := le_of_lt hsum_lt
  have hM₁ : M₁.card = q ^ (a₁ * k_blocks) := card_truncModFinset hd1 ha₁_le
  have hS : S_mod.card = q ^ (b * k_blocks) := card_truncModFinset hd1 hb_le
  have hM₂ : M₂.card = q ^ ((a₁ + b - 1) * k_blocks) := card_truncModFinset hd1 hsum_le
  have habc : ∀ c ∈ S_mod,
      (M₂ ×ˢ M₁).image (fun p => p.1 + c * p.2) = M₂ ∧
      ((M₂ ×ˢ M₁).image (fun p => p.1 + c * p.2)).card = M₂.card := by
    intro c hc
    have heq : (M₂ ×ˢ M₁).image (fun p => p.1 + c * p.2) = M₂ := by
      ext y
      simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨z, x, ⟨hz, hx⟩, rfl⟩
        exact add_mem_truncModFinset hz (mul_mem_truncModFinset ha₁ hb hsum_le hc hx)
      · intro hy
        exact ⟨y, 0, ⟨hy, zero_mem_truncModFinset d a₁⟩, by rw [mul_zero, add_zero]⟩
    exact ⟨heq, by rw [heq]⟩
  have hP : (M₁ ×ˢ M₂).card = q ^ ((2 * a₁ + b - 1) * k_blocks) := by
    rw [Finset.card_product, hM₁, hM₂, ← pow_add]
    congr 1
    have hcoeff : a₁ + (a₁ + b - 1) = 2 * a₁ + b - 1 := by omega
    rw [← add_mul, hcoeff]
  have hL : (S_mod ×ˢ M₂).card = q ^ ((a₁ + 2 * b - 1) * k_blocks) := by
    rw [Finset.card_product, hS, hM₂, ← pow_add]
    congr 1
    have hcoeff : b + (a₁ + b - 1) = a₁ + 2 * b - 1 := by omega
    rw [← add_mul, hcoeff]
  have hinc : ∀ p ∈ S_mod ×ˢ M₂, ∀ x ∈ M₁, (x, p.1 * x + p.2) ∈ M₁ ×ˢ M₂ := by
    rintro ⟨c, z⟩ hp x hx
    rcases Finset.mem_product.mp hp with ⟨hc, hz⟩
    exact Finset.mem_product.mpr
      ⟨hx, add_mem_truncModFinset (mul_mem_truncModFinset ha₁ hb hsum_le hc hx) hz⟩
  have hlineCard : ∀ p ∈ S_mod ×ˢ M₂,
      (M₁.image (fun x => (x, p.1 * x + p.2))).card = q ^ (a₁ * k_blocks) := by
    intro p _
    rw [Finset.card_image_of_injective M₁ (fun _ _ h => congrArg Prod.fst h), hM₁]
  exact ⟨⟨hM₁, hS, hM₂⟩, habc, ⟨hP, hL, hinc, hlineCard⟩⟩

/-- **Explicit `a₁ = d - 1, b = 1` Furstenberg Specialization**:
Hitting the `2s` barrier at `s = 1 - 1/d`, `t = 1`:
`|M₁| = q ^ ((d - 1) * k_blocks)`, `|L| = q ^ (d * k_blocks) = q ^ m`,
`|P| = q ^ (2 * (d - 1) * k_blocks)`, with every line in `L` containing `q ^ ((d - 1) * k_blocks)`
points of `P`. -/
theorem truncated_module_triple_furstenberg_2s_sharp
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d k_blocks : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k_blocks) :
    let m := d * k_blocks
    let q := Fintype.card F
    let M₁ : Finset (TruncPoly F m) := truncModFinset d (d - 1)
    let S_mod : Finset (TruncPoly F m) := truncModFinset d 1
    let M₂ : Finset (TruncPoly F m) := truncModFinset d (d - 1)
    M₁.card = q ^ ((d - 1) * k_blocks) ∧
    (S_mod ×ˢ M₂).card = q ^ m ∧
    (M₁ ×ˢ M₂).card = q ^ (2 * (d - 1) * k_blocks) ∧
    (∀ p ∈ S_mod ×ˢ M₂, ∀ x ∈ M₁, (x, p.1 * x + p.2) ∈ M₁ ×ˢ M₂) := by
  intro m q M₁ S_mod M₂
  have hmain := truncated_module_triple_abc_and_furstenberg_failure (F := F)
    (d := d) (k_blocks := k_blocks) (a₁ := d - 1) (b := 1) hd hk (by omega) le_rfl (by omega)
  have hsub : d - 1 + 1 - 1 = d - 1 := by omega
  have hPexp : 2 * (d - 1) + 1 - 1 = 2 * (d - 1) := by omega
  have hLexp : d - 1 + 2 * 1 - 1 = d := by omega
  rcases hmain with ⟨⟨hM₁, _, _⟩, _, ⟨hP, hL, hinc, _⟩⟩
  rw [hsub] at hP hL hinc
  rw [hPexp] at hP
  rw [hLexp] at hL
  exact ⟨hM₁, hL, hP, hinc⟩

/-- **Explicit `d = 3, a₁ = 1, b = 2` Super-Half ABC Zero-Expansion Specialization**:
Here `|S_mod| = q ^ (2 * k_blocks) = (q ^ m)^(2/3)` (exponent `b / d = 2/3 > 1/2`), yet
`M₂ + c · M₁ = M₂` for every `c ∈ S_mod` (zero ABC expansion). -/
theorem truncated_module_triple_abc_superhalf_example
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k_blocks : ℕ} (hk : 1 ≤ k_blocks) :
    let m := 3 * k_blocks
    let q := Fintype.card F
    let M₁ : Finset (TruncPoly F m) := truncModFinset 3 1
    let S_mod : Finset (TruncPoly F m) := truncModFinset 3 2
    let M₂ : Finset (TruncPoly F m) := truncModFinset 3 2
    M₁.card = q ^ k_blocks ∧
    S_mod.card = q ^ (2 * k_blocks) ∧
    M₂.card = q ^ (2 * k_blocks) ∧
    (∀ c ∈ S_mod, (M₂ ×ˢ M₁).image (fun p => p.1 + c * p.2) = M₂) := by
  intro m q M₁ S_mod M₂
  have hmain := truncated_module_triple_abc_and_furstenberg_failure (F := F)
    (d := 3) (k_blocks := k_blocks) (a₁ := 1) (b := 2) (by decide) hk le_rfl (by decide) (by decide)
  rcases hmain with ⟨⟨hM₁, hS, hM₂⟩, habc, _⟩
  refine ⟨by simpa using hM₁, hS, hM₂, fun c hc => (habc c hc).1⟩

end TruncatedModuleTriples

end CharpProjections
