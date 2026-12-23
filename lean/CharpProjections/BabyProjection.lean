module

public import CharpSumProduct.SubHalfUnconditional
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-!
# Non-Unit Baby Projection Theorem on `TruncPoly F m ≅ 𝔽_q[[t]]/(t^m)`

This module formalizes **Lemma 4.1 (Non-Unit Baby Projection)** over finite-characteristic
truncated power series rings `TruncPoly F m`, directly invoking the unconditional upstream
theorems `CharpSumProduct.theorem1_5_subhalf_asymmetric_l2_flattening` and
`CharpSumProduct.corollary1_7a_unconditional_subhalf_flattening`:

1. **Discretized `(q^{-m}, s, C)`-Sets & Uniform Measures**:
   - `uniformMeasure`, `IsFrostmanFinset`, `isFrostmanFinset_iff_pushProj`.
2. **All-Intermediate-Scales Projected Frostman (`proj_all_scale_frostman`)**:
   - Every truncated projection `A' = A.image (truncMap hm')` onto `TruncPoly F (m - r)` satisfies
     `|A| ≤ q^r |A'|` AND `IsFrostmanFinset κ_ν (C * q^r) A'` simultaneously at **all**
     intermediate scales `0 ≤ k ≤ m - r`.
3. **Fiber-Ruzsa Non-Unit Reduction (`fiber_ruzsa_nonunit_reduction`)**:
   - Extracts a heavy mod-`t^r` fiber `B_w ⊆ TruncPoly F (m - r)` (`|A| ≤ q^r |B_w|`) obeying
     `|B_w + u • A'| ≤ |A + (tMul r hr u) • A|` for every unit `u : (TruncPoly F (m - r))ˣ`, and
     applies Ruzsa's triangle inequality to deduce
     `|A' + (-u₀⁻¹ * u) • A'| ≤ K² q^{3r} |A'|` whenever `|A + (tMul r hr u) • A| ≤ K |A|`.
4. **`L²`-Flattening to Sumset Expansion (`l2_flattening_to_sumset_expansion`)**:
   - Cauchy–Schwarz conversion from averaged `L²`-flattening of `addConv ν (unitMulPush v ν)` to
     the existence of an expanding unit `v ∈ V` with `|A' + v • A'| ≥ θ⁻¹ |A'|`.
5. **Non-Unit Baby Projection Theorems (`nonunit_baby_projection_subhalf`,
   `nonunit_baby_projection_super_half`)**:
   - Full sub-half non-unit baby projection (via `theorem1_5_subhalf_asymmetric_l2_flattening`)
     with explicit compact-uniform rational formulas for `δ₀, ε_flat, ε₀, c_baby, ε_baby`.
   - Unconditional super-half (`κ_σ > 1/2`) non-unit baby projection (via
     `corollary1_7a_unconditional_subhalf_flattening` at `τ = 1/2`) with **zero** tree hypothesis.
-/

@[expose] public section

open scoped BigOperators Pointwise
open Finset CharpSumProduct

namespace CharpProjections

open CharpSumProduct.FiniteRingHarmonic (addConv unitMulPush l2NormSq l2NormSq_nonneg
  addConv_sum unitMulPush_sum)

/-! ## Section 1: Uniform Measure and Discretized Frostman Finsets -/

section UniformAndFrostman

/-- Uniform probability measure on a finite set `A : Finset α`: assigns `(|A| : ℝ)⁻¹` to each
element of `A` and `0` outside `A`. -/
noncomputable def uniformMeasure {α : Type*} [DecidableEq α] (A : Finset α) (x : α) : ℝ :=
  if x ∈ A then (A.card : ℝ)⁻¹ else 0

lemma uniformMeasure_nonneg {α : Type*} [DecidableEq α] (A : Finset α) (x : α) :
    0 ≤ uniformMeasure A x := by
  unfold uniformMeasure
  split_ifs
  · positivity
  · exact le_rfl

lemma sum_uniformMeasure {α : Type*} [Fintype α] [DecidableEq α] {A : Finset α}
    (hA : A.Nonempty) :
    ∑ x : α, uniformMeasure A x = 1 := by
  unfold uniformMeasure
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hpos : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  exact mul_inv_cancel₀ hpos

lemma sum_uniformMeasure_le_one {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α) :
    ∑ x : α, uniformMeasure A x ≤ 1 := by
  by_cases hA : A.Nonempty
  · exact (sum_uniformMeasure hA).le
  · have hE : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst hE
    simp [uniformMeasure]

lemma sum_subset_uniformMeasure {α : Type*} [DecidableEq α] (A B : Finset α) :
    ∑ x ∈ B, uniformMeasure A x = ((B ∩ A).card : ℝ) / (A.card : ℝ) := by
  unfold uniformMeasure
  rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

lemma sum_uniformMeasure_mul {α : Type*} [Fintype α] [DecidableEq α]
    (V : Finset α) (g : α → ℝ) :
    ∑ v : α, uniformMeasure V v * g v = ∑ v ∈ V, (V.card : ℝ)⁻¹ * g v := by
  rw [← Finset.sum_subset (Finset.subset_univ V) (fun v _ hv => by simp [uniformMeasure, hv])]
  exact Finset.sum_congr rfl fun v hv => by simp [uniformMeasure, hv]

lemma l2NormSq_uniformMeasure {R : Type*} [Fintype R] [CommRing R] [DecidableEq R]
    {A : Finset R} (hA : A.Nonempty) :
    l2NormSq (uniformMeasure A) = (A.card : ℝ)⁻¹ := by
  unfold l2NormSq uniformMeasure
  have hsq : ∀ x : R, (if x ∈ A then (A.card : ℝ)⁻¹ else 0) ^ 2 =
      if x ∈ A then ((A.card : ℝ)⁻¹) ^ 2 else 0 := fun x => by
    split_ifs <;> simp
  simp_rw [hsq]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, sq]
  have hne : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

lemma pushProj_uniformMeasure {F : Type*} [Fintype F] [DecidableEq F] {m k : ℕ}
    (hk : k ≤ m) (A : Finset (TruncPoly F m)) (y : TruncPoly F k) :
    pushProj hk (uniformMeasure A) y =
      ((A.filter (fun a => truncMap hk a = y)).card : ℝ) / (A.card : ℝ) := by
  unfold pushProj
  rw [sum_subset_uniformMeasure]
  congr 1
  exact congrArg (fun S : Finset (TruncPoly F m) => (S.card : ℝ)) (by ext x; simp [and_comm])

lemma pushProjUnit_uniformMeasure {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {m k : ℕ} (hk : k ≤ m) (U : Finset (TruncPoly F m)ˣ) (y : (TruncPoly F k)ˣ) :
    pushProjUnit hk (uniformMeasure U) y =
      ((U.filter (fun u => truncUnitHom hk u = y)).card : ℝ) / (U.card : ℝ) := by
  unfold pushProjUnit
  rw [sum_subset_uniformMeasure]
  congr 1
  exact congrArg (fun S : Finset (TruncPoly F m)ˣ => (S.card : ℝ)) (by ext x; simp [and_comm])

/-- Discretized `(q^{-m}, s, C)`-set predicate on `TruncPoly F m`:
`A` is nonempty and for every scale `0 ≤ k ≤ m` and every ball center `y : TruncPoly F k`,
`|A ∩ B(y, q^{-k})| ≤ C * q^{-s k} * |A|`. -/
def IsFrostmanFinset {F : Type*} [Fintype F] [DecidableEq F] {m : ℕ}
    (s C : ℝ) (A : Finset (TruncPoly F m)) : Prop :=
  A.Nonempty ∧
    ∀ (k : ℕ) (hk : k ≤ m) (y : TruncPoly F k),
      ((A.filter (fun a => truncMap hk a = y)).card : ℝ) ≤
        C * (Fintype.card F : ℝ) ^ (-s * (k : ℝ)) * (A.card : ℝ)

/-- Exact equivalence between `IsFrostmanFinset s C A` and the uniform-measure Frostman bound
`pushProj hk (uniformMeasure A) y ≤ C * q^{-s k}` across all scales `k ≤ m`. -/
lemma isFrostmanFinset_iff_pushProj {F : Type*} [Fintype F] [DecidableEq F] {m : ℕ}
    {s C : ℝ} {A : Finset (TruncPoly F m)} (hA : A.Nonempty) :
    IsFrostmanFinset s C A ↔
      ∀ (k : ℕ) (hk : k ≤ m) (y : TruncPoly F k),
        pushProj hk (uniformMeasure A) y ≤ C * (Fintype.card F : ℝ) ^ (-s * (k : ℝ)) := by
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  constructor
  · intro hF k hk y
    rw [pushProj_uniformMeasure, div_le_iff₀ hA_pos]
    exact hF.2 k hk y
  · intro hP
    refine ⟨hA, fun k hk y => ?_⟩
    have h := hP k hk y
    rwa [pushProj_uniformMeasure, div_le_iff₀ hA_pos] at h

lemma isFrostmanFinset_C_ge_one {F : Type*} [Fintype F] [DecidableEq F] {m : ℕ}
    {s C : ℝ} {A : Finset (TruncPoly F m)} (hF : IsFrostmanFinset s C A) :
    1 ≤ C := by
  let y0 : TruncPoly F 0 := ⟨fun i => Fin.elim0 i⟩
  have h0 := hF.2 0 (Nat.zero_le m) y0
  have hfilt : A.filter (fun a => truncMap (Nat.zero_le m) a = y0) = A := by
    ext a
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro _
    exact Subsingleton.elim _ _
  rw [hfilt] at h0
  simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one] at h0
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hF.1.card_pos
  have h1 : (1 : ℝ) * (A.card : ℝ) ≤ C * (A.card : ℝ) := by simpa using h0
  exact le_of_mul_le_mul_right h1 hA_pos

lemma truncMap_comp {F : Type*} {m m' k : ℕ} (hk : k ≤ m') (hm' : m' ≤ m)
    (a : TruncPoly F m) :
    truncMap hk (truncMap hm' a) = truncMap (hk.trans hm') a := by
  ext j
  rfl

end UniformAndFrostman

/-! ## Section 2: All-Intermediate-Scales Projected Frostman (`proj_all_scale_frostman`) -/

section ProjectedFrostman

/-- Exact cardinality of every fiber of `truncMap hk : TruncPoly F m → TruncPoly F k`:
`|(truncMap hk)⁻¹(y)| = |F| ^ (m - k)`. -/
lemma card_truncMap_fiber {F : Type*} [Fintype F] [DecidableEq F] {m k : ℕ}
    (hk : k ≤ m) (y : TruncPoly F k) :
    (Finset.univ.filter (fun a : TruncPoly F m => truncMap hk a = y)).card =
      Fintype.card F ^ (m - k) := by
  let e : {a : TruncPoly F m // truncMap hk a = y} ≃ (Fin (m - k) → F) :=
    { toFun := fun ⟨a, _⟩ j => a.coeff ⟨k + j.1, by omega⟩
      invFun := fun f =>
        ⟨⟨fun i => if hi : i.1 < k then y.coeff ⟨i.1, hi⟩ else f ⟨i.1 - k, by omega⟩⟩, by
          ext j
          simp [truncMap]⟩
      left_inv := fun ⟨a, ha⟩ => by
        apply Subtype.ext
        ext i
        dsimp only
        split_ifs with hi
        · have h := congrArg (fun p : TruncPoly F k => p.coeff ⟨i.1, hi⟩) ha
          simpa [truncMap] using h.symm
        · congr 1
          ext
          dsimp only
          omega
      right_inv := fun f => by
        ext j
        dsimp only
        have hnot : ¬ (k + j.1 < k) := by omega
        simp only [hnot, ↓reduceDIte]
        congr 1
        ext
        dsimp only
        omega }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]

/-- Fiberwise cardinality bound for projection `A ↦ A.image (truncMap hm')`:
`|A| ≤ |F| ^ (m - m') * |A.image (truncMap hm')|`. -/
lemma card_le_pow_mul_card_image_truncMap {F : Type*} [Fintype F] [DecidableEq F] {m m' : ℕ}
    (hm' : m' ≤ m) (A : Finset (TruncPoly F m)) :
    (A.card : ℝ) ≤ (Fintype.card F : ℝ) ^ (m - m') * ((A.image (truncMap hm')).card : ℝ) := by
  have hnat : A.card ≤ Fintype.card F ^ (m - m') * (A.image (truncMap hm')).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := truncMap hm')
      (t := A.image (truncMap hm')) (fun a ha => Finset.mem_image_of_mem _ ha)]
    calc
      ∑ z ∈ A.image (truncMap hm'), (A.filter (fun a => truncMap hm' a = z)).card
          ≤ ∑ _z ∈ A.image (truncMap hm'), Fintype.card F ^ (m - m') := by
            refine Finset.sum_le_sum fun z _ => ?_
            calc
              (A.filter (fun a => truncMap hm' a = z)).card
                  ≤ (Finset.univ.filter (fun a : TruncPoly F m => truncMap hm' a = z)).card :=
                    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ A))
              _ = Fintype.card F ^ (m - m') := card_truncMap_fiber hm' z
      _ = (A.image (truncMap hm')).card * Fintype.card F ^ (m - m') := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = Fintype.card F ^ (m - m') * (A.image (truncMap hm')).card := mul_comm _ _
  exact_mod_cast hnat

/-- **All-Intermediate-Scales Projected Frostman Lemma**:
For `r < m`, `m' = m - r`, and `A' = A.image (truncMap hm')`:
1. `|A| ≤ |F|^r * |A'|`, and
2. if `A` satisfies `IsFrostmanFinset κ_ν C A`, then `A'` satisfies
   `IsFrostmanFinset κ_ν (C * |F|^r) A'` at **every** intermediate scale `0 ≤ k ≤ m - r`. -/
theorem proj_all_scale_frostman {F : Type*} [Fintype F] [DecidableEq F] {m r : ℕ}
    (hr : r < m) {κ_ν C : ℝ} {A : Finset (TruncPoly F m)}
    (hF : IsFrostmanFinset κ_ν C A) :
    let m' : ℕ := m - r
    let hm' : m' ≤ m := Nat.sub_le m r
    let A' : Finset (TruncPoly F m') := A.image (truncMap hm')
    (A.card : ℝ) ≤ (Fintype.card F : ℝ) ^ r * (A'.card : ℝ) ∧
      IsFrostmanFinset κ_ν (C * (Fintype.card F : ℝ) ^ r) A' := by
  intro m' hm' A'
  have hsub_eq : m - m' = r := by dsimp only [m']; omega
  have hcard : (A.card : ℝ) ≤ (Fintype.card F : ℝ) ^ r * (A'.card : ℝ) := by
    simpa [hsub_eq] using card_le_pow_mul_card_image_truncMap hm' A
  refine ⟨hcard, hF.1.image _, fun k hk y => ?_⟩
  have hC_nn : 0 ≤ C := le_trans zero_le_one (isFrostmanFinset_C_ge_one hF)
  have hq_nn : (0 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.cast_nonneg _
  have hsub_img :
      A'.filter (fun z => truncMap hk z = y) ⊆
        (A.filter (fun a => truncMap (hk.trans hm') a = y)).image (truncMap hm') := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzA', hzy⟩
    rcases Finset.mem_image.mp hzA' with ⟨a, haA, rfl⟩
    exact Finset.mem_image.mpr
      ⟨a, Finset.mem_filter.mpr ⟨haA, by rw [← truncMap_comp hk hm' a, hzy]⟩, rfl⟩
  have hfilt_le :
      ((A'.filter (fun z => truncMap hk z = y)).card : ℝ) ≤
        ((A.filter (fun a => truncMap (hk.trans hm') a = y)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub_img).trans Finset.card_image_le
  have hA_frost := hF.2 k (hk.trans hm') y
  calc
    ((A'.filter (fun z => truncMap hk z = y)).card : ℝ)
        ≤ ((A.filter (fun a => truncMap (hk.trans hm') a = y)).card : ℝ) := hfilt_le
    _ ≤ C * (Fintype.card F : ℝ) ^ (-κ_ν * (k : ℝ)) * (A.card : ℝ) := hA_frost
    _ ≤ C * (Fintype.card F : ℝ) ^ (-κ_ν * (k : ℝ)) *
          ((Fintype.card F : ℝ) ^ r * (A'.card : ℝ)) := by
        refine mul_le_mul_of_nonneg_left hcard ?_
        exact mul_nonneg hC_nn (Real.rpow_nonneg hq_nn _)
    _ = C * (Fintype.card F : ℝ) ^ r *
          (Fintype.card F : ℝ) ^ (-κ_ν * (k : ℝ)) * (A'.card : ℝ) := by ring

end ProjectedFrostman

/-! ## Section 3: Valuation Shells, `tMul`, and Fiber-Ruzsa Non-Unit Reduction -/

section FiberRuzsaAndShells

/-- High-coefficient extraction `hiShift r hrk : TruncPoly F m → TruncPoly F k` for `r + k = m`,
returning the polynomial `(a.coeff (r + j))_{j < k}`. -/
def hiShift {F : Type*} {m k : ℕ} (r : ℕ) (hrk : r + k = m) (a : TruncPoly F m) :
    TruncPoly F k :=
  ⟨fun j => a.coeff ⟨r + j.1, by omega⟩⟩

@[simp] lemma hiShift_coeff {F : Type*} {m k : ℕ} (r : ℕ) (hrk : r + k = m)
    (a : TruncPoly F m) (j : Fin k) :
    (hiShift r hrk a).coeff j = a.coeff ⟨r + j.1, by omega⟩ := rfl

lemma hiShift_add {F : Type*} [Add F] {m k : ℕ} (r : ℕ) (hrk : r + k = m)
    (a b : TruncPoly F m) :
    hiShift r hrk (a + b) = hiShift r hrk a + hiShift r hrk b := by
  ext j
  rfl

lemma hiShift_mulShift {F : Type*} [Zero F] {m k : ℕ} (r : ℕ) (hrk : r + k = m)
    (x : TruncPoly F k) :
    hiShift r hrk (mulShift r hrk x) = x := by
  ext j
  simp [hiShift_coeff]

/-- Lift of a unit `u : (TruncPoly F (m - r))ˣ` into valuation shell `r` of `TruncPoly F m`:
`tMul r hr u = t^r * lift(u)`. -/
def tMul {F : Type*} [CommRing F] {m : ℕ} (r : ℕ) (hr : r < m)
    (u : (TruncPoly F (m - r))ˣ) : TruncPoly F m :=
  mulShift r (by omega) u.val

lemma tMul_mul_eq {F : Type*} [CommRing F] {m : ℕ} (r : ℕ) (hr : r < m)
    (u : (TruncPoly F (m - r))ˣ) (a : TruncPoly F m) :
    tMul r hr u * a =
      mulShift r (by omega : r + (m - r) = m) (u.val * truncMap (Nat.sub_le m r) a) := by
  unfold tMul
  rw [mul_comm, mul_mulShift (by omega : r + (m - r) = m) (Nat.sub_le m r) a u.val, mul_comm]

lemma tMul_injective {F : Type*} [CommRing F] {m : ℕ} (r : ℕ) (hr : r < m) :
    Function.Injective (tMul (F := F) (m := m) r hr) := by
  intro u₁ u₂ h
  apply Units.ext
  have hhi := congrArg (hiShift r (by omega : r + (m - r) = m)) h
  simpa [tMul, hiShift_mulShift] using hhi

/-- Exact valuation predicate on `TruncPoly F m`: `x` vanishes strictly below `r` and is
nonzero at index `r < m`. -/
def hasValuation {F : Type*} [Zero F] {m : ℕ} (r : ℕ) (x : TruncPoly F m) : Prop :=
  (∀ j : Fin m, j.1 < r → x.coeff j = 0) ∧ ∃ hr : r < m, x.coeff ⟨r, hr⟩ ≠ 0

instance instDecidableHasValuation {F : Type*} [Zero F] [DecidableEq F] {m : ℕ} (r : ℕ) :
    DecidablePred (hasValuation (F := F) (m := m) r) := fun x => by
  unfold hasValuation
  infer_instance

/-- On a finite field `F`, any `a : TruncPoly F m` (`0 < m`) with nonzero constant term is a unit. -/
lemma isUnit_of_coeff_zero_ne_zero {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hm : 0 < m) {a : TruncPoly F m} (ha : a.coeff ⟨0, hm⟩ ≠ 0) :
    IsUnit a := by
  have hinj : Function.Injective (fun x : TruncPoly F m => a * x) :=
    TruncPoly.mulLeft_injective_of_coeff_zero_ne_zero hm ha
  have hbij : Function.Bijective (fun x : TruncPoly F m => a * x) :=
    (Finite.injective_iff_bijective).mp hinj
  obtain ⟨b, hb⟩ := hbij.2 1
  exact ⟨⟨a, b, hb, by rw [mul_comm]; exact hb⟩, rfl⟩

/-- Every unit `u : (TruncPoly F m)ˣ` (`0 < m`) over a field `F` has nonzero constant term. -/
lemma coeff_zero_ne_zero_of_unit {F : Type*} [Field F] {m : ℕ}
    (hm : 0 < m) (u : (TruncPoly F m)ˣ) :
    u.val.coeff ⟨0, hm⟩ ≠ 0 := by
  intro h0
  have h1 : (u.val * u.inv).coeff ⟨0, hm⟩ = 1 := by
    rw [Units.val_inv, TruncPoly.one_coeff]
    simp
  have hmul : (u.val * u.inv).coeff ⟨0, hm⟩ = 0 := by
    rw [TruncPoly.mul_coeff]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hsum
    · have hi0 : i = ⟨0, hm⟩ := Fin.ext (by dsimp at hsum ⊢; omega)
      rw [hi0, h0, zero_mul]
    · rfl
  exact one_ne_zero (h1.symm.trans hmul)

lemma hasValuation_tMul {F : Type*} [Field F] {m : ℕ} (r : ℕ) (hr : r < m)
    (u : (TruncPoly F (m - r))ˣ) :
    hasValuation r (tMul r hr u) := by
  refine ⟨fun j hj => mulShift_coeff_of_lt (by omega : r + (m - r) = m) u.val hj, hr, ?_⟩
  have hle : r ≤ r := le_rfl
  rw [tMul, mulShift_coeff_of_le (by omega : r + (m - r) = m) u.val hle]
  have hidx : (⟨r - r, by omega⟩ : Fin (m - r)) = ⟨0, by omega⟩ := Fin.ext (Nat.sub_self r)
  rw [hidx]
  exact coeff_zero_ne_zero_of_unit (by omega) u

/-- The `r`-th valuation shell of `X : Finset (TruncPoly F m)`. -/
def valShell {F : Type*} [Zero F] [DecidableEq F] {m : ℕ}
    (X : Finset (TruncPoly F m)) (r : ℕ) : Finset (TruncPoly F m) :=
  X.filter (hasValuation r)

/-- The `r`-th valuation-shell unit slice `U_r ⊆ (TruncPoly F (m - r))ˣ` of `X`. -/
def unitSlice {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {m : ℕ}
    (X : Finset (TruncPoly F m)) (r : ℕ) (hr : r < m) : Finset (TruncPoly F (m - r))ˣ :=
  Finset.univ.filter (fun u => tMul r hr u ∈ X)

lemma unitSlice_image_tMul_eq_valShell {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (X : Finset (TruncPoly F m)) (r : ℕ) (hr : r < m) :
    (unitSlice X r hr).image (tMul r hr) = valShell X r := by
  ext x
  simp only [unitSlice, valShell, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, huX, rfl⟩
    exact ⟨huX, hasValuation_tMul r hr u⟩
  · rintro ⟨hxX, hxzero, _, hxne⟩
    let a : TruncPoly F (m - r) := hiShift r (by omega) x
    have ha0 : a.coeff ⟨0, by omega⟩ ≠ 0 := by
      simpa [a, hiShift_coeff] using hxne
    obtain ⟨u, hu⟩ := isUnit_of_coeff_zero_ne_zero (by omega) ha0
    have htMul_eq : tMul r hr u = x := by
      ext i
      unfold tMul
      by_cases hi : r ≤ i.1
      · rw [mulShift_coeff_of_le (by omega : r + (m - r) = m) u.val hi, hu]
        simp only [a, hiShift_coeff]
        congr 1
        ext
        dsimp only
        omega
      · rw [mulShift_coeff_of_lt (by omega : r + (m - r) = m) u.val (not_le.mp hi)]
        exact (hxzero i (not_le.mp hi)).symm
    exact ⟨u, htMul_eq.symm ▸ hxX, htMul_eq⟩

lemma card_unitSlice_eq_card_valShell {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (X : Finset (TruncPoly F m)) (r : ℕ) (hr : r < m) :
    (unitSlice X r hr).card = (valShell X r).card := by
  rw [← unitSlice_image_tMul_eq_valShell X r hr,
    Finset.card_image_of_injective _ (tMul_injective r hr)]

/-- Exact truncation correspondence on `unitSlice X r hr`: for `k ≤ m - r` and
`y : (TruncPoly F k)ˣ`, elements `u ∈ unitSlice X r hr` with `truncUnitHom hk u = y` inject into
elements `x ∈ X` with `truncMap (r + k ≤ m) x = mulShift r rfl y.val`. -/
lemma card_filter_unitSlice_truncUnitHom_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m r k : ℕ} (hr : r < m) (hk : k ≤ m - r)
    (X : Finset (TruncPoly F m)) (y : (TruncPoly F k)ˣ) :
    ((unitSlice X r hr).filter (fun u => truncUnitHom hk u = y)).card ≤
      (X.filter (fun x => truncMap (by omega : r + k ≤ m) x = mulShift r rfl y.val)).card := by
  refine Finset.card_le_card_of_injOn (tMul r hr) ?_ (fun _ _ _ _ h => tMul_injective r hr h)
  intro u hu
  rw [Finset.mem_coe, Finset.mem_filter] at hu ⊢
  rcases hu with ⟨huSlice, huy⟩
  have huX : tMul r hr u ∈ X := (Finset.mem_filter.mp huSlice).2
  refine ⟨huX, ?_⟩
  ext i
  rw [truncMap_coeff]
  by_cases hi : r ≤ i.1
  · rw [tMul, mulShift_coeff_of_le (by omega : r + (m - r) = m) u.val hi,
      mulShift_coeff_of_le rfl y.val hi]
    have hyval : truncMap hk u.val = y.val := by
      have := congrArg Units.val huy
      simpa using this
    have hcoeff := congrArg (fun p : TruncPoly F k => p.coeff ⟨i.1 - r, by omega⟩) hyval
    simpa [truncMap_coeff] using hcoeff
  · rw [tMul, mulShift_coeff_of_lt (by omega : r + (m - r) = m) u.val (not_le.mp hi),
      mulShift_coeff_of_lt rfl y.val (not_le.mp hi)]

/-- Disjoint decomposition of any `X : Finset (TruncPoly F m)` into the high-valuation tail
`truncMap hR x = 0` and the valuation shells `valShell X r` for `r < R`. -/
lemma card_eq_tail_add_sum_valShell {F : Type*} [Zero F] [DecidableEq F] {m R : ℕ}
    (hR : R ≤ m) (X : Finset (TruncPoly F m)) :
    X.card =
      (X.filter (fun x => truncMap hR x = 0)).card +
        ∑ r ∈ Finset.range R, (valShell X r).card := by
  have hdisj_shells :
      Set.PairwiseDisjoint (Finset.range R : Set ℕ) (fun r => valShell X r) := by
    intro r₁ _ r₂ _ hne
    change Disjoint (valShell X r₁) (valShell X r₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases (Finset.mem_filter.mp hx₁).2 with ⟨hz₁, hr₁, hne₁⟩
    rcases (Finset.mem_filter.mp hx₂).2 with ⟨hz₂, hr₂, hne₂⟩
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hne₁ (hz₂ ⟨r₁, hr₁⟩ hlt)
    · exact hne₂ (hz₁ ⟨r₂, hr₂⟩ hgt)
  have hdisj_tail :
      Disjoint (X.filter (fun x => truncMap hR x = 0))
        ((Finset.range R).biUnion (fun r => valShell X r)) := by
    rw [Finset.disjoint_left]
    intro x hx_tail hx_shell
    have hzero : truncMap hR x = 0 := (Finset.mem_filter.mp hx_tail).2
    rcases Finset.mem_biUnion.mp hx_shell with ⟨r, hrR, hxr⟩
    have hr_lt : r < R := Finset.mem_range.mp hrR
    rcases (Finset.mem_filter.mp hxr).2 with ⟨_, hr_m, hne⟩
    have hc := congrArg (fun p : TruncPoly F R => p.coeff ⟨r, hr_lt⟩) hzero
    simp only [truncMap_coeff, TruncPoly.zero_coeff] at hc
    exact hne hc
  have hunion :
      X = X.filter (fun x => truncMap hR x = 0) ∪
            (Finset.range R).biUnion (fun r => valShell X r) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, valShell]
    constructor
    · intro hx
      by_cases h0 : truncMap hR x = 0
      · exact Or.inl ⟨hx, h0⟩
      · right
        have hex : ∃ k : ℕ, ∃ hk : k < R, x.coeff ⟨k, lt_of_lt_of_le hk hR⟩ ≠ 0 := by
          by_contra hall
          push Not at hall
          apply h0
          ext j
          simpa [truncMap_coeff] using hall j.1 j.2
        classical
        let P : ℕ → Prop := fun k => ∃ hk : k < R, x.coeff ⟨k, lt_of_lt_of_le hk hR⟩ ≠ 0
        have hP : ∃ k, P k := hex
        let r : ℕ := Nat.find hP
        have hrP : P r := Nat.find_spec hP
        rcases hrP with ⟨hrR, hrne⟩
        refine ⟨r, hrR, hx, ?_, lt_of_lt_of_le hrR hR, hrne⟩
        intro j hj
        by_contra hjne
        have hjR : j.1 < R := lt_trans hj hrR
        exact Nat.find_min hP hj ⟨hjR, hjne⟩
    · rintro (⟨hx, _⟩ | ⟨_, _, hx, _⟩) <;> exact hx
  conv_lhs => rw [hunion]
  rw [Finset.card_union_of_disjoint hdisj_tail, Finset.card_biUnion hdisj_shells]

/-- Heavy mod-`t^r` fiber extraction: for any nonempty `A : Finset (TruncPoly F m)` and `r < m`,
there exists a fiber `B_w ⊆ TruncPoly F (m - r)` with `|A| ≤ |F|^r * |B_w|` such that for EVERY
unit `u : (TruncPoly F (m - r))ˣ`,
`|B_w + u • A'| ≤ |A + (tMul r hr u) • A|`, where `A' = A.image (truncMap (Nat.sub_le m r))`. -/
lemma exists_heavy_mod_fiber {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {m r : ℕ} (hr : r < m) {A : Finset (TruncPoly F m)} (hA : A.Nonempty) :
    let m' : ℕ := m - r
    let A' : Finset (TruncPoly F m') := A.image (truncMap (Nat.sub_le m r))
    ∃ B_w : Finset (TruncPoly F m'),
      B_w.Nonempty ∧
      (A.card : ℝ) ≤ (Fintype.card F : ℝ) ^ r * (B_w.card : ℝ) ∧
      ∀ u : (TruncPoly F m')ˣ,
        (B_w + u • A').card ≤ (A + (tMul r hr u) • A).card := by
  intro m' A'
  have hr_le : r ≤ m := hr.le
  have hrk : r + m' = m := by dsimp only [m']; omega
  -- Pigeonhole over TruncPoly F r to find a heavy mod-t^r fiber A_w
  have huniv_ne : (Finset.univ : Finset (TruncPoly F r)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨w, _, hw_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (TruncPoly F r))
      (fun w => (A.filter (fun a => truncMap hr_le a = w)).card) huniv_ne
  let A_w : Finset (TruncPoly F m) := A.filter (fun a => truncMap hr_le a = w)
  have hAw_card_nat : A.card ≤ Fintype.card F ^ r * A_w.card := by
    have hsum : A.card = ∑ z : TruncPoly F r, (A.filter (fun a => truncMap hr_le a = z)).card :=
      Finset.card_eq_sum_card_fiberwise (f := truncMap hr_le) (t := Finset.univ)
        (fun a _ => Finset.mem_univ _)
    calc
      A.card = ∑ z : TruncPoly F r, (A.filter (fun a => truncMap hr_le a = z)).card := hsum
      _ ≤ ∑ _z : TruncPoly F r, A_w.card :=
            Finset.sum_le_sum fun z _ => hw_max z (Finset.mem_univ z)
      _ = Fintype.card (TruncPoly F r) * A_w.card := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = Fintype.card F ^ r * A_w.card := by rw [TruncPoly.card_truncPoly]
  let B_w : Finset (TruncPoly F m') := A_w.image (hiShift r hrk)
  have hinj_Aw : Set.InjOn (hiShift r hrk) (A_w : Set (TruncPoly F m)) := by
    intro a₁ ha₁ a₂ ha₂ hEq
    have hw₁ : truncMap hr_le a₁ = w := (Finset.mem_filter.mp (Finset.mem_coe.mp ha₁)).2
    have hw₂ : truncMap hr_le a₂ = w := (Finset.mem_filter.mp (Finset.mem_coe.mp ha₂)).2
    ext i
    by_cases hi : i.1 < r
    · have h1 := congrArg (fun p : TruncPoly F r => p.coeff ⟨i.1, hi⟩) hw₁
      have h2 := congrArg (fun p : TruncPoly F r => p.coeff ⟨i.1, hi⟩) hw₂
      simpa [truncMap_coeff] using h1.trans h2.symm
    · have hj : i.1 - r < m' := by omega
      have h12 := congrArg (fun p : TruncPoly F m' => p.coeff ⟨i.1 - r, hj⟩) hEq
      simp only [hiShift_coeff] at h12
      have hidx : (⟨r + (i.1 - r), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
      rwa [hidx] at h12
  have hBw_card : B_w.card = A_w.card := Finset.card_image_of_injOn hinj_Aw
  have hBw_ne : B_w.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : B_w.card = 0 := by rw [hemp, Finset.card_empty]
    rw [← hBw_card, h0, mul_zero] at hAw_card_nat
    exact (Nat.not_lt.mpr hAw_card_nat) hA.card_pos
  have hBw_bound : (A.card : ℝ) ≤ (Fintype.card F : ℝ) ^ r * (B_w.card : ℝ) := by
    rw [hBw_card]
    exact_mod_cast hAw_card_nat
  refine ⟨B_w, hBw_ne, hBw_bound, fun u => ?_⟩
  have hsub : B_w + u • A' ⊆ (A + (tMul r hr u) • A).image (hiShift r hrk) := by
    intro z hz
    rcases Finset.mem_add.mp hz with ⟨b, hb, c, hc, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨a₁, ha₁_Aw, rfl⟩
    have ha₁_A : a₁ ∈ A := (Finset.mem_filter.mp ha₁_Aw).1
    rcases Finset.mem_smul_finset.mp hc with ⟨a', ha', rfl⟩
    rcases Finset.mem_image.mp ha' with ⟨a₂, ha₂_A, rfl⟩
    refine Finset.mem_image.mpr ⟨a₁ + tMul r hr u * a₂, ?_, ?_⟩
    · refine Finset.mem_add.mpr ⟨a₁, ha₁_A, tMul r hr u * a₂, ?_, rfl⟩
      exact Finset.mem_smul_finset.mpr ⟨a₂, ha₂_A, rfl⟩
    · rw [hiShift_add, tMul_mul_eq, hiShift_mulShift]
      rfl
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- **Fiber-Ruzsa Non-Unit Reduction**:
For `r < m`, `m' = m - r`, nonempty `A : Finset (TruncPoly F m)`, `A' = A.image (truncMap hm')`,
and `U_bad : Finset (TruncPoly F m')ˣ` with `u₀ ∈ U_bad`:
1. There exists a heavy mod-`t^r` fiber `B_w ⊆ TruncPoly F m'` (`|A| ≤ |F|^r * |B_w|`) satisfying
   `|B_w + u • A'| ≤ |A + (tMul r hr u) • A|` for all `u : (TruncPoly F m')ˣ`; and
2. If `|A + (tMul r hr u) • A| ≤ K * |A|` for all `u ∈ U_bad` (`0 ≤ K`), then for every
   `u ∈ U_bad`,
   `|(A' + ((-u₀⁻¹ * u : (TruncPoly F m')ˣ) • A'))| ≤ K² * |F|^(3 * r) * |A'|`. -/
theorem fiber_ruzsa_nonunit_reduction {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {m r : ℕ} (hr : r < m) {A : Finset (TruncPoly F m)} (hA : A.Nonempty)
    {U_bad : Finset (TruncPoly F (m - r))ˣ} {u₀ : (TruncPoly F (m - r))ˣ} (hu₀ : u₀ ∈ U_bad)
    {K : ℝ} (hK : 0 ≤ K)
    (hsmall : ∀ u ∈ U_bad, ((A + (tMul r hr u) • A).card : ℝ) ≤ K * (A.card : ℝ)) :
    let m' : ℕ := m - r
    let A' : Finset (TruncPoly F m') := A.image (truncMap (Nat.sub_le m r))
    ∀ u ∈ U_bad,
      ((A' + ((-u₀⁻¹ * u : (TruncPoly F m')ˣ) • A')).card : ℝ) ≤
        K ^ 2 * (Fintype.card F : ℝ) ^ (3 * r) * (A'.card : ℝ) := by
  intro m' A' u hu
  obtain ⟨B_w, hBw_ne, hBw_bound, hBw_sum⟩ := exists_heavy_mod_fiber hr hA
  have hq_ge1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
    have : 0 < Fintype.card F := Fintype.card_pos_iff.mpr ⟨0⟩
    exact_mod_cast this
  have hA'_bound : (A.card : ℝ) ≤ (Fintype.card F : ℝ) ^ r * (A'.card : ℝ) := by
    have h := card_le_pow_mul_card_image_truncMap (Nat.sub_le m r) A
    have hsub : m - (m - r) = r := by omega
    simpa [hsub, A'] using h
  -- Relate A' + (-u₀⁻¹ * u) • A' to u • A' - u₀ • A' via the unit (-u₀)
  let v : (TruncPoly F m')ˣ := -u₀⁻¹ * u
  have hcard_eq : (A' + v • A').card = (u • A' - u₀ • A').card := by
    have hsmul_eq : (-u₀ : (TruncPoly F m')ˣ) • (A' + v • A') = u • A' - u₀ • A' := by
      ext z
      simp only [Finset.mem_smul_finset, Finset.mem_add, Finset.mem_sub, Units.smul_def, smul_eq_mul]
      constructor
      · rintro ⟨_, ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
        refine ⟨u.val * y, ⟨y, hy, rfl⟩, u₀.val * x, ⟨x, hx, rfl⟩, ?_⟩
        have hv : ((-u₀ : (TruncPoly F m')ˣ) : TruncPoly F m') * (v : TruncPoly F m') =
            (u : TruncPoly F m') := by
          dsimp only [v]
          simp [← mul_assoc]
        symm
        calc
          ((-u₀ : (TruncPoly F m')ˣ) : TruncPoly F m') * (x + (v : TruncPoly F m') * y)
              = ((-u₀ : (TruncPoly F m')ˣ) : TruncPoly F m') * x +
                  (((-u₀ : (TruncPoly F m')ˣ) : TruncPoly F m') * (v : TruncPoly F m')) * y := by
                ring
          _ = -u₀.val * x + u.val * y := by rw [hv]; simp
          _ = u.val * y - u₀.val * x := by ring
      · rintro ⟨_, ⟨y, hy, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨x + (v : TruncPoly F m') * y, ⟨x, hx, (v : TruncPoly F m') * y, ⟨y, hy, rfl⟩, rfl⟩,
          ?_⟩
        have hv : ((-u₀ : (TruncPoly F m')ˣ) : TruncPoly F m') * (v : TruncPoly F m') =
            (u : TruncPoly F m') := by
          dsimp only [v]
          simp [← mul_assoc]
        calc
          ((-u₀ : (TruncPoly F m')ˣ) : TruncPoly F m') * (x + (v : TruncPoly F m') * y)
              = ((-u₀ : (TruncPoly F m')ˣ) : TruncPoly F m') * x +
                  (((-u₀ : (TruncPoly F m')ˣ) : TruncPoly F m') * (v : TruncPoly F m')) * y := by
                ring
          _ = -u₀.val * x + u.val * y := by rw [hv]; simp
          _ = u.val * y - u₀.val * x := by ring
    rw [← hsmul_eq]
    symm
    exact Finset.card_smul_finset (-u₀) (A' + v • A')
  -- Apply Ruzsa's triangle inequality: |u•A' - u₀•A'| * |B_w| ≤ |u•A' + B_w| * |u₀•A' + B_w|
  have hruzsa :
      ((u • A' - u₀ • A').card : ℝ) * (B_w.card : ℝ) ≤
        ((B_w + u • A').card : ℝ) * ((B_w + u₀ • A').card : ℝ) := by
    have hnat := Finset.ruzsa_triangle_inequality_sub_add_add (u • A') B_w (u₀ • A')
    rw [add_comm (u • A') B_w, add_comm (u₀ • A') B_w] at hnat
    exact_mod_cast hnat
  have hbu : ((B_w + u • A').card : ℝ) ≤ K * (A.card : ℝ) :=
    (Nat.cast_le.mpr (hBw_sum u)).trans (hsmall u hu)
  have hbu₀ : ((B_w + u₀ • A').card : ℝ) ≤ K * (A.card : ℝ) :=
    (Nat.cast_le.mpr (hBw_sum u₀)).trans (hsmall u₀ hu₀)
  have hBw_pos : (0 : ℝ) < (B_w.card : ℝ) := Nat.cast_pos.mpr hBw_ne.card_pos
  have hmul :
      ((u • A' - u₀ • A').card : ℝ) * (B_w.card : ℝ) ≤
        (K ^ 2 * (Fintype.card F : ℝ) ^ (2 * r) * (A'.card : ℝ)) * (B_w.card : ℝ) := by
    calc
      ((u • A' - u₀ • A').card : ℝ) * (B_w.card : ℝ)
          ≤ ((B_w + u • A').card : ℝ) * ((B_w + u₀ • A').card : ℝ) := hruzsa
      _ ≤ (K * (A.card : ℝ)) * (K * (A.card : ℝ)) :=
            mul_le_mul hbu hbu₀ (Nat.cast_nonneg _) (mul_nonneg hK (Nat.cast_nonneg _))
      _ = K ^ 2 * ((A.card : ℝ) * (A.card : ℝ)) := by ring
      _ ≤ K ^ 2 * (((Fintype.card F : ℝ) ^ r * (A'.card : ℝ)) *
            ((Fintype.card F : ℝ) ^ r * (B_w.card : ℝ))) := by
            gcongr
      _ = (K ^ 2 * (Fintype.card F : ℝ) ^ (2 * r) * (A'.card : ℝ)) * (B_w.card : ℝ) := by
            rw [two_mul, pow_add]; ring
  have h2r :
      ((A' + v • A').card : ℝ) ≤ K ^ 2 * (Fintype.card F : ℝ) ^ (2 * r) * (A'.card : ℝ) := by
    rw [hcard_eq]
    exact le_of_mul_le_mul_right hmul hBw_pos
  have hpow_le : (Fintype.card F : ℝ) ^ (2 * r) ≤ (Fintype.card F : ℝ) ^ (3 * r) :=
    pow_le_pow_right₀ hq_ge1 (by omega)
  exact h2r.trans (by gcongr)

end FiberRuzsaAndShells

/-! ## Section 4: `L²`-Flattening to Sumset Expansion (`l2_flattening_to_sumset_expansion`) -/

section L2ToSumsetExpansion

/-- Support containment for `addConv (uniformMeasure A') (unitMulPush v (uniformMeasure A'))`:
it vanishes identically outside `A' + v • A'`. -/
lemma addConv_uniformMeasure_eq_zero_of_not_mem {R : Type*} [Fintype R] [CommRing R] [DecidableEq R]
    (A' : Finset R) (v : Rˣ) {x : R} (hx : x ∉ A' + v • A') :
    addConv (uniformMeasure A') (unitMulPush v (uniformMeasure A')) x = 0 := by
  unfold addConv unitMulPush uniformMeasure
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : y ∈ A'
  · by_cases hvy : (v⁻¹ : Rˣ).val * (x - y) ∈ A'
    · exfalso
      apply hx
      refine Finset.mem_add.mpr ⟨y, hy, x - y, ?_, add_sub_cancel y x⟩
      refine Finset.mem_smul_finset.mpr ⟨(v⁻¹ : Rˣ).val * (x - y), hvy, ?_⟩
      simp only [Units.smul_def, smul_eq_mul, ← mul_assoc, Units.mul_inv, one_mul]
    · simp [hy, hvy]
  · simp [hy]

/-- Cauchy–Schwarz energy-to-support lower bound:
`(|A' + v • A'| : ℝ)⁻¹ ≤ l2NormSq (addConv (uniformMeasure A') (unitMulPush v (uniformMeasure A')))`. -/
lemma inv_card_add_smul_le_l2NormSq {R : Type*} [Fintype R] [CommRing R] [DecidableEq R]
    {A' : Finset R} (hA' : A'.Nonempty) (v : Rˣ) :
    ((A' + v • A').card : ℝ)⁻¹ ≤
      l2NormSq (addConv (uniformMeasure A') (unitMulPush v (uniformMeasure A'))) := by
  set ν : R → ℝ := uniformMeasure A'
  set f : R → ℝ := addConv ν (unitMulPush v ν)
  set S : Finset R := A' + v • A'
  have hS_ne : S.Nonempty := hA'.add (hA'.smul_finset)
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hsum_S : ∑ x ∈ S, f x = 1 := by
    have hsub : ∑ x ∈ S, f x = ∑ x : R, f x := by
      refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_
      exact addConv_uniformMeasure_eq_zero_of_not_mem A' v hx
    rw [hsub, addConv_sum, unitMulPush_sum, sum_uniformMeasure hA', mul_one]
  have hl2_eq : l2NormSq f = ∑ x ∈ S, (f x) ^ 2 := by
    unfold l2NormSq
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_
    dsimp only [f, ν]
    rw [addConv_uniformMeasure_eq_zero_of_not_mem A' v hx, zero_pow two_ne_zero]
  have hcs : (1 : ℝ) ≤ (S.card : ℝ) * l2NormSq f := by
    rw [hl2_eq]
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) f
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    rwa [hsum_S, one_pow] at h
  rw [inv_le_iff_one_le_mul₀ hS_pos, mul_comm]
  exact hcs

/-- **`L²`-Flattening to Sumset Expansion**:
For any nonempty `A' : Finset (TruncPoly F m')`, nonempty `V : Finset (TruncPoly F m')ˣ`, and
`θ > 0`, if the `V`-averaged `L²` norm squared of `addConv (uniformMeasure A') (unitMulPush v (uniformMeasure A'))`
is at most `θ * l2NormSq (uniformMeasure A')`, then there exists `v ∈ V` such that
`θ⁻¹ * |A'| ≤ |A' + v • A'|`. -/
theorem l2_flattening_to_sumset_expansion {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {m' : ℕ} {A' : Finset (TruncPoly F m')} (hA' : A'.Nonempty)
    {V : Finset (TruncPoly F m')ˣ} (hV : V.Nonempty)
    {θ : ℝ} (hθ : 0 < θ)
    (hflat :
      ∑ v ∈ V, (V.card : ℝ)⁻¹ *
          l2NormSq (addConv (uniformMeasure A') (unitMulPush v (uniformMeasure A'))) ≤
        θ * l2NormSq (uniformMeasure A')) :
    ∃ v ∈ V, θ⁻¹ * (A'.card : ℝ) ≤ ((A' + v • A').card : ℝ) := by
  have hex : ∃ v ∈ V,
      l2NormSq (addConv (uniformMeasure A') (unitMulPush v (uniformMeasure A'))) ≤
        θ * l2NormSq (uniformMeasure A') := by
    by_contra hall
    push Not at hall
    have hV_pos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hV.card_pos
    have hstrict :
        ∑ _v ∈ V, (V.card : ℝ)⁻¹ * (θ * l2NormSq (uniformMeasure A')) <
          ∑ v ∈ V, (V.card : ℝ)⁻¹ *
            l2NormSq (addConv (uniformMeasure A') (unitMulPush v (uniformMeasure A'))) := by
      refine Finset.sum_lt_sum_of_nonempty hV fun v hv => ?_
      exact mul_lt_mul_of_pos_left (hall v hv) (inv_pos.mpr hV_pos)
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hV_pos.ne', one_mul] at hstrict
    linarith
  obtain ⟨v, hv, hv_le⟩ := hex
  refine ⟨v, hv, ?_⟩
  have hcs := inv_card_add_smul_le_l2NormSq hA' v
  rw [l2NormSq_uniformMeasure hA'] at hv_le
  have hcomb : ((A' + v • A').card : ℝ)⁻¹ ≤ θ * (A'.card : ℝ)⁻¹ := hcs.trans hv_le
  have hS_pos : (0 : ℝ) < ((A' + v • A').card : ℝ) :=
    Nat.cast_pos.mpr (hA'.add hA'.smul_finset).card_pos
  have hA'_pos : (0 : ℝ) < (A'.card : ℝ) := Nat.cast_pos.mpr hA'.card_pos
  have h1 : (A'.card : ℝ) ≤ θ * ((A' + v • A').card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcomb hS_pos.le) hA'_pos.le
    have hL : ((A' + v • A').card : ℝ) * ((A' + v • A').card : ℝ)⁻¹ * (A'.card : ℝ) =
        (A'.card : ℝ) := by
      rw [mul_inv_cancel₀ hS_pos.ne', one_mul]
    have hR : ((A' + v • A').card : ℝ) * (θ * (A'.card : ℝ)⁻¹) * (A'.card : ℝ) =
        θ * ((A' + v • A').card : ℝ) := by
      field_simp [hA'_pos.ne']
    linarith
  calc
    θ⁻¹ * (A'.card : ℝ) ≤ θ⁻¹ * (θ * ((A' + v • A').card : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hθ.le)
    _ = ((A' + v • A').card : ℝ) := by
      rw [← mul_assoc, inv_mul_cancel₀ hθ.ne', one_mul]

end L2ToSumsetExpansion

/-! ## Section 5: Non-Unit Baby Projection Theorems (Sub-Half & Unconditional Super-Half) -/

section NonUnitBabyProjection

/-- Elementary exponential-vs-linear threshold: for any `q > 1`, `c > 0`, and `γ > 0`,
there exists `m₂ : ℕ` such that for all `m ≥ m₂`, `(m : ℝ) ≤ c * q ^ (γ * m)`. -/
private lemma exists_m_linear_le_const_mul_rpow {q c γ : ℝ}
    (hq : 1 < q) (hc : 0 < c) (hγ : 0 < γ) :
    ∃ m₂ : ℕ, ∀ m : ℕ, m₂ ≤ m → (m : ℝ) ≤ c * q ^ (γ * (m : ℝ)) := by
  have hq_pos : 0 < q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos hq
  set a : ℝ := γ * Real.log q
  have ha_pos : 0 < a := mul_pos hγ hlogq
  let m₂ : ℕ := Nat.ceil (4 / (c * a ^ 2)) + 1
  refine ⟨m₂, fun m hm => ?_⟩
  have hm_ge : 4 / (c * a ^ 2) ≤ (m : ℝ) := by
    have h1 : Nat.ceil (4 / (c * a ^ 2)) ≤ m := le_trans (by omega) hm
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hexp_ge : (a * (m : ℝ) / 2) ^ 2 ≤ q ^ (γ * (m : ℝ)) := by
    have hy : a * (m : ℝ) / 2 ≤ Real.exp (a * (m : ℝ) / 2) := by
      have h := Real.add_one_le_exp (a * (m : ℝ) / 2)
      linarith
    have hsq : (a * (m : ℝ) / 2) ^ 2 ≤ (Real.exp (a * (m : ℝ) / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hy 2
    have hrew : (Real.exp (a * (m : ℝ) / 2)) ^ 2 = q ^ (γ * (m : ℝ)) := by
      rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hq_pos]
      congr 1
      dsimp only [a]
      push_cast
      ring
    rwa [hrew] at hsq
  have h1_le : (1 : ℝ) ≤ c * (a ^ 2 / 4) * (m : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hm_ge (by positivity : (0 : ℝ) ≤ c * a ^ 2 / 4)
    have hL : (c * a ^ 2 / 4) * (4 / (c * a ^ 2)) = 1 := by
      field_simp [hc.ne', ha_pos.ne']
    have hR : (c * a ^ 2 / 4) * (m : ℝ) = c * (a ^ 2 / 4) * (m : ℝ) := by ring
    linarith
  calc
    (m : ℝ) = 1 * (m : ℝ) := (one_mul _).symm
    _ ≤ (c * (a ^ 2 / 4) * (m : ℝ)) * (m : ℝ) := mul_le_mul_of_nonneg_right h1_le hm_nn
    _ = c * (a * (m : ℝ) / 2) ^ 2 := by ring
    _ ≤ c * q ^ (γ * (m : ℝ)) := mul_le_mul_of_nonneg_left hexp_ge hc.le

/-- Core valuation-shell assembly for non-unit baby projection: given a scale-`m'` `L²`-flattening
oracle on every heavy bad unit slice `V = (-u₀⁻¹) * U_bad`, constructs `Y ⊆ X` with
`|Y| ≥ (1 - q^{-ε m}) |X|` and `|A + x • A| ≥ q^{c_baby m} |A|` for every `x ∈ Y`. -/
private lemma nonunit_baby_projection_core
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {κ_ν κ_σ η ε_flat ε₀ ε_baby ε : ℝ} {m m₀_flat : ℕ}
    (hκσ_pos : 0 < κ_σ) (hκσ_lt1 : κ_σ < 1)
    (hη_pos : 0 < η) (hη_lt1 : η < 1)
    (hεflat_pos : 0 < ε_flat) (hε₀_pos : 0 < ε₀)
    (hε_pos : 0 < ε) (hε_le : ε ≤ ε_baby)
    (hεb_eta : ε_baby ≤ κ_σ * η / 6)
    (hεb_e0 : ε_baby ≤ κ_σ * ε₀ / 8)
    (hεb_flat : ε_baby ≤ κ_σ * ε_flat / 36)
    (hm_ge_flat : 2 * m₀_flat ≤ m)
    (hm_ge_2 : 2 ≤ m)
    (hm_tail :
      (m : ℝ) ≤ (1 - (Fintype.card F : ℝ) ^ (-κ_σ / 3)) *
        (Fintype.card F : ℝ) ^ (ε_baby * (m : ℝ)))
    {A X : Finset (TruncPoly F m)}
    (hA_frost : IsFrostmanFinset κ_ν ((Fintype.card F : ℝ) ^ (ε * (m : ℝ))) A)
    (hA_card : (A.card : ℝ) ≤ (Fintype.card F : ℝ) ^ ((1 - η) * (m : ℝ)))
    (hX_frost : IsFrostmanFinset κ_σ ((Fintype.card F : ℝ) ^ (ε * (m : ℝ))) X)
    (hflat_oracle :
      ∀ (r : ℕ) (hr : r < m),
        r < Nat.ceil (3 * ε * (m : ℝ) / κ_σ) →
        let m' : ℕ := m - r
        ∀ (U_bad : Finset (TruncPoly F m')ˣ) (u₀ : (TruncPoly F m')ˣ),
          U_bad ⊆ unitSlice X r hr →
          u₀ ∈ U_bad →
          (Fintype.card F : ℝ) ^ (-2 * ε_baby * (m : ℝ)) * (X.card : ℝ) < (U_bad.card : ℝ) →
          let A' : Finset (TruncPoly F m') := A.image (truncMap (Nat.sub_le m r))
          let V : Finset (TruncPoly F m')ˣ := U_bad.image (fun u => -u₀⁻¹ * u)
          m₀_flat ≤ m' →
          (Fintype.card F : ℝ) ^ (-(1 - η / 2) * (m' : ℝ)) ≤ l2NormSq (uniformMeasure A') →
          (∀ (k : ℕ) (hk : k ≤ m'), ((η / 2) / 8) * (m' : ℝ) ≤ (k : ℝ) →
            ∀ y : TruncPoly F k,
              pushProj hk (uniformMeasure A') y ≤
                (Fintype.card F : ℝ) ^ (-κ_ν * (k : ℝ) + ε₀ * (m' : ℝ))) →
          (∀ (k : ℕ) (hk : k ≤ m'), 1 ≤ k →
            ∀ y : (TruncPoly F k)ˣ,
              pushProjUnit hk (uniformMeasure V) y ≤
                (Fintype.card F : ℝ) ^ (-κ_σ * (k : ℝ) + ε₀ * (m' : ℝ))) →
          ∑ b : (TruncPoly F m')ˣ, uniformMeasure V b *
              l2NormSq (addConv (uniformMeasure A') (unitMulPush b (uniformMeasure A'))) ≤
            (Fintype.card F : ℝ) ^ (-ε_flat * (m' : ℝ)) * l2NormSq (uniformMeasure A')) :
    ∃ Y : Finset (TruncPoly F m),
      Y ⊆ X ∧
      (1 - (Fintype.card F : ℝ) ^ (-ε * (m : ℝ))) * (X.card : ℝ) ≤ (Y.card : ℝ) ∧
      ∀ x ∈ Y,
        (Fintype.card F : ℝ) ^ ((ε_flat / 8) * (m : ℝ)) * (A.card : ℝ) ≤
          ((A + x • A).card : ℝ) := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_gt1 : (1 : ℝ) < q := by
    dsimp only [q]
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  have hq_pos : (0 : ℝ) < q := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hεb_pos : 0 < ε_baby := lt_of_lt_of_le hε_pos hε_le
  set c_baby : ℝ := ε_flat / 8
  set X_bad : Finset (TruncPoly F m) :=
    X.filter (fun x => ((A + x • A).card : ℝ) < q ^ (c_baby * (m : ℝ)) * (A.card : ℝ))
  set Y : Finset (TruncPoly F m) := X \ X_bad
  have hY_sub : Y ⊆ X := Finset.sdiff_subset
  have hY_good : ∀ x ∈ Y, q ^ (c_baby * (m : ℝ)) * (A.card : ℝ) ≤ ((A + x • A).card : ℝ) := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxX, hxnot⟩
    by_contra hlt
    push Not at hlt
    exact hxnot (Finset.mem_filter.mpr ⟨hxX, hlt⟩)
  -- Shell cutoff R = ⌈3 ε m / κ_σ⌉
  set R : ℕ := Nat.ceil (3 * ε * (m : ℝ) / κ_σ)
  have hR_le_m : R ≤ m := by
    have hlt_add : (R : ℝ) < 3 * ε * (m : ℝ) / κ_σ + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h3 : 3 * ε / κ_σ ≤ 1 / 2 := by
      have h1 : 3 * ε_baby ≤ κ_σ * η / 2 := by linarith
      have h2 : κ_σ * η / 2 ≤ κ_σ / 2 := by nlinarith
      rw [div_le_iff₀ hκσ_pos]
      linarith
    have h3m : 3 * ε * (m : ℝ) / κ_σ ≤ (1 / 2) * (m : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h3 hm_pos.le
      have hrew : 3 * ε / κ_σ * (m : ℝ) = 3 * ε * (m : ℝ) / κ_σ := by ring
      linarith
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_2
    have hR_lt : (R : ℝ) < (m : ℝ) + 1 := by linarith
    have hR_le_real : (R : ℝ) ≤ (m : ℝ) := by
      have hnat : R < m + 1 := by exact_mod_cast hR_lt
      exact_mod_cast (Nat.le_of_lt_succ hnat)
    exact_mod_cast hR_le_real
  -- Step 1: High-valuation tail bound
  have htail_bound :
      ((X_bad.filter (fun x => truncMap hR_le_m x = 0)).card : ℝ) ≤
        q ^ (-κ_σ / 3) * q ^ (-ε * (m : ℝ)) * (X.card : ℝ) := by
    have hsub : X_bad.filter (fun x => truncMap hR_le_m x = 0) ⊆
        X.filter (fun x => truncMap hR_le_m x = 0) :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    have hcard_le :
        ((X_bad.filter (fun x => truncMap hR_le_m x = 0)).card : ℝ) ≤
          ((X.filter (fun x => truncMap hR_le_m x = 0)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hXf := hX_frost.2 R hR_le_m 0
    have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by
      have h1 : 1 ≤ R := Nat.ceil_pos.mpr (by positivity)
      exact_mod_cast h1
    have hR_ge_div : 3 * ε * (m : ℝ) / κ_σ ≤ (R : ℝ) := Nat.le_ceil _
    have hκR_ge1 : κ_σ ≤ κ_σ * (R : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left hR_ge1 hκσ_pos.le
    have hκR_ge3 : 3 * ε * (m : ℝ) ≤ κ_σ * (R : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hR_ge_div hκσ_pos.le
      rwa [mul_div_cancel₀ _ hκσ_pos.ne'] at h
    have hexp : ε * (m : ℝ) + (-κ_σ * (R : ℝ)) ≤ -κ_σ / 3 + (-ε * (m : ℝ)) := by
      by_cases hcase : ε * (m : ℝ) ≤ κ_σ / 3
      · linarith
      · linarith
    calc
      ((X_bad.filter (fun x => truncMap hR_le_m x = 0)).card : ℝ)
          ≤ q ^ (ε * (m : ℝ)) * q ^ (-κ_σ * (R : ℝ)) * (X.card : ℝ) := hcard_le.trans hXf
      _ = q ^ (ε * (m : ℝ) + (-κ_σ * (R : ℝ))) * (X.card : ℝ) := by
            rw [← Real.rpow_add hq_pos]
      _ ≤ q ^ (-κ_σ / 3 + (-ε * (m : ℝ))) * (X.card : ℝ) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp)
              (Nat.cast_nonneg _)
      _ = q ^ (-κ_σ / 3) * q ^ (-ε * (m : ℝ)) * (X.card : ℝ) := by
            rw [Real.rpow_add hq_pos]
  -- Step 2: Every shallow shell r < R has at most q^{-2 ε_baby m} |X| bad elements
  have hshell_bound : ∀ r ∈ Finset.range R,
      ((valShell X_bad r).card : ℝ) ≤ q ^ (-2 * ε_baby * (m : ℝ)) * (X.card : ℝ) := by
    intro r hrR
    have hr_lt_R : r < R := Finset.mem_range.mp hrR
    have hr_real_lt : (r : ℝ) < 3 * ε * (m : ℝ) / κ_σ := Nat.lt_ceil.mp hr_lt_R
    have hr_lt_m : r < m := lt_of_lt_of_le hr_lt_R hR_le_m
    set m' : ℕ := m - r
    have hm'_le : m' ≤ m := Nat.sub_le m r
    have hr_le_half : (r : ℝ) ≤ (η / 2) * (m : ℝ) := by
      have h1 : 3 * ε / κ_σ ≤ η / 2 := by
        rw [div_le_iff₀ hκσ_pos]
        linarith only [hε_le, hεb_eta]
      have hmul := mul_le_mul_of_nonneg_right h1 hm_pos.le
      have hrew : 3 * ε / κ_σ * (m : ℝ) = 3 * ε * (m : ℝ) / κ_σ := by ring
      linarith only [hr_real_lt, hmul, hrew]
    have hm'_ge_half : (1 / 2 : ℝ) * (m : ℝ) ≤ (m' : ℝ) := by
      have hm'_cast : (m' : ℝ) = (m : ℝ) - (r : ℝ) := Nat.cast_sub hr_lt_m.le
      rw [hm'_cast]
      nlinarith only [hr_le_half, hη_lt1, hm_pos]
    have hm'_ge_flat : m₀_flat ≤ m' := by
      have hnat : m ≤ 2 * m' := by
        have hreal : (m : ℝ) ≤ 2 * (m' : ℝ) := by linarith only [hm'_ge_half]
        exact_mod_cast hreal
      omega
    have hm'_pos : (0 : ℝ) < (m' : ℝ) := lt_of_lt_of_le (by positivity) hm'_ge_half
    by_contra hheavy_not
    push Not at hheavy_not
    -- Lift bad shell to U_bad ⊆ unitSlice X r hr_lt_m
    set U_bad : Finset (TruncPoly F m')ˣ := unitSlice X_bad r hr_lt_m
    have hUbad_card_eq : U_bad.card = (valShell X_bad r).card :=
      card_unitSlice_eq_card_valShell X_bad r hr_lt_m
    have hUbad_heavy : q ^ (-2 * ε_baby * (m : ℝ)) * (X.card : ℝ) < (U_bad.card : ℝ) := by
      rwa [hUbad_card_eq]
    have hUbad_sub : U_bad ⊆ unitSlice X r hr_lt_m := by
      intro u hu
      simp only [U_bad, unitSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact (Finset.mem_filter.mp hu).1
    have hUbad_ne : U_bad.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      rw [hemp, Finset.card_empty, Nat.cast_zero] at hUbad_heavy
      have hpos : 0 < q ^ (-2 * ε_baby * (m : ℝ)) * (X.card : ℝ) :=
        mul_pos (Real.rpow_pos_of_pos hq_pos _) (Nat.cast_pos.mpr hX_frost.1.card_pos)
      linarith only [hUbad_heavy, hpos]
    obtain ⟨u₀, hu₀⟩ := hUbad_ne
    set A' : Finset (TruncPoly F m') := A.image (truncMap hm'_le)
    have hA'_ne : A'.Nonempty := hA_frost.1.image _
    set V : Finset (TruncPoly F m')ˣ := U_bad.image (fun u => -u₀⁻¹ * u)
    have hV_ne : V.Nonempty := ⟨-u₀⁻¹ * u₀, Finset.mem_image_of_mem _ hu₀⟩
    have hV_card : V.card = U_bad.card :=
      Finset.card_image_of_injective _ (mul_right_injective (-u₀⁻¹))
    -- Condition 5: L² lower bound on uniformMeasure A'
    have h_l2 : q ^ (-(1 - η / 2) * (m' : ℝ)) ≤ l2NormSq (uniformMeasure A') := by
      rw [l2NormSq_uniformMeasure hA'_ne]
      have hA'_le_A : (A'.card : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.mpr Finset.card_image_le
      have hexp_le : (1 - η) * (m : ℝ) ≤ (1 - η / 2) * (m' : ℝ) := by
        have hm'_cast : (m' : ℝ) = (m : ℝ) - (r : ℝ) := Nat.cast_sub hr_lt_m.le
        rw [hm'_cast]
        nlinarith only [hr_le_half, hη_pos, hη_lt1, hm_pos]
      have hA'_ub : (A'.card : ℝ) ≤ q ^ ((1 - η / 2) * (m' : ℝ)) :=
        hA'_le_A.trans (hA_card.trans (Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp_le))
      have hA'_pos : (0 : ℝ) < (A'.card : ℝ) := Nat.cast_pos.mpr hA'_ne.card_pos
      rw [neg_mul, Real.rpow_neg hq_pos.le]
      exact inv_anti₀ hA'_pos hA'_ub
    -- Condition 6: All-scale Frostman bound on uniformMeasure A' via proj_all_scale_frostman
    have hν_frost :
        ∀ (k : ℕ) (hk : k ≤ m'), ((η / 2) / 8) * (m' : ℝ) ≤ (k : ℝ) →
          ∀ y : TruncPoly F k,
            pushProj hk (uniformMeasure A') y ≤ q ^ (-κ_ν * (k : ℝ) + ε₀ * (m' : ℝ)) := by
      have hproj := (proj_all_scale_frostman hr_lt_m hA_frost).2
      have hpush := (isFrostmanFinset_iff_pushProj hA'_ne).mp hproj
      intro k hk _ y
      have h1 := hpush k hk y
      have hrew : q ^ (ε * (m : ℝ)) * q ^ r * q ^ (-κ_ν * (k : ℝ)) =
          q ^ (-κ_ν * (k : ℝ) + (ε * (m : ℝ) + (r : ℝ))) := by
        rw [← Real.rpow_natCast q r, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
        congr 1; ring
      rw [hrew] at h1
      refine h1.trans (Real.rpow_le_rpow_of_exponent_le hq_gt1.le ?_)
      have hεr : ε * (m : ℝ) + (r : ℝ) ≤ ε₀ * (m' : ℝ) := by
        have hsum_le : ε * (m : ℝ) + (r : ℝ) ≤ (1 + 3 / κ_σ) * ε_baby * (m : ℝ) := by
          have h1 : ε * (m : ℝ) ≤ ε_baby * (m : ℝ) := mul_le_mul_of_nonneg_right hε_le hm_pos.le
          have h2 : (r : ℝ) ≤ (3 / κ_σ) * ε_baby * (m : ℝ) := by
            have h3 : 3 * ε * (m : ℝ) / κ_σ ≤ 3 * ε_baby * (m : ℝ) / κ_σ := by gcongr
            have hrew2 : 3 * ε_baby * (m : ℝ) / κ_σ = (3 / κ_σ) * ε_baby * (m : ℝ) := by ring
            linarith only [hr_real_lt, h3, hrew2]
          have hadd : ε_baby * (m : ℝ) + (3 / κ_σ) * ε_baby * (m : ℝ) =
              (1 + 3 / κ_σ) * ε_baby * (m : ℝ) := by ring
          linarith only [h1, h2, hadd]
        have hcoef : (1 + 3 / κ_σ) * ε_baby ≤ ε₀ / 2 := by
          have h4 : 1 + 3 / κ_σ ≤ 4 / κ_σ := by
            have h1 : (1 : ℝ) ≤ 1 / κ_σ := (one_le_div hκσ_pos).mpr hκσ_lt1.le
            have hadd : 1 / κ_σ + 3 / κ_σ = 4 / κ_σ := by ring
            linarith only [h1, hadd]
          calc
            (1 + 3 / κ_σ) * ε_baby ≤ (4 / κ_σ) * ε_baby :=
              mul_le_mul_of_nonneg_right h4 hεb_pos.le
            _ ≤ (4 / κ_σ) * (κ_σ * ε₀ / 8) :=
              mul_le_mul_of_nonneg_left hεb_e0 (by positivity)
            _ = ε₀ / 2 := by field_simp [hκσ_pos.ne']; ring
        calc
          ε * (m : ℝ) + (r : ℝ) ≤ (1 + 3 / κ_σ) * ε_baby * (m : ℝ) := hsum_le
          _ ≤ (ε₀ / 2) * (m : ℝ) := mul_le_mul_of_nonneg_right hcoef hm_pos.le
          _ = ε₀ * ((1 / 2) * (m : ℝ)) := by ring
          _ ≤ ε₀ * (m' : ℝ) := mul_le_mul_of_nonneg_left hm'_ge_half hε₀_pos.le
      linarith only [hεr]
    -- Condition 7: Unit Frostman bound on uniformMeasure V
    have hσ_frost :
        ∀ (k : ℕ) (hk : k ≤ m'), 1 ≤ k →
          ∀ y : (TruncPoly F k)ˣ,
            pushProjUnit hk (uniformMeasure V) y ≤ q ^ (-κ_σ * (k : ℝ) + ε₀ * (m' : ℝ)) := by
      intro k hk _ y
      rw [pushProjUnit_uniformMeasure]
      let y' : (TruncPoly F k)ˣ := truncUnitHom hk (-u₀) * y
      have hcard_V_filt :
          (V.filter (fun v => truncUnitHom hk v = y)).card =
            (U_bad.filter (fun u => truncUnitHom hk u = y')).card := by
        refine Finset.card_bij (fun v _ => -u₀ * v) ?_ ?_ ?_
        · intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hvV, hvy⟩
          rcases Finset.mem_image.mp hvV with ⟨u, hu, rfl⟩
          have heq : -u₀ * (-u₀⁻¹ * u) = u := by
            ext
            simp [← mul_assoc]
          rw [heq]
          refine Finset.mem_filter.mpr ⟨hu, ?_⟩
          have hmap := congrArg (fun z => truncUnitHom hk (-u₀) * z) hvy
          rw [← map_mul, heq] at hmap
          exact hmap
        · intro v₁ _ v₂ _ h
          exact mul_left_cancel h
        · intro u hu
          rcases Finset.mem_filter.mp hu with ⟨huU, huy'⟩
          refine ⟨-u₀⁻¹ * u, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ huU, ?_⟩
            rw [map_mul, huy', ← mul_assoc, ← map_mul]
            have h1 : (-u₀⁻¹ : (TruncPoly F m')ˣ) * (-u₀) = 1 := by
              ext
              simp
            rw [h1, map_one, one_mul]
          · ext
            simp [← mul_assoc]
      have hsub_slice :
          (U_bad.filter (fun u => truncUnitHom hk u = y')).card ≤
            ((unitSlice X r hr_lt_m).filter (fun u => truncUnitHom hk u = y')).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ hUbad_sub)
      have hslice_le := card_filter_unitSlice_truncUnitHom_le hr_lt_m hk X y'
      have hXf := hX_frost.2 (r + k) (by omega) (mulShift r rfl y'.val)
      have hnum_le :
          ((V.filter (fun v => truncUnitHom hk v = y)).card : ℝ) ≤
            q ^ (ε * (m : ℝ) - κ_σ * (k : ℝ)) * (X.card : ℝ) := by
        have hnat_le : (V.filter (fun v => truncUnitHom hk v = y)).card ≤
            (X.filter (fun x => truncMap (by omega : r + k ≤ m) x = mulShift r rfl y'.val)).card :=
          (hcard_V_filt.le.trans hsub_slice).trans hslice_le
        have hexp_rk : ε * (m : ℝ) + (-κ_σ * ((r + k : ℕ) : ℝ)) ≤
            ε * (m : ℝ) - κ_σ * (k : ℝ) := by
          push_cast
          have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
          nlinarith only [hκσ_pos, hr_nn]
        calc
          ((V.filter (fun v => truncUnitHom hk v = y)).card : ℝ)
              ≤ ((X.filter (fun x =>
                  truncMap (by omega : r + k ≤ m) x = mulShift r rfl y'.val)).card : ℝ) :=
                Nat.cast_le.mpr hnat_le
          _ ≤ q ^ (ε * (m : ℝ)) * q ^ (-κ_σ * ((r + k : ℕ) : ℝ)) * (X.card : ℝ) := hXf
          _ = q ^ (ε * (m : ℝ) + (-κ_σ * ((r + k : ℕ) : ℝ))) * (X.card : ℝ) := by
                rw [← Real.rpow_add hq_pos]
          _ ≤ q ^ (ε * (m : ℝ) - κ_σ * (k : ℝ)) * (X.card : ℝ) :=
                mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp_rk)
                  (Nat.cast_nonneg _)
      have hV_pos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hV_ne.card_pos
      have hden_ge : q ^ (-2 * ε_baby * (m : ℝ)) * (X.card : ℝ) ≤ (V.card : ℝ) := by
        rw [hV_card]
        exact hUbad_heavy.le
      rw [div_le_iff₀ hV_pos]
      have h6 : (ε + 2 * ε_baby) * (m : ℝ) ≤ ε₀ * (m' : ℝ) := by
        have h3 : ε + 2 * ε_baby ≤ 3 * ε_baby := by linarith only [hε_le]
        have h3b : 3 * ε_baby ≤ ε₀ / 2 := by
          have h1 : κ_σ * ε₀ / 8 ≤ ε₀ / 8 := by nlinarith only [hκσ_lt1, hε₀_pos]
          linarith only [hεb_e0, h1, hε₀_pos]
        calc
          (ε + 2 * ε_baby) * (m : ℝ) ≤ (3 * ε_baby) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right h3 hm_pos.le
          _ ≤ (ε₀ / 2) * (m : ℝ) := mul_le_mul_of_nonneg_right h3b hm_pos.le
          _ = ε₀ * ((1 / 2) * (m : ℝ)) := by ring
          _ ≤ ε₀ * (m' : ℝ) := mul_le_mul_of_nonneg_left hm'_ge_half hε₀_pos.le
      calc
        ((V.filter (fun v => truncUnitHom hk v = y)).card : ℝ)
            ≤ q ^ (ε * (m : ℝ) - κ_σ * (k : ℝ)) * (X.card : ℝ) := hnum_le
        _ = q ^ (-κ_σ * (k : ℝ) + (ε + 2 * ε_baby) * (m : ℝ)) *
              (q ^ (-2 * ε_baby * (m : ℝ)) * (X.card : ℝ)) := by
              rw [← mul_assoc, ← Real.rpow_add hq_pos]
              congr 2; ring
        _ ≤ q ^ (-κ_σ * (k : ℝ) + ε₀ * (m' : ℝ)) * (V.card : ℝ) :=
              mul_le_mul (Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by linarith only [h6]))
                hden_ge (mul_nonneg (Real.rpow_nonneg hq_pos.le _) (Nat.cast_nonneg _))
                (Real.rpow_nonneg hq_pos.le _)
    -- Invoke the L²-flattening oracle at scale m'
    have hflat_res :=
      hflat_oracle r hr_lt_m hr_lt_R U_bad u₀ hUbad_sub hu₀ hUbad_heavy hm'_ge_flat
        h_l2 hν_frost hσ_frost
    -- Rewrite ∑ b : (TruncPoly F m')ˣ, uniformMeasure V b * ... as ∑ v ∈ V, (V.card)⁻¹ * ...
    have hflat_finset :
        ∑ v ∈ V, (V.card : ℝ)⁻¹ *
            l2NormSq (addConv (uniformMeasure A') (unitMulPush v (uniformMeasure A'))) ≤
          q ^ (-ε_flat * (m' : ℝ)) * l2NormSq (uniformMeasure A') := by
      rwa [← sum_uniformMeasure_mul V
        (fun v => l2NormSq (addConv (uniformMeasure A') (unitMulPush v (uniformMeasure A'))))]
    -- Extract expanding unit v ∈ V via Cauchy–Schwarz (Section 4)
    obtain ⟨v, hvV, hv_exp⟩ :=
      l2_flattening_to_sumset_expansion hA'_ne hV_ne (Real.rpow_pos_of_pos hq_pos _) hflat_finset
    rcases Finset.mem_image.mp hvV with ⟨u, huU, rfl⟩
    -- Apply Fiber-Ruzsa non-unit reduction (Section 3)
    have hsmall : ∀ u' ∈ U_bad,
        ((A + (tMul r hr_lt_m u') • A).card : ℝ) ≤ q ^ (c_baby * (m : ℝ)) * (A.card : ℝ) := by
      intro u' hu'
      have hmem : tMul r hr_lt_m u' ∈ X_bad := (Finset.mem_filter.mp hu').2
      exact (Finset.mem_filter.mp hmem).2.le
    have hruzsa := fiber_ruzsa_nonunit_reduction hr_lt_m hA_frost.1 hu₀
      (Real.rpow_nonneg hq_pos.le _) hsmall u huU
    -- Combine lower and upper bounds on |A' + (-u₀⁻¹ * u) • A'| to obtain a contradiction
    have hA'_pos : (0 : ℝ) < (A'.card : ℝ) := Nat.cast_pos.mpr hA'_ne.card_pos
    have hpow_le : q ^ (ε_flat * (m' : ℝ)) ≤ q ^ (2 * c_baby * (m : ℝ) + 3 * (r : ℝ)) := by
      have hL : (q ^ (-ε_flat * (m' : ℝ)))⁻¹ = q ^ (ε_flat * (m' : ℝ)) := by
        rw [neg_mul, Real.rpow_neg hq_pos.le, inv_inv]
      have hR : (q ^ (c_baby * (m : ℝ))) ^ 2 * q ^ (3 * r) =
          q ^ (2 * c_baby * (m : ℝ) + 3 * (r : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq_pos.le,
          ← Real.rpow_natCast q (3 * r), ← Real.rpow_add hq_pos]
        congr 1
        push_cast
        ring
      rw [hL] at hv_exp
      rw [hR] at hruzsa
      exact le_of_mul_le_mul_right (hv_exp.trans hruzsa) hA'_pos
    have hexp_le := (Real.rpow_le_rpow_left_iff hq_gt1).mp hpow_le
    have h3r_lt : 3 * (r : ℝ) < (ε_flat / 4) * (m : ℝ) := by
      have h3r1 : 3 * (r : ℝ) < (9 * ε / κ_σ) * (m : ℝ) := by
        have h := mul_lt_mul_of_pos_left hr_real_lt (by norm_num : (0 : ℝ) < 3)
        have hrew : 3 * (3 * ε * (m : ℝ) / κ_σ) = (9 * ε / κ_σ) * (m : ℝ) := by ring
        linarith only [h, hrew]
      have h9 : 9 * ε / κ_σ ≤ ε_flat / 4 := by
        rw [div_le_iff₀ hκσ_pos]
        linarith only [hε_le, hεb_flat]
      have h3r2 : (9 * ε / κ_σ) * (m : ℝ) ≤ (ε_flat / 4) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right h9 hm_pos.le
      linarith only [h3r1, h3r2]
    have h2c : 2 * c_baby * (m : ℝ) = (ε_flat / 4) * (m : ℝ) := by
      dsimp only [c_baby]; ring
    have hlhs_ge : (ε_flat / 2) * (m : ℝ) ≤ ε_flat * (m' : ℝ) := by
      calc
        (ε_flat / 2) * (m : ℝ) = ε_flat * ((1 / 2) * (m : ℝ)) := by ring
        _ ≤ ε_flat * (m' : ℝ) := mul_le_mul_of_nonneg_left hm'_ge_half hεflat_pos.le
    linarith only [hexp_le, h3r_lt, h2c, hlhs_ge]
  -- Step 3: Combine tail and shallow shells to bound |X_bad| ≤ q^{-ε m} |X|
  have hXbad_card_le : (X_bad.card : ℝ) ≤ q ^ (-ε * (m : ℝ)) * (X.card : ℝ) := by
    have hpart := card_eq_tail_add_sum_valShell hR_le_m X_bad
    have hpart_real :
        (X_bad.card : ℝ) =
          ((X_bad.filter (fun x => truncMap hR_le_m x = 0)).card : ℝ) +
            ∑ r ∈ Finset.range R, ((valShell X_bad r).card : ℝ) := by
      exact_mod_cast hpart
    have hsum_shells :
        ∑ r ∈ Finset.range R, ((valShell X_bad r).card : ℝ) ≤
          (1 - q ^ (-κ_σ / 3)) * q ^ (-ε * (m : ℝ)) * (X.card : ℝ) := by
      have hsum1 :
          ∑ r ∈ Finset.range R, ((valShell X_bad r).card : ℝ) ≤
            (R : ℝ) * (q ^ (-2 * ε_baby * (m : ℝ)) * (X.card : ℝ)) := by
        calc
          ∑ r ∈ Finset.range R, ((valShell X_bad r).card : ℝ)
              ≤ ∑ _r ∈ Finset.range R, (q ^ (-2 * ε_baby * (m : ℝ)) * (X.card : ℝ)) :=
                Finset.sum_le_sum hshell_bound
          _ = (R : ℝ) * (q ^ (-2 * ε_baby * (m : ℝ)) * (X.card : ℝ)) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hR_le_m_real : (R : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hR_le_m
      have hm_pow : (m : ℝ) * q ^ (-2 * ε_baby * (m : ℝ)) ≤
          (1 - q ^ (-κ_σ / 3)) * q ^ (-ε_baby * (m : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_right hm_tail
          (Real.rpow_nonneg hq_pos.le (-2 * ε_baby * (m : ℝ)))
        have hR_simp :
            (1 - q ^ (-κ_σ / 3)) * q ^ (ε_baby * (m : ℝ)) * q ^ (-2 * ε_baby * (m : ℝ)) =
              (1 - q ^ (-κ_σ / 3)) * q ^ (-ε_baby * (m : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add hq_pos]
          congr 2; ring
        linarith only [hmul, hR_simp]
      have hq_exp : q ^ (-ε_baby * (m : ℝ)) ≤ q ^ (-ε * (m : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by nlinarith only [hε_le, hm_pos])
      have h1_sub_nn : 0 ≤ 1 - q ^ (-κ_σ / 3) := by
        have hlt1 : q ^ (-κ_σ / 3) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hq_gt1.le (by linarith only [hκσ_pos])
        linarith only [hlt1]
      calc
        ∑ r ∈ Finset.range R, ((valShell X_bad r).card : ℝ)
            ≤ (R : ℝ) * (q ^ (-2 * ε_baby * (m : ℝ)) * (X.card : ℝ)) := hsum1
        _ ≤ (m : ℝ) * (q ^ (-2 * ε_baby * (m : ℝ)) * (X.card : ℝ)) := by
              gcongr
        _ = ((m : ℝ) * q ^ (-2 * ε_baby * (m : ℝ))) * (X.card : ℝ) := by ring
        _ ≤ ((1 - q ^ (-κ_σ / 3)) * q ^ (-ε_baby * (m : ℝ))) * (X.card : ℝ) := by
              gcongr
        _ ≤ ((1 - q ^ (-κ_σ / 3)) * q ^ (-ε * (m : ℝ))) * (X.card : ℝ) := by
              gcongr
        _ = (1 - q ^ (-κ_σ / 3)) * q ^ (-ε * (m : ℝ)) * (X.card : ℝ) := by ring
    linarith only [hpart_real, htail_bound, hsum_shells]
  -- Step 4: Deduce |Y| = |X| - |X_bad| ≥ (1 - q^{-ε m}) |X|
  refine ⟨Y, hY_sub, ?_, hY_good⟩
  have hY_card : (Y.card : ℝ) = (X.card : ℝ) - (X_bad.card : ℝ) := by
    have hsub : X_bad ⊆ X := Finset.filter_subset _ _
    have hnat : Y.card = X.card - X_bad.card := Finset.card_sdiff_of_subset hsub
    rw [hnat, Nat.cast_sub (Finset.card_le_card hsub)]
  rw [hY_card]
  linarith only [hXbad_card_le]

/-- **Main Theorem (Lemma 4.1 — Non-Unit Sub-Half Baby Projection on `TruncPoly F m`)**:
Directly invokes `CharpSumProduct.theorem1_5_subhalf_asymmetric_l2_flattening`, recording
explicit compact-uniform positive rational formulas for `δ₀, ε_flat, ε₀, c_baby, ε_baby` in terms
of `(p, f, κ_ν, κ_σ, η, ε_T)` with universal constants `(c₁, c₂, c₃, c₀)`.

For all `m ≥ m₀`, `0 < ε ≤ ε_baby`, any `(q^{-m}, κ_ν, q^{ε m})`-Frostman set `A ⊆ TruncPoly F m`
with `|A| ≤ q^{(1 - η) m}`, and any `(q^{-m}, κ_σ, q^{ε m})`-Frostman set `X ⊆ TruncPoly F m`
whose heavy shallow valuation-shell unit slices `U_r ⊆ (TruncPoly F (m - r))ˣ`
(`r < ⌈3 ε m / κ_σ⌉`, `|U_r| ≥ q^{-2 ε_baby m} |X|`) avoid quotient twisted valuation trees at
depth `⌈δ₀ (m - r)⌉` with mass `≤ q^{-ε_T (m - r)}`, there exists `Y ⊆ X` with
`|Y| ≥ (1 - q^{-ε m}) |X|` such that `|A + x • A| ≥ q^{c_baby m} |A|` for every `x ∈ Y`. -/
theorem nonunit_baby_projection_subhalf :
    ∃ (c₁ c₂ c₃ c₀ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₀ ∧
      ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F]
        [CharP F p] [Algebra (ZMod p) F]
        (κ_ν κ_σ η ε_T : ℝ),
        0 < κ_ν → κ_ν < 1 → 0 < κ_σ → κ_σ < 1 → 0 < η → η < 1 → 0 < ε_T →
        let f : ℕ := Module.finrank (ZMod p) F
        let r₀ : ℕ := Nat.ceil (6 / κ_σ)
        let r₁ : ℕ := Nat.ceil (3 / κ_σ)
        let δ₀ : ℝ := (η / 2) / (16 * (4 * (f : ℝ) * (r₀ : ℝ) + (r₁ : ℝ) + 2 * (f : ℝ)))
        let ε_flat : ℝ :=
          min (c₁ * κ_ν * κ_σ * (η / 2) ^ 2 / ((f : ℝ) ^ 2 * (p : ℝ) ^ 3))
            (min (c₂ * κ_σ ^ 3 * (η / 2) / (f : ℝ)) (c₃ * (ε_T / 2)))
        let ε₀ : ℝ :=
          c₀ * min (κ_ν * (η / 2) / (p : ℝ) ^ 3) (min (κ_σ ^ 2 * δ₀) (ε_T / 2))
        let c_baby : ℝ := ε_flat / 8
        let ε_baby : ℝ :=
          min (κ_σ * η / 6) (min (κ_σ * ε₀ / 8) (min (ε_T / 8) (κ_σ * ε_flat / 36)))
        ∃ m₀ : ℕ, ∀ (m : ℕ), m₀ ≤ m → ∀ (ε : ℝ), 0 < ε → ε ≤ ε_baby →
          ∀ (A X : Finset (TruncPoly F m)),
            IsFrostmanFinset κ_ν ((Fintype.card F : ℝ) ^ (ε * (m : ℝ))) A →
            (A.card : ℝ) ≤ (Fintype.card F : ℝ) ^ ((1 - η) * (m : ℝ)) →
            IsFrostmanFinset κ_σ ((Fintype.card F : ℝ) ^ (ε * (m : ℝ))) X →
            (∀ (r : ℕ) (hr : r < m),
              r < Nat.ceil (3 * ε * (m : ℝ) / κ_σ) →
              (Fintype.card F : ℝ) ^ (-2 * ε_baby * (m : ℝ)) * (X.card : ℝ) ≤
                ((unitSlice X r hr).card : ℝ) →
              ∀ (d : ℕ) (E : Subfield F) (γ : Fˣ), isAdmissibleTreeParam d E →
                ∀ (B : Finset (TruncPoly F (m - r))ˣ),
                  isQuotientTwistedTree d E γ (Nat.ceil (δ₀ * ((m - r : ℕ) : ℝ))) B →
                  ∑ u ∈ B, uniformMeasure (unitSlice X r hr) u ≤
                    (Fintype.card F : ℝ) ^ (-ε_T * ((m - r : ℕ) : ℝ))) →
            ∃ Y : Finset (TruncPoly F m),
              Y ⊆ X ∧
              (1 - (Fintype.card F : ℝ) ^ (-ε * (m : ℝ))) * (X.card : ℝ) ≤ (Y.card : ℝ) ∧
              ∀ x ∈ Y,
                (Fintype.card F : ℝ) ^ (c_baby * (m : ℝ)) * (A.card : ℝ) ≤
                  ((A + x • A).card : ℝ) := by
  obtain ⟨c₁, c₂, c₃, c₀, hc₁, hc₂, hc₃, hc₀, hthm15⟩ :=
    CharpSumProduct.theorem1_5_subhalf_asymmetric_l2_flattening
  refine ⟨c₁, c₂, c₃, c₀, hc₁, hc₂, hc₃, hc₀, ?_⟩
  intro p hp F _ _ _ _ _ κ_ν κ_σ η ε_T hκν_pos hκν_lt1 hκσ_pos hκσ_lt1 hη_pos hη_lt1 hεT_pos
    f r₀ r₁ δ₀ ε_flat ε₀ c_baby ε_baby
  have hη2_pos : 0 < η / 2 := by linarith
  have hη2_lt1 : η / 2 < 1 := by linarith
  have hεT2_pos : 0 < ε_T / 2 := by linarith
  have hf_pos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  have hεflat_pos : 0 < ε_flat := by
    dsimp only [ε_flat]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hε₀_pos : 0 < ε₀ := by
    dsimp only [ε₀]
    exact mul_pos hc₀ (lt_min (by positivity) (lt_min (by positivity) hεT2_pos))
  have hεbaby_pos : 0 < ε_baby := by
    dsimp only [ε_baby]
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  obtain ⟨m₁, hm₁⟩ :=
    hthm15 p F κ_ν κ_σ (η / 2) (ε_T / 2)
      hκν_pos hκν_lt1 hκσ_pos hκσ_lt1 hη2_pos hη2_lt1 hεT2_pos
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_gt1 : (1 : ℝ) < q := by
    dsimp only [q]
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  have hq_pos : (0 : ℝ) < q := by linarith
  have hc_tail_pos : 0 < 1 - q ^ (-κ_σ / 3) := by
    have hlt : q ^ (-κ_σ / 3) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hq_gt1 (by linarith)
    linarith
  obtain ⟨m₂, hm₂⟩ := exists_m_linear_le_const_mul_rpow hq_gt1 hc_tail_pos hεbaby_pos
  let m₀ : ℕ := max (max (2 * m₁) 2) m₂
  refine ⟨m₀, fun m hm ε hε_pos hε_le A X hA_frost hA_card hX_frost htree => ?_⟩
  have hm_m1 : 2 * m₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm_2 : 2 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm_m2 : m₂ ≤ m := le_trans (le_max_right _ _) hm
  have hεb_eta : ε_baby ≤ κ_σ * η / 6 := min_le_left _ _
  have hεb_e0 : ε_baby ≤ κ_σ * ε₀ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hεb_T : ε_baby ≤ ε_T / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεb_flat : ε_baby ≤ κ_σ * ε_flat / 36 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine nonunit_baby_projection_core hκσ_pos hκσ_lt1 hη_pos hη_lt1
    hεflat_pos hε₀_pos hε_pos hε_le hεb_eta hεb_e0 hεb_flat hm_m1 hm_2 (hm₂ m hm_m2)
    hA_frost hA_card hX_frost ?_
  intro r hr_lt_m hr_lt_R m' U_bad u₀ hUbad_sub hu₀ hUbad_heavy A' V hm'_ge_m1
    h_l2 hν_frost hσ_frost
  -- Directly invoke Theorem 1.5 at scale m' with error ε₀
  refine hm₁ m' hm'_ge_m1 ε₀ hε₀_pos le_rfl (uniformMeasure A') (uniformMeasure V)
    (uniformMeasure_nonneg A') (sum_uniformMeasure_le_one A')
    (uniformMeasure_nonneg V) (sum_uniformMeasure_le_one V)
    h_l2 hν_frost hσ_frost ?_
  -- Discharge quotient twisted-tree avoidance on V via unit-shift invariance
  intro d E γ hadm B hQ
  set U_r : Finset (TruncPoly F m')ˣ := unitSlice X r hr_lt_m
  have hUr_heavy : q ^ (-2 * ε_baby * (m : ℝ)) * (X.card : ℝ) ≤ (U_r.card : ℝ) :=
    hUbad_heavy.le.trans (Nat.cast_le.mpr (Finset.card_le_card hUbad_sub))
  have hUr_le_X : (U_r.card : ℝ) ≤ (X.card : ℝ) := by
    have hcard : U_r.card = (valShell X r).card := card_unitSlice_eq_card_valShell X r hr_lt_m
    rw [hcard]
    exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
  have hV_card : V.card = U_bad.card :=
    Finset.card_image_of_injective _ (mul_right_injective (-u₀⁻¹))
  have hUbad_pos : (0 : ℝ) < (U_bad.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mp ⟨u₀, hu₀⟩ |> fun h =>
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h))
  have hUr_pos : (0 : ℝ) < (U_r.card : ℝ) :=
    lt_of_lt_of_le hUbad_pos (Nat.cast_le.mpr (Finset.card_le_card hUbad_sub))
  -- Shift B ∩ V by (-u₀) into U_bad ⊆ U_r while preserving quotient twisted-tree structure
  set B' : Finset (TruncPoly F m')ˣ := (B ∩ V).image (fun b => -u₀ * b)
  have hB'_sub_Ubad : B' ⊆ U_bad := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨b, hb, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hb).2 with ⟨u', hu', rfl⟩
    have heq : (-u₀ : (TruncPoly F m')ˣ) * (-u₀⁻¹ * u') = u' := by
      ext
      simp [← mul_assoc]
    rwa [heq]
  have hB'_sub_Ur : B' ⊆ U_r := hB'_sub_Ubad.trans hUbad_sub
  have hQ_inter : isQuotientTwistedTree d E γ (Nat.ceil (δ₀ * (m' : ℝ))) (B ∩ V) := by
    refine isTwistedValuationTree_mono ?_ hQ
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨⟨b₁, b₂⟩, h12, rfl⟩
    rcases Finset.mem_product.mp h12 with ⟨hb₁, hb₂⟩
    exact Finset.mem_image.mpr ⟨(b₁, b₂),
      Finset.mem_product.mpr ⟨(Finset.mem_inter.mp hb₁).1, (Finset.mem_inter.mp hb₂).1⟩, rfl⟩
  have hQ_B' : isQuotientTwistedTree d E γ (Nat.ceil (δ₀ * (m' : ℝ))) B' :=
    (isQuotientTwistedTree_unit_mul_iff d E γ (Nat.ceil (δ₀ * (m' : ℝ))) (-u₀) (B ∩ V)).mpr
      hQ_inter
  have htree_B' := htree r hr_lt_m hr_lt_R hUr_heavy d E γ hadm B' hQ_B'
  rw [sum_subset_uniformMeasure, Finset.inter_eq_left.mpr hB'_sub_Ur] at htree_B'
  rw [sum_subset_uniformMeasure]
  have hB'_card : B'.card = (B ∩ V).card :=
    Finset.card_image_of_injective _ (mul_right_injective (-u₀))
  have hm_le_2m' : (m : ℝ) ≤ 2 * (m' : ℝ) := by
    have hr_lt : (r : ℝ) < 3 * ε * (m : ℝ) / κ_σ := Nat.lt_ceil.mp hr_lt_R
    have h3 : 3 * ε / κ_σ ≤ 1 / 2 := by
      rw [div_le_iff₀ hκσ_pos]
      have h1 : κ_σ * η / 2 ≤ κ_σ / 2 := by nlinarith only [hκσ_pos, hη_lt1]
      linarith only [hε_le, hεb_eta, h1]
    have h3m : 3 * ε * (m : ℝ) / κ_σ ≤ (1 / 2) * (m : ℝ) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hmul := mul_le_mul_of_nonneg_right h3 hm_nn
      have hrew : 3 * ε / κ_σ * (m : ℝ) = 3 * ε * (m : ℝ) / κ_σ := by ring
      linarith only [hmul, hrew]
    have hm'_cast : (m' : ℝ) = (m : ℝ) - (r : ℝ) := Nat.cast_sub hr_lt_m.le
    linarith only [hr_lt, h3m, hm'_cast]
  have hV_pos : (0 : ℝ) < (V.card : ℝ) := by rwa [hV_card]
  have hUr_over_V : (U_r.card : ℝ) / (V.card : ℝ) ≤ q ^ (2 * ε_baby * (m : ℝ)) := by
    rw [div_le_iff₀ hV_pos, hV_card]
    have hmul := mul_le_mul_of_nonneg_left hUbad_heavy.le
      (Real.rpow_nonneg hq_pos.le (2 * ε_baby * (m : ℝ)))
    have hcancel :
        q ^ (2 * ε_baby * (m : ℝ)) * (q ^ (-2 * ε_baby * (m : ℝ)) * (X.card : ℝ)) = (X.card : ℝ) := by
      rw [← mul_assoc, ← Real.rpow_add hq_pos]
      have : 2 * ε_baby * (m : ℝ) + -2 * ε_baby * (m : ℝ) = 0 := by ring
      rw [this, Real.rpow_zero, one_mul]
    linarith only [hUr_le_X, hmul, hcancel]
  have hexp_tree : -ε_T * (m' : ℝ) + 2 * ε_baby * (m : ℝ) ≤ -(ε_T / 2) * (m' : ℝ) := by
    have h2m : 2 * ε_baby * (m : ℝ) ≤ 4 * ε_baby * (m' : ℝ) := by
      have := mul_le_mul_of_nonneg_left hm_le_2m' (by positivity : (0 : ℝ) ≤ 2 * ε_baby)
      linarith only [this]
    have h4 : 4 * ε_baby * (m' : ℝ) ≤ (ε_T / 2) * (m' : ℝ) := by
      have hm'_nn : (0 : ℝ) ≤ (m' : ℝ) := Nat.cast_nonneg m'
      nlinarith only [hεb_T, hm'_nn]
    linarith only [h2m, h4]
  calc
    ((B ∩ V).card : ℝ) / (V.card : ℝ)
        = ((B'.card : ℝ) / (U_r.card : ℝ)) * ((U_r.card : ℝ) / (V.card : ℝ)) := by
            rw [hB'_card]; field_simp [hUr_pos.ne', hV_pos.ne']
    _ ≤ q ^ (-ε_T * (m' : ℝ)) * q ^ (2 * ε_baby * (m : ℝ)) :=
          mul_le_mul htree_B' hUr_over_V (by positivity) (Real.rpow_nonneg hq_pos.le _)
    _ = q ^ (-ε_T * (m' : ℝ) + 2 * ε_baby * (m : ℝ)) := (Real.rpow_add hq_pos _ _).symm
    _ ≤ q ^ (-(ε_T / 2) * (m' : ℝ)) := Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp_tree

/-- **Unconditional Super-Half Non-Unit Baby Projection (`κ_σ > 1/2`, Zero Tree Hypothesis)**:
Direct corollary invoking `CharpSumProduct.corollary1_7a_unconditional_subhalf_flattening` at
`τ = 1/2` (automatically valid over EVERY finite field `F` since every proper subfield `E < F`
has `[E : 𝔽_p] / [F : 𝔽_p] ≤ 1/2`). Requires **ZERO** tree-avoidance assumption on `X`. -/
theorem nonunit_baby_projection_super_half :
    ∃ (c₁ c₂ c₃ c₀ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₀ ∧
      ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F]
        [CharP F p] [Algebra (ZMod p) F]
        (κ_ν κ_σ η : ℝ),
        0 < κ_ν → κ_ν < 1 → (1 / 2 : ℝ) < κ_σ → κ_σ < 1 → 0 < η → η < 1 →
        let f : ℕ := Module.finrank (ZMod p) F
        let r₀ : ℕ := Nat.ceil (6 / κ_σ)
        let r₁ : ℕ := Nat.ceil (3 / κ_σ)
        let δ₀ : ℝ := (η / 2) / (16 * (4 * (f : ℝ) * (r₀ : ℝ) + (r₁ : ℝ) + 2 * (f : ℝ)))
        let ε_T : ℝ := (1 / 2) * (κ_σ - 1 / 2) * δ₀
        let ε_flat : ℝ :=
          min (c₁ * κ_ν * κ_σ * (η / 2) ^ 2 / ((f : ℝ) ^ 2 * (p : ℝ) ^ 3))
            (min (c₂ * κ_σ ^ 3 * (η / 2) / (f : ℝ)) (c₃ * ε_T))
        let ε₀ : ℝ :=
          min (c₀ * min (κ_ν * (η / 2) / (p : ℝ) ^ 3) (min (κ_σ ^ 2 * δ₀) ε_T))
            ((1 / 4) * (κ_σ - 1 / 2) * δ₀)
        let c_baby : ℝ := ε_flat / 8
        let ε_baby : ℝ :=
          min (κ_σ * η / 6) (min (κ_σ * ε₀ / 8) (κ_σ * ε_flat / 36))
        ∃ m₀ : ℕ, ∀ (m : ℕ), m₀ ≤ m → ∀ (ε : ℝ), 0 < ε → ε ≤ ε_baby →
          ∀ (A X : Finset (TruncPoly F m)),
            IsFrostmanFinset κ_ν ((Fintype.card F : ℝ) ^ (ε * (m : ℝ))) A →
            (A.card : ℝ) ≤ (Fintype.card F : ℝ) ^ ((1 - η) * (m : ℝ)) →
            IsFrostmanFinset κ_σ ((Fintype.card F : ℝ) ^ (ε * (m : ℝ))) X →
            ∃ Y : Finset (TruncPoly F m),
              Y ⊆ X ∧
              (1 - (Fintype.card F : ℝ) ^ (-ε * (m : ℝ))) * (X.card : ℝ) ≤ (Y.card : ℝ) ∧
              ∀ x ∈ Y,
                (Fintype.card F : ℝ) ^ (c_baby * (m : ℝ)) * (A.card : ℝ) ≤
                  ((A + x • A).card : ℝ) := by
  obtain ⟨c₁, c₂, c₃, c₀, hc₁, hc₂, hc₃, hc₀, hcor17a⟩ :=
    CharpSumProduct.corollary1_7a_unconditional_subhalf_flattening
  refine ⟨c₁, c₂, c₃, c₀, hc₁, hc₂, hc₃, hc₀, ?_⟩
  intro p hp F _ _ _ _ _ κ_ν κ_σ η hκν_pos hκν_lt1 hκσ_half hκσ_lt1 hη_pos hη_lt1
    f r₀ r₁ δ₀ ε_T ε_flat ε₀ c_baby ε_baby
  have hκσ_pos : 0 < κ_σ := by linarith
  have hη2_pos : 0 < η / 2 := by linarith
  have hη2_lt1 : η / 2 < 1 := by linarith
  have hf_pos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  have hgap_pos : 0 < κ_σ - 1 / 2 := by linarith
  have hεT_pos : 0 < ε_T := by dsimp only [ε_T]; positivity
  have hεflat_pos : 0 < ε_flat := by
    dsimp only [ε_flat]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hε₀_pos : 0 < ε₀ := by
    dsimp only [ε₀]
    exact lt_min (mul_pos hc₀ (lt_min (by positivity) (lt_min (by positivity) hεT_pos)))
      (by positivity)
  have hεbaby_pos : 0 < ε_baby := by
    dsimp only [ε_baby]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  -- Every proper subfield E < F automatically satisfies [E : 𝔽_p] / [F : 𝔽_p] ≤ 1/2
  have hsubfield_half : ∀ E : Subfield F, E ≠ ⊤ →
      ((Module.finrank (ZMod p) (subfieldSubalgebra p E) : ℝ) /
        (Module.finrank (ZMod p) F : ℝ)) ≤ (1 / 2 : ℝ) := by
    intro E hE
    have h2 : 2 ≤ Module.finrank E F := (subfield_ne_top_iff_two_le_finrank E).mp hE
    have htower := finrank_subfield_mul_finrank_eq p E
    have hmul : 2 * Module.finrank (ZMod p) (subfieldSubalgebra p E) ≤
        Module.finrank (ZMod p) F := by
      rw [← htower]
      calc
        2 * Module.finrank (ZMod p) (subfieldSubalgebra p E)
            = Module.finrank (ZMod p) (subfieldSubalgebra p E) * 2 := mul_comm _ _
        _ ≤ Module.finrank (ZMod p) (subfieldSubalgebra p E) * Module.finrank E F :=
            Nat.mul_le_mul_left _ h2
    have hmul_real : 2 * (Module.finrank (ZMod p) (subfieldSubalgebra p E) : ℝ) ≤
        (Module.finrank (ZMod p) F : ℝ) := by exact_mod_cast hmul
    rw [div_le_iff₀ hf_pos]
    linarith
  obtain ⟨m₁, hm₁⟩ :=
    hcor17a p F κ_ν κ_σ (η / 2) (1 / 2)
      hκν_pos hκν_lt1 hκσ_pos hκσ_lt1 hη2_pos hη2_lt1 le_rfl hκσ_half hsubfield_half
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_gt1 : (1 : ℝ) < q := by
    dsimp only [q]
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  have hc_tail_pos : 0 < 1 - q ^ (-κ_σ / 3) := by
    have hlt : q ^ (-κ_σ / 3) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hq_gt1 (by linarith)
    linarith
  obtain ⟨m₂, hm₂⟩ := exists_m_linear_le_const_mul_rpow hq_gt1 hc_tail_pos hεbaby_pos
  let m₀ : ℕ := max (max (2 * m₁) 2) m₂
  refine ⟨m₀, fun m hm ε hε_pos hε_le A X hA_frost hA_card hX_frost => ?_⟩
  have hm_m1 : 2 * m₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm_2 : 2 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm_m2 : m₂ ≤ m := le_trans (le_max_right _ _) hm
  have hεb_eta : ε_baby ≤ κ_σ * η / 6 := min_le_left _ _
  have hεb_e0 : ε_baby ≤ κ_σ * ε₀ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hεb_flat : ε_baby ≤ κ_σ * ε_flat / 36 := (min_le_right _ _).trans (min_le_right _ _)
  refine nonunit_baby_projection_core hκσ_pos hκσ_lt1 hη_pos hη_lt1
    hεflat_pos hε₀_pos hε_pos hε_le hεb_eta hεb_e0 hεb_flat hm_m1 hm_2 (hm₂ m hm_m2)
    hA_frost hA_card hX_frost ?_
  intro r _ _ m' _ _ _ _ _ A' V hm'_ge_m1 h_l2 hν_frost hσ_frost
  exact hm₁ m' hm'_ge_m1 ε₀ hε₀_pos le_rfl (uniformMeasure A') (uniformMeasure V)
    (uniformMeasure_nonneg A') (sum_uniformMeasure_le_one A')
    (uniformMeasure_nonneg V) (sum_uniformMeasure_le_one V)
    h_l2 hν_frost hσ_frost

end NonUnitBabyProjection

end CharpProjections
