module

public import CharpProjections.ProjectionReduction
public import CharpSumProduct.SubHalfUnconditional

/-!
# Discretized Bourgain Projection Theorem over `𝔽_q[[t]] / (t^m)`

This module formalizes the sub-half discretized Bourgain projection theorem
(`discretized_bourgain_projection_subhalf`) and its compact-box uniform version
(`discretized_bourgain_projection_compact_box`) over finite-characteristic truncated
power series rings `TruncPoly F m ≅ 𝔽_q[[t]] / (t^m)`, unconditionally via
`CharpSumProduct.theorem1_5_subhalf_asymmetric_l2_flattening` and the reduction
infrastructure in `CharpProjections.ProjectionReduction`.

## Structure
1. **Helper 1 (`bourgain_shell_high_degree_extraction`)**:
   Triple-counting + fixed-shell pigeonhole + symmetry swap + high-degree filtering
   extracting `(x₁, x₂, x₃, v_a, v_b, S_sh, A_hi, A_123)`.
2. **Helper 2 (`bourgain_bsg_heavy_fiber_and_unit_expansion`)**:
   Coordinate-change map, Graph BSG, heavy-fiber pruning, Frostman inheritance from
   non-concentration, and restricted-unit sumset upper bound.
3. **Main Theorems (`discretized_bourgain_projection_subhalf`,
   `discretized_bourgain_projection_compact_box`)**:
   Full de-circularized parameter hierarchy and compact-box uniformity wrapper.
-/

@[expose] public section

open scoped BigOperators Pointwise
open Finset CharpSumProduct

namespace CharpProjections

open CharpSumProduct.FiniteRingHarmonic (addConv unitMulPush l2NormSq l2NormSq_nonneg)

/-! ## Section 1: Helper 1 — Triple Counting, Shell Pigeonhole & High-Degree Extraction -/

section ShellHighDegreeExtraction

/-- Elementary cubic moment inequality: for any nonnegative real function `f` on a finset `s`,
`(∑ x ∈ s, f x) ^ 3 ≤ (s.card : ℝ) ^ 2 * ∑ x ∈ s, (f x) ^ 3`. -/
private lemma sum_cube_ge {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x) :
    (∑ x ∈ s, f x) ^ 3 ≤ (s.card : ℝ) ^ 2 * ∑ x ∈ s, (f x) ^ 3 := by
  set S₁ : ℝ := ∑ x ∈ s, f x
  set S₂ : ℝ := ∑ x ∈ s, (f x) ^ 2
  set S₃ : ℝ := ∑ x ∈ s, (f x) ^ 3
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg hf
  by_cases hS₁_zero : S₁ = 0
  · rw [hS₁_zero]
    have hS₃_nn : 0 ≤ S₃ := Finset.sum_nonneg fun x hx => pow_nonneg (hf x hx) 3
    have hcard_nn : 0 ≤ (s.card : ℝ) ^ 2 := sq_nonneg _
    have : (0 : ℝ) ^ 3 = 0 := by norm_num
    rw [this]
    exact mul_nonneg hcard_nn hS₃_nn
  · have hS₁_pos : 0 < S₁ := lt_of_le_of_ne hS₁_nn (Ne.symm hS₁_zero)
    have hcs1 : S₁ ^ 2 ≤ (s.card : ℝ) * S₂ := by
      have hnonneg : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexpand : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
          2 * ((s.card : ℝ) * S₂ - S₁ ^ 2) := by
        have hterm : ∀ x y, (f x - f y) ^ 2 = (f x) ^ 2 - 2 * (f x * f y) + (f y) ^ 2 :=
          fun x y => by ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        dsimp only [S₁, S₂]
        ring
      linarith only [hnonneg, hexpand]
    have hcs2 : S₂ ^ 2 ≤ S₁ * S₃ := by
      have hnonneg : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, f x * f y * (f x - f y) ^ 2 := by
        refine Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun y hy => ?_
        exact mul_nonneg (mul_nonneg (hf x hx) (hf y hy)) (sq_nonneg _)
      have hexpand : ∑ x ∈ s, ∑ y ∈ s, f x * f y * (f x - f y) ^ 2 =
          2 * (S₁ * S₃ - S₂ ^ 2) := by
        have hterm : ∀ x y, f x * f y * (f x - f y) ^ 2 =
            (f x) ^ 3 * f y - 2 * ((f x) ^ 2 * (f y) ^ 2) + f x * (f y) ^ 3 := fun x y => by ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul]
        dsimp only [S₁, S₂, S₃]
        ring
      linarith only [hnonneg, hexpand]
    have hpow4 : S₁ ^ 4 ≤ (s.card : ℝ) ^ 2 * S₁ * S₃ := by
      calc
        S₁ ^ 4 = (S₁ ^ 2) ^ 2 := by ring
        _ ≤ ((s.card : ℝ) * S₂) ^ 2 := by
              exact pow_le_pow_left₀ (sq_nonneg S₁) hcs1 2
        _ = (s.card : ℝ) ^ 2 * S₂ ^ 2 := by ring
        _ ≤ (s.card : ℝ) ^ 2 * (S₁ * S₃) := by
              exact mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
        _ = (s.card : ℝ) ^ 2 * S₁ * S₃ := by ring
    have hmul : S₁ * S₁ ^ 3 ≤ S₁ * ((s.card : ℝ) ^ 2 * S₃) := by
      linarith only [hpow4, show S₁ * S₁ ^ 3 = S₁ ^ 4 by ring,
        show S₁ * ((s.card : ℝ) ^ 2 * S₃) = (s.card : ℝ) ^ 2 * S₁ * S₃ by ring]
    exact le_of_mul_le_mul_left hmul hS₁_pos

/-- **Helper 1 (`bourgain_shell_high_degree_extraction`)**:
From a dense Frostman subset `X₁ ⊆ X` and a family of dense subsets `A_of θ ⊆ A` (`|A_of θ| ≥ D_A⁻¹ |A|`),
extracts a separated pair `(x₁, x₂)` (`polyVal (x₂ - x₁) ≤ r_*`), a valuation shell `(v_a, v_b)` with
`v_b ≤ v_a ≤ r_*`, a shell subset `S_sh ⊆ X₁ ∩ sepDomain x₁ x₂ r_*`, a high-degree subset
`A_hi ⊆ A_of x₁ ∩ A_of x₂`, and a third direction `x₃ ∈ S_sh` with `A_123 ⊆ A_hi ∩ A_of x₃`
satisfying explicit polynomial density bounds. -/
theorem bourgain_shell_high_degree_extraction
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m r_star : ℕ} (hr : r_star < m)
    {A : Finset (TruncPoly F m × TruncPoly F m)} (hA : A.Nonempty)
    {X X₁ : Finset (TruncPoly F m)} {t_eff C_X M_1 D_A : ℝ}
    (hX_frost : IsFrostmanFinset t_eff C_X X)
    (hX₁_sub : X₁ ⊆ X)
    (hM₁_pos : 0 < M_1)
    (hX₁_dense : M_1⁻¹ * (X.card : ℝ) ≤ (X₁.card : ℝ))
    (hD_A_pos : 0 < D_A)
    {A_of : TruncPoly F m → Finset (TruncPoly F m × TruncPoly F m)}
    (hA_of : ∀ θ ∈ X₁, A_of θ ⊆ A ∧ D_A⁻¹ * (A.card : ℝ) ≤ ((A_of θ).card : ℝ))
    (hsep_cond : 6 * C_X * (Fintype.card F : ℝ) ^ (-t_eff * (r_star : ℝ)) * M_1 ≤ D_A⁻¹ ^ 3) :
    ∃ (x₁ x₂ x₃ : TruncPoly F m) (v_a v_b : ℕ)
      (S_sh : Finset (TruncPoly F m))
      (A_hi A_123 : Finset (TruncPoly F m × TruncPoly F m)),
      x₁ ∈ X₁ ∧ x₂ ∈ X₁ ∧ polyVal (x₂ - x₁) ≤ r_star ∧ v_b ≤ v_a ∧ v_a ≤ r_star ∧
      S_sh ⊆ X₁ ∧
      (∀ θ ∈ S_sh, θ ∈ sepDomain x₁ x₂ r_star ∧
        polyVal (θ - x₁) = v_a ∧ polyVal (x₂ - θ) = v_b) ∧
      x₃ ∈ S_sh ∧
      A_123 ⊆ A_hi ∧ A_hi ⊆ A_of x₁ ∩ A_of x₂ ∧ A_123 ⊆ A_of x₃ ∧
      (∀ z ∈ A_hi,
        (1 / (8 * ((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) ≤
          ((S_sh.filter (fun θ => z ∈ A_of θ)).card : ℝ)) ∧
      (1 / (8 * ((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (A.card : ℝ) ≤ (A_123.card : ℝ) := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hX_pos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hX_frost.1.card_pos
  have hX₁_pos : (0 : ℝ) < (X₁.card : ℝ) := by
    have : 0 < M_1⁻¹ * (X.card : ℝ) := mul_pos (inv_pos.mpr hM₁_pos) hX_pos
    linarith
  have hX₁_ne : X₁.Nonempty := Finset.card_pos.mp (by exact_mod_cast hX₁_pos)
  have hX_le_M1 : (X.card : ℝ) ≤ M_1 * (X₁.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hX₁_dense hM₁_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hM₁_pos.ne', one_mul] at hmul
  -- Step 1: Cubic moment lower bound on the incidence graph `(A, X₁)`.
  let deg : TruncPoly F m × TruncPoly F m → ℝ := fun z =>
    ((X₁.filter (fun θ => z ∈ A_of θ)).card : ℝ)
  have hsum1 : D_A⁻¹ * (X₁.card : ℝ) * (A.card : ℝ) ≤ ∑ z ∈ A, deg z := by
    have hswap : ∑ z ∈ A, deg z = ∑ θ ∈ X₁, ((A_of θ).card : ℝ) := by
      have hnat : ∑ z ∈ A, (X₁.filter (fun θ => z ∈ A_of θ)).card =
          ∑ θ ∈ X₁, (A_of θ).card := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun θ hθ => ?_
        have hEq : A.filter (fun z => z ∈ A_of θ) = A_of θ := by
          ext z
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun hz => (hA_of θ hθ).1 hz
        rw [← Finset.card_filter, hEq]
      have hreal : (∑ z ∈ A, ((X₁.filter (fun θ => z ∈ A_of θ)).card : ℝ)) =
          ∑ θ ∈ X₁, ((A_of θ).card : ℝ) := by
        exact_mod_cast hnat
      simpa [deg] using hreal
    rw [hswap]
    calc
      D_A⁻¹ * (X₁.card : ℝ) * (A.card : ℝ)
          = ∑ _θ ∈ X₁, D_A⁻¹ * (A.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ θ ∈ X₁, ((A_of θ).card : ℝ) :=
            Finset.sum_le_sum fun θ hθ => (hA_of θ hθ).2
  have hsum3_deg : D_A⁻¹ ^ 3 * (X₁.card : ℝ) ^ 3 * (A.card : ℝ) ≤ ∑ z ∈ A, (deg z) ^ 3 := by
    have hcube := sum_cube_ge A deg (fun z _ => Nat.cast_nonneg _)
    have hpow : (D_A⁻¹ * (X₁.card : ℝ) * (A.card : ℝ)) ^ 3 ≤ (∑ z ∈ A, deg z) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hsum1 3
    have hcomb : (A.card : ℝ) ^ 2 * (D_A⁻¹ ^ 3 * (X₁.card : ℝ) ^ 3 * (A.card : ℝ)) ≤
        (A.card : ℝ) ^ 2 * ∑ z ∈ A, (deg z) ^ 3 := by
      have hrew : (A.card : ℝ) ^ 2 * (D_A⁻¹ ^ 3 * (X₁.card : ℝ) ^ 3 * (A.card : ℝ)) =
          (D_A⁻¹ * (X₁.card : ℝ) * (A.card : ℝ)) ^ 3 := by ring
      linarith only [hcube, hpow, hrew]
    exact le_of_mul_le_mul_left hcomb (pow_pos hA_pos 2)
  -- Express `∑ z ∈ A, deg(z)^3` as a triple sum over `X₁ × X₁ × X₁`.
  have htriple_eq : ∑ z ∈ A, (deg z) ^ 3 =
      ∑ x₁ ∈ X₁, ∑ x₂ ∈ X₁, ∑ θ ∈ X₁, (((A_of x₁ ∩ A_of x₂) ∩ A_of θ).card : ℝ) := by
    have hnat : ∑ z ∈ A, (X₁.filter (fun θ => z ∈ A_of θ)).card ^ 3 =
        ∑ x₁ ∈ X₁, ∑ x₂ ∈ X₁, ∑ θ ∈ X₁, ((A_of x₁ ∩ A_of x₂) ∩ A_of θ).card := by
      have hlhs : ∀ z ∈ A, (X₁.filter (fun θ => z ∈ A_of θ)).card ^ 3 =
          ∑ x₁ ∈ X₁, ∑ x₂ ∈ X₁, ∑ θ ∈ X₁,
            if z ∈ A_of x₁ ∧ z ∈ A_of x₂ ∧ z ∈ A_of θ then 1 else 0 := by
        intro z _
        set c := (X₁.filter (fun θ => z ∈ A_of θ)).card
        have h1 : ∑ θ ∈ X₁, (if z ∈ A_of θ then 1 else 0) = c := by
          rw [← Finset.card_filter]
        calc
          c ^ 3 = c * (c * c) := by ring
          _ = (∑ x₁ ∈ X₁, if z ∈ A_of x₁ then 1 else 0) *
                ((∑ x₂ ∈ X₁, if z ∈ A_of x₂ then 1 else 0) *
                  (∑ θ ∈ X₁, if z ∈ A_of θ then 1 else 0)) := by rw [h1]
          _ = ∑ x₁ ∈ X₁, ∑ x₂ ∈ X₁, ∑ θ ∈ X₁,
                if z ∈ A_of x₁ ∧ z ∈ A_of x₂ ∧ z ∈ A_of θ then 1 else 0 := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x₁ _ =>
                Finset.sum_congr rfl fun x₂ _ =>
                Finset.sum_congr rfl fun θ _ => ?_
              by_cases h1' : z ∈ A_of x₁ <;> by_cases h2' : z ∈ A_of x₂ <;>
                by_cases h3' : z ∈ A_of θ <;> simp [h1', h2', h3']
      rw [Finset.sum_congr rfl hlhs]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ hx₁ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ hx₂ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun θ hθ => ?_
      have hEq : A.filter (fun z => z ∈ A_of x₁ ∧ z ∈ A_of x₂ ∧ z ∈ A_of θ) =
          (A_of x₁ ∩ A_of x₂) ∩ A_of θ := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_inter]
        exact ⟨fun h => ⟨⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩,
          fun h => ⟨(hA_of x₁ hx₁).1 h.1.1, h.1.1, h.1.2, h.2⟩⟩
      rw [← Finset.card_filter, hEq]
    have hreal : (∑ z ∈ A, ((X₁.filter (fun θ => z ∈ A_of θ)).card : ℝ) ^ 3) =
        ∑ x₁ ∈ X₁, ∑ x₂ ∈ X₁, ∑ θ ∈ X₁, (((A_of x₁ ∩ A_of x₂) ∩ A_of θ).card : ℝ) := by
      exact_mod_cast hnat
    simpa [deg] using hreal
  -- Step 2: Subtract the three close-pair bad sets using the Frostman bound on `X`.
  have hclose_card : ∀ a ∈ X₁,
      ((X₁.filter (fun b => r_star < polyVal (b - a))).card : ℝ) ≤
        C_X * q ^ (-t_eff * (r_star : ℝ)) * M_1 * (X₁.card : ℝ) := by
    intro a _
    have hsub : X₁.filter (fun b => r_star < polyVal (b - a)) ⊆
        X.filter (fun b => truncMap hr.le b = truncMap hr.le a) := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbX₁, hlt⟩
      exact Finset.mem_filter.mpr ⟨hX₁_sub hbX₁,
        (truncMap_eq_iff_le_polyVal hr.le b a).mpr (Nat.le_of_lt hlt)⟩
    have hC_nn : 0 ≤ C_X := by linarith [isFrostmanFinset_C_ge_one hX_frost]
    calc
      ((X₁.filter (fun b => r_star < polyVal (b - a))).card : ℝ)
          ≤ ((X.filter (fun b => truncMap hr.le b = truncMap hr.le a)).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ ≤ C_X * q ^ (-t_eff * (r_star : ℝ)) * (X.card : ℝ) :=
            hX_frost.2 r_star hr.le (truncMap hr.le a)
      _ ≤ C_X * q ^ (-t_eff * (r_star : ℝ)) * (M_1 * (X₁.card : ℝ)) := by
            gcongr
      _ = C_X * q ^ (-t_eff * (r_star : ℝ)) * M_1 * (X₁.card : ℝ) := by ring
  let weight : TruncPoly F m → TruncPoly F m → TruncPoly F m → ℝ := fun x₁ x₂ θ =>
    (((A_of x₁ ∩ A_of x₂) ∩ A_of θ).card : ℝ)
  have hweight_le_A : ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₁, ∀ θ ∈ X₁, weight x₁ x₂ θ ≤ (A.card : ℝ) := by
    intro x₁ hx₁ x₂ _ θ _
    have hsub : (A_of x₁ ∩ A_of x₂) ∩ A_of θ ⊆ A := fun z hz =>
      (hA_of x₁ hx₁).1 (Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1
    exact Nat.cast_le.mpr (Finset.card_le_card hsub)
  let good : TruncPoly F m → TruncPoly F m → TruncPoly F m → Prop := fun x₁ x₂ θ =>
    polyVal (x₂ - x₁) ≤ r_star ∧ θ ∈ sepDomain x₁ x₂ r_star
  have hpoint_split : ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₁, ∀ θ ∈ X₁,
      weight x₁ x₂ θ ≤
        (if good x₁ x₂ θ then weight x₁ x₂ θ else 0) +
        (if r_star < polyVal (x₂ - x₁) then (A.card : ℝ) else 0) +
        (if r_star < polyVal (θ - x₁) then (A.card : ℝ) else 0) +
        (if r_star < polyVal (θ - x₂) then (A.card : ℝ) else 0) := by
    intro x₁ hx₁ x₂ hx₂ θ hθ
    have hw_nn : 0 ≤ weight x₁ x₂ θ := Nat.cast_nonneg _
    have hA_nn : 0 ≤ (A.card : ℝ) := hA_pos.le
    have hw_le : weight x₁ x₂ θ ≤ (A.card : ℝ) := hweight_le_A x₁ hx₁ x₂ hx₂ θ hθ
    by_cases hg : good x₁ x₂ θ
    · simp only [hg, ↓reduceIte]
      have h1 : (0 : ℝ) ≤ if r_star < polyVal (x₂ - x₁) then (A.card : ℝ) else 0 := by
        split_ifs <;> linarith
      have h2 : (0 : ℝ) ≤ if r_star < polyVal (θ - x₁) then (A.card : ℝ) else 0 := by
        split_ifs <;> linarith
      have h3 : (0 : ℝ) ≤ if r_star < polyVal (θ - x₂) then (A.card : ℝ) else 0 := by
        split_ifs <;> linarith
      linarith
    · simp only [hg, ↓reduceIte, zero_add]
      have hfail : r_star < polyVal (x₂ - x₁) ∨ r_star < polyVal (θ - x₁) ∨
          r_star < polyVal (θ - x₂) := by
        by_contra hnone
        push Not at hnone
        apply hg
        refine ⟨hnone.1, hnone.2.1, ?_⟩
        rw [polyVal_sub_comm]
        exact hnone.2.2
      rcases hfail with h1 | h2 | h3
      · simp only [h1, ↓reduceIte]
        have ha : (0 : ℝ) ≤ if r_star < polyVal (θ - x₁) then (A.card : ℝ) else 0 := by
          split_ifs <;> linarith
        have hb : (0 : ℝ) ≤ if r_star < polyVal (θ - x₂) then (A.card : ℝ) else 0 := by
          split_ifs <;> linarith
        linarith
      · simp only [h2, ↓reduceIte]
        have ha : (0 : ℝ) ≤ if r_star < polyVal (x₂ - x₁) then (A.card : ℝ) else 0 := by
          split_ifs <;> linarith
        have hb : (0 : ℝ) ≤ if r_star < polyVal (θ - x₂) then (A.card : ℝ) else 0 := by
          split_ifs <;> linarith
        linarith
      · simp only [h3, ↓reduceIte]
        have ha : (0 : ℝ) ≤ if r_star < polyVal (x₂ - x₁) then (A.card : ℝ) else 0 := by
          split_ifs <;> linarith
        have hb : (0 : ℝ) ≤ if r_star < polyVal (θ - x₁) then (A.card : ℝ) else 0 := by
          split_ifs <;> linarith
        linarith
  set B_val : ℝ := C_X * q ^ (-t_eff * (r_star : ℝ)) * M_1 * (X₁.card : ℝ) ^ 3 * (A.card : ℝ)
  have hbad1 : ∑ x₁ ∈ X₁, ∑ x₂ ∈ X₁, ∑ _θ ∈ X₁,
      (if r_star < polyVal (x₂ - x₁) then (A.card : ℝ) else 0) ≤ B_val := by
    calc
      ∑ x₁ ∈ X₁, ∑ x₂ ∈ X₁, ∑ _θ ∈ X₁, (if r_star < polyVal (x₂ - x₁) then (A.card : ℝ) else 0)
          = ∑ x₁ ∈ X₁, (X₁.card : ℝ) *
              (((X₁.filter (fun x₂ => r_star < polyVal (x₂ - x₁))).card : ℝ) * (A.card : ℝ)) := by
            refine Finset.sum_congr rfl fun x₁ _ => ?_
            have h1 : ∀ x₂ ∈ X₁, ∑ _θ ∈ X₁,
                (if r_star < polyVal (x₂ - x₁) then (A.card : ℝ) else 0) =
                (X₁.card : ℝ) * (if r_star < polyVal (x₂ - x₁) then (A.card : ℝ) else 0) :=
              fun x₂ _ => by rw [Finset.sum_const, nsmul_eq_mul]
            rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_ite,
              Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
      _ ≤ ∑ _x₁ ∈ X₁, (X₁.card : ℝ) *
              ((C_X * q ^ (-t_eff * (r_star : ℝ)) * M_1 * (X₁.card : ℝ)) * (A.card : ℝ)) := by
            refine Finset.sum_le_sum fun x₁ hx₁ => ?_
            have hc := hclose_card x₁ hx₁
            gcongr
      _ = B_val := by
            rw [Finset.sum_const, nsmul_eq_mul]
            dsimp only [B_val]
            ring
  have hbad2 : ∑ x₁ ∈ X₁, ∑ _x₂ ∈ X₁, ∑ θ ∈ X₁,
      (if r_star < polyVal (θ - x₁) then (A.card : ℝ) else 0) ≤ B_val := by
    calc
      ∑ x₁ ∈ X₁, ∑ _x₂ ∈ X₁, ∑ θ ∈ X₁, (if r_star < polyVal (θ - x₁) then (A.card : ℝ) else 0)
          = ∑ x₁ ∈ X₁, (X₁.card : ℝ) *
              (((X₁.filter (fun θ => r_star < polyVal (θ - x₁))).card : ℝ) * (A.card : ℝ)) := by
            refine Finset.sum_congr rfl fun x₁ _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_ite,
              Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
      _ ≤ ∑ _x₁ ∈ X₁, (X₁.card : ℝ) *
              ((C_X * q ^ (-t_eff * (r_star : ℝ)) * M_1 * (X₁.card : ℝ)) * (A.card : ℝ)) := by
            refine Finset.sum_le_sum fun x₁ hx₁ => ?_
            have hc := hclose_card x₁ hx₁
            gcongr
      _ = B_val := by
            rw [Finset.sum_const, nsmul_eq_mul]
            dsimp only [B_val]
            ring
  have hbad3 : ∑ _x₁ ∈ X₁, ∑ x₂ ∈ X₁, ∑ θ ∈ X₁,
      (if r_star < polyVal (θ - x₂) then (A.card : ℝ) else 0) ≤ B_val := by
    calc
      ∑ _x₁ ∈ X₁, ∑ x₂ ∈ X₁, ∑ θ ∈ X₁, (if r_star < polyVal (θ - x₂) then (A.card : ℝ) else 0)
          = (X₁.card : ℝ) * ∑ x₂ ∈ X₁,
              (((X₁.filter (fun θ => r_star < polyVal (θ - x₂))).card : ℝ) * (A.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            congr 1
            refine Finset.sum_congr rfl fun x₂ _ => ?_
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
      _ ≤ (X₁.card : ℝ) * ∑ _x₂ ∈ X₁,
              ((C_X * q ^ (-t_eff * (r_star : ℝ)) * M_1 * (X₁.card : ℝ)) * (A.card : ℝ)) := by
            gcongr with x₂ hx₂
            exact hclose_card x₂ hx₂
      _ = B_val := by
            rw [Finset.sum_const, nsmul_eq_mul]
            dsimp only [B_val]
            ring
  have hgood_sum : (1 / 2) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) ^ 3 * (A.card : ℝ) ≤
      ∑ x₁ ∈ X₁, ∑ x₂ ∈ X₁, ∑ θ ∈ X₁, if good x₁ x₂ θ then weight x₁ x₂ θ else 0 := by
    have htot := Finset.sum_le_sum fun x₁ hx₁ =>
      Finset.sum_le_sum fun x₂ hx₂ =>
        Finset.sum_le_sum fun θ hθ => hpoint_split x₁ hx₁ x₂ hx₂ θ hθ
    simp_rw [Finset.sum_add_distrib] at htot
    have h3B : 3 * B_val ≤ (1 / 2) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) ^ 3 * (A.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hsep_cond
        (show 0 ≤ (1 / 2) * (X₁.card : ℝ) ^ 3 * (A.card : ℝ) by positivity)
      dsimp only [B_val, q] at *
      linarith only [hmul]
    have hsum3_triple : D_A⁻¹ ^ 3 * (X₁.card : ℝ) ^ 3 * (A.card : ℝ) ≤
        ∑ x₁ ∈ X₁, ∑ x₂ ∈ X₁, ∑ θ ∈ X₁, weight x₁ x₂ θ := by
      simpa [weight, htriple_eq] using hsum3_deg
    linarith only [hsum3_triple, htot, hbad1, hbad2, hbad3, h3B]
  -- Step 3: Average over `(x₁, x₂) ∈ X₁ × X₁` to pick a separated pair `(x₁₀, x₂₀)`.
  have hex_pair : ∃ x₁₀ ∈ X₁, ∃ x₂₀ ∈ X₁, polyVal (x₂₀ - x₁₀) ≤ r_star ∧
      (1 / 2) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) * (A.card : ℝ) ≤
        ∑ θ ∈ X₁.filter (fun θ => θ ∈ sepDomain x₁₀ x₂₀ r_star), weight x₁₀ x₂₀ θ := by
    by_contra hno
    push Not at hno
    have hlt : ∑ x₁ ∈ X₁, ∑ x₂ ∈ X₁, (∑ θ ∈ X₁, if good x₁ x₂ θ then weight x₁ x₂ θ else 0) <
        ∑ _x₁ ∈ X₁, ∑ _x₂ ∈ X₁, ((1 / 2) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) * (A.card : ℝ)) := by
      refine Finset.sum_lt_sum_of_nonempty hX₁_ne fun x₁ hx₁ => ?_
      refine Finset.sum_lt_sum_of_nonempty hX₁_ne fun x₂ hx₂ => ?_
      by_cases hsep : polyVal (x₂ - x₁) ≤ r_star
      · have hfilt : ∑ θ ∈ X₁, (if good x₁ x₂ θ then weight x₁ x₂ θ else 0) =
            ∑ θ ∈ X₁.filter (fun θ => θ ∈ sepDomain x₁ x₂ r_star), weight x₁ x₂ θ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun θ _ => ?_
          simp [good, hsep]
        rw [hfilt]
        exact hno x₁ hx₁ x₂ hx₂ hsep
      · have hzero : ∑ θ ∈ X₁, (if good x₁ x₂ θ then weight x₁ x₂ θ else 0) = 0 := by
          refine Finset.sum_eq_zero fun θ _ => ?_
          have hng : ¬ good x₁ x₂ θ := fun hg => hsep hg.1
          simp [hng]
        rw [hzero]
        positivity
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul] at hlt
    have hrhs : (X₁.card : ℝ) * ((X₁.card : ℝ) * ((1 / 2) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) * (A.card : ℝ))) =
        (1 / 2) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) ^ 3 * (A.card : ℝ) := by ring
    linarith only [hgood_sum, hlt, hrhs]
  obtain ⟨x₁₀, hx₁₀, x₂₀, hx₂₀, hsep₀, hsum_sep₀⟩ := hex_pair
  -- Step 4: Pigeonhole over valuation shells `(v_a, v_b) ∈ [0, r_*] × [0, r_*]`.
  let Rbox : Finset (ℕ × ℕ) := Finset.range (r_star + 1) ×ˢ Finset.range (r_star + 1)
  have hRbox_ne : Rbox.Nonempty := by
    refine ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩⟩
  have hRbox_card : (Rbox.card : ℝ) = ((r_star + 1 : ℕ) : ℝ) ^ 2 := by
    simp only [Rbox, Finset.card_product, Finset.card_range, Nat.cast_mul, sq]
  let shell₀ : ℕ × ℕ → Finset (TruncPoly F m) := fun p =>
    X₁.filter (fun θ => θ ∈ sepDomain x₁₀ x₂₀ r_star ∧
      polyVal (θ - x₁₀) = p.1 ∧ polyVal (x₂₀ - θ) = p.2)
  have hpart : ∑ p ∈ Rbox, ∑ θ ∈ shell₀ p, weight x₁₀ x₂₀ θ =
      ∑ θ ∈ X₁.filter (fun θ => θ ∈ sepDomain x₁₀ x₂₀ r_star), weight x₁₀ x₂₀ θ := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext θ
      simp only [Finset.mem_biUnion, Finset.mem_filter, shell₀, Rbox, Finset.mem_product,
        Finset.mem_range]
      constructor
      · rintro ⟨_, _, hθ₁, hθsep, _, _⟩
        exact ⟨hθ₁, hθsep⟩
      · rintro ⟨hθ₁, hθsep⟩
        exact ⟨(polyVal (θ - x₁₀), polyVal (x₂₀ - θ)),
          ⟨Nat.lt_succ_of_le hθsep.1, Nat.lt_succ_of_le hθsep.2⟩,
          hθ₁, hθsep, rfl, rfl⟩
    · intro p _ q' _ hpq
      change Disjoint (shell₀ p) (shell₀ q')
      rw [Finset.disjoint_left]
      intro θ hθp hθq
      rcases Finset.mem_filter.mp hθp with ⟨_, _, hpa, hpb⟩
      rcases Finset.mem_filter.mp hθq with ⟨_, _, hqa, hqb⟩
      exact hpq (Prod.ext (hpa.symm.trans hqa) (hpb.symm.trans hqb))
  have hex_shell : ∃ p ∈ Rbox,
      (1 / (2 * ((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) * (A.card : ℝ) ≤
        ∑ θ ∈ shell₀ p, weight x₁₀ x₂₀ θ := by
    by_contra hno
    push Not at hno
    have hlt := Finset.sum_lt_sum_of_nonempty hRbox_ne hno
    rw [Finset.sum_const, nsmul_eq_mul, hRbox_card] at hlt
    have hrpos : (0 : ℝ) < ((r_star + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hrhs : ((r_star + 1 : ℕ) : ℝ) ^ 2 *
        ((1 / (2 * ((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) * (A.card : ℝ)) =
        (1 / 2) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) * (A.card : ℝ) := by
      field_simp [hrpos.ne']
    linarith only [hsum_sep₀, hpart, hlt, hrhs]
  obtain ⟨⟨va₀, vb₀⟩, hp_mem, hsum_shell₀⟩ := hex_shell
  have hva₀_le : va₀ ≤ r_star :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp_mem).1)
  have hvb₀_le : vb₀ ≤ r_star :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp_mem).2)
  -- Step 5: Symmetry swap if `va₀ < vb₀` so `v_b ≤ v_a ≤ r_*`.
  have hex_ordered : ∃ (x₁ x₂ : TruncPoly F m) (v_a v_b : ℕ) (S_sh : Finset (TruncPoly F m)),
      x₁ ∈ X₁ ∧ x₂ ∈ X₁ ∧ polyVal (x₂ - x₁) ≤ r_star ∧ v_b ≤ v_a ∧ v_a ≤ r_star ∧
      S_sh ⊆ X₁ ∧
      (∀ θ ∈ S_sh, θ ∈ sepDomain x₁ x₂ r_star ∧
        polyVal (θ - x₁) = v_a ∧ polyVal (x₂ - θ) = v_b) ∧
      (1 / (2 * ((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) * (A.card : ℝ) ≤
        ∑ θ ∈ S_sh, weight x₁ x₂ θ := by
    by_cases hord : vb₀ ≤ va₀
    · refine ⟨x₁₀, x₂₀, va₀, vb₀, shell₀ (va₀, vb₀), hx₁₀, hx₂₀, hsep₀, hord, hva₀_le,
        Finset.filter_subset _ _, fun θ hθ => (Finset.mem_filter.mp hθ).2, hsum_shell₀⟩
    · have hord' : va₀ ≤ vb₀ := Nat.le_of_lt (not_le.mp hord)
      refine ⟨x₂₀, x₁₀, vb₀, va₀, shell₀ (va₀, vb₀), hx₂₀, hx₁₀, ?_, hord', hvb₀_le,
        Finset.filter_subset _ _, ?_, ?_⟩
      · rwa [polyVal_sub_comm]
      · intro θ hθ
        rcases (Finset.mem_filter.mp hθ).2 with ⟨hsep, hva, hvb⟩
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · rw [polyVal_sub_comm]; exact hsep.2
        · rw [polyVal_sub_comm]; exact hsep.1
        · rw [polyVal_sub_comm]; exact hvb
        · rw [polyVal_sub_comm]; exact hva
      · have hweq : ∀ θ, weight x₂₀ x₁₀ θ = weight x₁₀ x₂₀ θ := fun θ => by
          dsimp only [weight]
          rw [Finset.inter_comm (A_of x₂₀) (A_of x₁₀)]
        simp_rw [hweq]
        exact hsum_shell₀
  obtain ⟨x₁, x₂, v_a, v_b, S_sh, hx₁, hx₂, hsep12, hvb_le, hva_le, hS_sub, hS_prop, hsum_S⟩ :=
    hex_ordered
  -- Step 6: High-degree filtering on `A_12 := A_of x₁ ∩ A_of x₂` and picking best `x₃ ∈ S_sh`.
  set A_12 : Finset (TruncPoly F m × TruncPoly F m) := A_of x₁ ∩ A_of x₂
  set avg : ℝ := (1 / (8 * ((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (X₁.card : ℝ)
  set A_hi : Finset (TruncPoly F m × TruncPoly F m) :=
    A_12.filter (fun z => avg ≤ ((S_sh.filter (fun θ => z ∈ A_of θ)).card : ℝ))
  have hdouble_A12 : ∑ z ∈ A_12, ((S_sh.filter (fun θ => z ∈ A_of θ)).card : ℝ) =
      ∑ θ ∈ S_sh, weight x₁ x₂ θ := by
    have hnat : ∑ z ∈ A_12, (S_sh.filter (fun θ => z ∈ A_of θ)).card =
        ∑ θ ∈ S_sh, (A_12 ∩ A_of θ).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
    dsimp only [weight]
    exact_mod_cast hnat
  have hsum_Ahi : (1 / (4 * ((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) * (A.card : ℝ) ≤
      ∑ z ∈ A_hi, ((S_sh.filter (fun θ => z ∈ A_of θ)).card : ℝ) := by
    have hsplit : ∑ z ∈ A_12, ((S_sh.filter (fun θ => z ∈ A_of θ)).card : ℝ) =
        ∑ z ∈ A_hi, ((S_sh.filter (fun θ => z ∈ A_of θ)).card : ℝ) +
          ∑ z ∈ A_12 \ A_hi, ((S_sh.filter (fun θ => z ∈ A_of θ)).card : ℝ) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hlow : ∑ z ∈ A_12 \ A_hi, ((S_sh.filter (fun θ => z ∈ A_of θ)).card : ℝ) ≤
        (A.card : ℝ) * avg := by
      have hcard_le : ((A_12 \ A_hi).card : ℝ) ≤ (A.card : ℝ) := by
        have hsub : A_12 \ A_hi ⊆ A := fun z hz =>
          (hA_of x₁ hx₁).1 (Finset.mem_inter.mp (Finset.mem_sdiff.mp hz).1).1
        exact Nat.cast_le.mpr (Finset.card_le_card hsub)
      calc
        ∑ z ∈ A_12 \ A_hi, ((S_sh.filter (fun θ => z ∈ A_of θ)).card : ℝ)
            ≤ ∑ _z ∈ A_12 \ A_hi, avg := by
              refine Finset.sum_le_sum fun z hz => ?_
              have hz12 : z ∈ A_12 := (Finset.mem_sdiff.mp hz).1
              have hnhi : z ∉ A_hi := (Finset.mem_sdiff.mp hz).2
              have hnot : ¬ avg ≤ ((S_sh.filter (fun θ => z ∈ A_of θ)).card : ℝ) := fun hle =>
                hnhi (Finset.mem_filter.mpr ⟨hz12, hle⟩)
              exact (lt_of_not_ge hnot).le
        _ = ((A_12 \ A_hi).card : ℝ) * avg := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (A.card : ℝ) * avg := mul_le_mul_of_nonneg_right hcard_le (by positivity)
    have h1 : (A.card : ℝ) * avg =
        (1 / (8 * ((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) * (A.card : ℝ) := by
      dsimp only [avg]; ring
    have h2 : (1 / (4 * ((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) * (A.card : ℝ) +
        (1 / (8 * ((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) * (A.card : ℝ) ≤
        (1 / (2 * ((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) * (A.card : ℝ) := by
      have hpos : (0 : ℝ) < (1 / (((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) *
          (A.card : ℝ) := by positivity
      have hr1 : (1 / (4 * ((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) * (A.card : ℝ) =
          (1 / 4) * ((1 / (((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) * (A.card : ℝ)) := by
        ring
      have hr2 : (1 / (8 * ((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) * (A.card : ℝ) =
          (1 / 8) * ((1 / (((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) * (A.card : ℝ)) := by
        ring
      have hr3 : (1 / (2 * ((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) * (A.card : ℝ) =
          (1 / 2) * ((1 / (((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) * (A.card : ℝ)) := by
        ring
      linarith only [hpos, hr1, hr2, hr3]
    linarith only [hsum_S, hdouble_A12, hsplit, hlow, h1, h2]
  have hdouble_Ahi : ∑ z ∈ A_hi, ((S_sh.filter (fun θ => z ∈ A_of θ)).card : ℝ) =
      ∑ θ ∈ S_sh, ((A_hi ∩ A_of θ).card : ℝ) := by
    have hnat : ∑ z ∈ A_hi, (S_sh.filter (fun θ => z ∈ A_of θ)).card =
        ∑ θ ∈ S_sh, (A_hi ∩ A_of θ).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
    exact_mod_cast hnat
  have hS_ne : S_sh.Nonempty := by
    by_contra hemp
    have hE : S_sh = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    rw [hE, Finset.sum_empty] at hdouble_Ahi
    rw [hE] at hsum_Ahi
    have hpos : (0 : ℝ) < (1 / (4 * ((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) *
        (A.card : ℝ) := by positivity
    linarith only [hsum_Ahi, hdouble_Ahi, hpos]
  obtain ⟨x₃, hx₃_mem, hx₃_max⟩ := Finset.exists_max_image S_sh (fun θ => (A_hi ∩ A_of θ).card) hS_ne
  set A_123 : Finset (TruncPoly F m × TruncPoly F m) := A_hi ∩ A_of x₃
  have hA123_card : (1 / (8 * ((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (A.card : ℝ) ≤
      (A_123.card : ℝ) := by
    have hsum_le : ∑ θ ∈ S_sh, ((A_hi ∩ A_of θ).card : ℝ) ≤ (X₁.card : ℝ) * (A_123.card : ℝ) := by
      calc
        ∑ θ ∈ S_sh, ((A_hi ∩ A_of θ).card : ℝ)
            ≤ ∑ _θ ∈ S_sh, (A_123.card : ℝ) :=
              Finset.sum_le_sum fun θ hθ => Nat.cast_le.mpr (hx₃_max θ hθ)
        _ = (S_sh.card : ℝ) * (A_123.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (X₁.card : ℝ) * (A_123.card : ℝ) := by
              have hle : (S_sh.card : ℝ) ≤ (X₁.card : ℝ) :=
                Nat.cast_le.mpr (Finset.card_le_card hS_sub)
              exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
    have hmul : (X₁.card : ℝ) * ((1 / (8 * ((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (A.card : ℝ)) ≤
        (X₁.card : ℝ) * (A_123.card : ℝ) := by
      have hpos : (0 : ℝ) < (1 / (((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) *
          (A.card : ℝ) := by positivity
      have hhalf : (X₁.card : ℝ) * ((1 / (8 * ((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (A.card : ℝ)) ≤
          (1 / (4 * ((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) * (A.card : ℝ) := by
        have hl : (X₁.card : ℝ) * ((1 / (8 * ((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (A.card : ℝ)) =
            (1 / 8) * ((1 / (((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) * (A.card : ℝ)) := by
          ring
        have hr' : (1 / (4 * ((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) * (A.card : ℝ) =
            (1 / 4) * ((1 / (((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) * (A.card : ℝ)) := by
          ring
        linarith only [hpos, hl, hr']
      linarith only [hhalf, hsum_Ahi, hdouble_Ahi, hsum_le]
    exact le_of_mul_le_mul_left hmul hX₁_pos
  exact ⟨x₁, x₂, x₃, v_a, v_b, S_sh, A_hi, A_123,
    hx₁, hx₂, hsep12, hvb_le, hva_le, hS_sub, hS_prop, hx₃_mem,
    Finset.inter_subset_left, Finset.filter_subset _ _, Finset.inter_subset_right,
    fun z hz => (Finset.mem_filter.mp hz).2, hA123_card⟩

end ShellHighDegreeExtraction

/-! ## Section 2: Helper 2 — Graph BSG, Heavy-Fiber Pruning & Unit-Shifted Sumset Bound -/

section BSGHeavyFiberAndExpansion

/-- Fiber bound for multiplying by `tPow Δv * u.val` on `TruncPoly F m'`:
each fiber has size at most `|F| ^ Δv`. -/
private lemma card_tPow_unit_mul_fiber_le {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {m' Δv : ℕ} (u : (TruncPoly F m')ˣ) (c : TruncPoly F m') :
    (Finset.univ.filter (fun b : TruncPoly F m' => tPow Δv * u.val * b = c)).card ≤
      Fintype.card F ^ Δv := by
  set fib : Finset (TruncPoly F m') :=
    Finset.univ.filter (fun b => tPow Δv * u.val * b = c)
  by_cases hne : fib.Nonempty
  · obtain ⟨b₀, hb₀⟩ := hne
    have hb₀_eq : tPow Δv * u.val * b₀ = c := (Finset.mem_filter.mp hb₀).2
    have hle : fib.card ≤
        (Finset.univ.filter (fun w : TruncPoly F m' =>
          truncMap (Nat.sub_le m' Δv) w = truncMap (Nat.sub_le m' Δv) (u.val * b₀))).card := by
      refine Finset.card_le_card_of_injOn (fun b => u.val * b) ?_ ?_
      · intro b hb
        have hbeq : tPow Δv * u.val * b = c := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        have hmul : tPow Δv * (u.val * b) = tPow Δv * (u.val * b₀) := by
          rw [← mul_assoc, ← mul_assoc, hbeq, hb₀_eq]
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        ext j
        rw [truncMap_coeff, truncMap_coeff]
        have hj : Δv + j.1 < m' := by omega
        have hc := congrArg (fun p : TruncPoly F m' => p.coeff ⟨Δv + j.1, hj⟩) hmul
        rw [tPow_mul_coeff, tPow_mul_coeff] at hc
        have hle' : Δv ≤ (⟨Δv + j.1, hj⟩ : Fin m').1 := Nat.le_add_right Δv j.1
        simp only [hle', ↓reduceDIte] at hc
        have hfin : (⟨Δv + j.1 - Δv, by omega⟩ : Fin m') = ⟨j.1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hfin] at hc
        exact hc
      · intro b₁ _ b₂ _ heq
        have h1 := congrArg (fun x => u⁻¹.val * x) heq
        dsimp only at h1
        rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, one_mul] at h1
        exact h1
    rw [card_truncMap_fiber (Nat.sub_le m' Δv)] at hle
    exact hle.trans (Nat.pow_le_pow_right (Fintype.card_pos_iff.mpr ⟨0⟩) (by omega))
  · have hemp : fib = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

/-- Image cardinality bound for the shell coordinate map
`ψ z = (truncMap (projDir x₁ z), lam₃ * truncMap (projDir x₂ z))` with `lam₃ = tPow Δv * u₃.val`:
`|G| ≤ |F| ^ (4 * r_*) * |G.image ψ|`. -/
private lemma shell_coord_map_card_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m r_star Δv : ℕ} (hr : r_star < m) (hΔv : Δv ≤ r_star)
    {x₁ x₂ : TruncPoly F m} (hsep12 : polyVal (x₂ - x₁) ≤ r_star)
    (u₃ : (TruncPoly F (m - r_star))ˣ)
    (G : Finset (TruncPoly F m × TruncPoly F m)) :
    let m' : ℕ := m - r_star
    let lam₃ : TruncPoly F m' := tPow Δv * u₃.val
    let ψ : TruncPoly F m × TruncPoly F m → TruncPoly F m' × TruncPoly F m' :=
      fun z => (truncMap (Nat.sub_le m r_star) (projDir x₁ z),
        lam₃ * truncMap (Nat.sub_le m r_star) (projDir x₂ z))
    (G.card : ℝ) ≤ (Fintype.card F : ℝ) ^ (4 * r_star) * ((G.image ψ).card : ℝ) := by
  intro m' lam₃ ψ
  set W : Finset (TruncPoly F m × TruncPoly F m) := G.image (coordChange x₁ x₂)
  set W_tr : Finset (TruncPoly F m' × TruncPoly F m') :=
    W.image (truncMap2D (Nat.sub_le m r_star))
  set H : Finset (TruncPoly F m' × TruncPoly F m') := G.image ψ
  have h1 : (G.card : ℝ) ≤ (Fintype.card F : ℝ) ^ r_star * (W.card : ℝ) :=
    coordChange_card_le hr.le hsep12 G
  have h2 : (W.card : ℝ) ≤ (Fintype.card F : ℝ) ^ (2 * r_star) * (W_tr.card : ℝ) := by
    have hnat : W.card ≤ Fintype.card F ^ (2 * r_star) * W_tr.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := truncMap2D (Nat.sub_le m r_star))
        (t := W_tr) (fun w hw => Finset.mem_image_of_mem _ hw)]
      calc
        ∑ y ∈ W_tr, (W.filter (fun w => truncMap2D (Nat.sub_le m r_star) w = y)).card
            ≤ ∑ _y ∈ W_tr, Fintype.card F ^ (2 * r_star) := by
              refine Finset.sum_le_sum fun y _ => ?_
              have hsub : W.filter (fun w => truncMap2D (Nat.sub_le m r_star) w = y) ⊆
                  (Finset.univ.filter (fun a : TruncPoly F m =>
                      truncMap (Nat.sub_le m r_star) a = y.1)) ×ˢ
                    (Finset.univ.filter (fun b : TruncPoly F m =>
                      truncMap (Nat.sub_le m r_star) b = y.2)) := by
                intro w hw
                have hwy := (Finset.mem_filter.mp hw).2
                exact Finset.mem_product.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.mk.inj hwy).1⟩,
                   Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.mk.inj hwy).2⟩⟩
              calc
                (W.filter (fun w => truncMap2D (Nat.sub_le m r_star) w = y)).card
                    ≤ ((Finset.univ.filter (fun a : TruncPoly F m =>
                          truncMap (Nat.sub_le m r_star) a = y.1)) ×ˢ
                        (Finset.univ.filter (fun b : TruncPoly F m =>
                          truncMap (Nat.sub_le m r_star) b = y.2))).card :=
                      Finset.card_le_card hsub
                _ = Fintype.card F ^ (m - m') * Fintype.card F ^ (m - m') := by
                      rw [Finset.card_product, card_truncMap_fiber, card_truncMap_fiber]
                _ = Fintype.card F ^ (2 * r_star) := by
                      have hsub' : m - m' = r_star := by dsimp only [m']; omega
                      rw [hsub', ← pow_add, two_mul]
        _ = W_tr.card * Fintype.card F ^ (2 * r_star) := by rw [Finset.sum_const, smul_eq_mul]
        _ = Fintype.card F ^ (2 * r_star) * W_tr.card := mul_comm _ _
    exact_mod_cast hnat
  have hH_eq : H = W_tr.image (fun p => (p.1, lam₃ * p.2)) := by
    dsimp only [H, W_tr, W]
    rw [Finset.image_image, Finset.image_image]
    rfl
  have h3 : (W_tr.card : ℝ) ≤ (Fintype.card F : ℝ) ^ r_star * (H.card : ℝ) := by
    have hnat : W_tr.card ≤ Fintype.card F ^ r_star * H.card := by
      rw [hH_eq]
      let g : TruncPoly F m' × TruncPoly F m' → TruncPoly F m' × TruncPoly F m' :=
        fun p => (p.1, lam₃ * p.2)
      rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := W_tr.image g)
        (fun p hp => Finset.mem_image_of_mem _ hp)]
      calc
        ∑ y ∈ W_tr.image g, (W_tr.filter (fun p => g p = y)).card
            ≤ ∑ _y ∈ W_tr.image g, Fintype.card F ^ r_star := by
              refine Finset.sum_le_sum fun y _ => ?_
              have hle_fib : (W_tr.filter (fun p => g p = y)).card ≤
                  (Finset.univ.filter (fun b : TruncPoly F m' =>
                    tPow Δv * u₃.val * b = y.2)).card := by
                refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
                · intro p hp
                  have hpy : g p = y := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
                  exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, (Prod.mk.inj hpy).2⟩)
                · intro p₁ hp₁ p₂ hp₂ h2eq
                  have hp1 : g p₁ = y := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
                  have hp2 : g p₂ = y := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
                  exact Prod.ext ((Prod.mk.inj hp1).1.trans (Prod.mk.inj hp2).1.symm) h2eq
              exact hle_fib.trans ((card_tPow_unit_mul_fiber_le u₃ y.2).trans
                (Nat.pow_le_pow_right (Fintype.card_pos_iff.mpr ⟨0⟩) hΔv))
        _ = (W_tr.image g).card * Fintype.card F ^ r_star := by
              rw [Finset.sum_const, smul_eq_mul]
        _ = Fintype.card F ^ r_star * (W_tr.image g).card := mul_comm _ _
    exact_mod_cast hnat
  calc
    (G.card : ℝ)
        ≤ (Fintype.card F : ℝ) ^ r_star * (W.card : ℝ) := h1
    _ ≤ (Fintype.card F : ℝ) ^ r_star * ((Fintype.card F : ℝ) ^ (2 * r_star) * (W_tr.card : ℝ)) := by
          gcongr
    _ ≤ (Fintype.card F : ℝ) ^ r_star *
          ((Fintype.card F : ℝ) ^ (2 * r_star) * ((Fintype.card F : ℝ) ^ r_star * (H.card : ℝ))) := by
          gcongr
    _ = (Fintype.card F : ℝ) ^ (4 * r_star) * (H.card : ℝ) := by
          have hpow : (Fintype.card F : ℝ) ^ r_star * (Fintype.card F : ℝ) ^ (2 * r_star) *
              (Fintype.card F : ℝ) ^ r_star = (Fintype.card F : ℝ) ^ (4 * r_star) := by
            rw [← pow_add, ← pow_add]
            congr 1; omega
          rw [← mul_assoc, ← mul_assoc, hpow]

/-- Pure real-number assembly combining Graph BSG, Ruzsa–Petridis, and the injective
restricted-unit sumset bound into `sum_v ≤ (2^92 / (27 * α * δ_lb^40)) * a_star`. -/
private lemma bsg_ruzsa_unit_sumset_algebra
    {a₁ b₁ a' b' a_star h_θ s_sum d_aa d_ba sum_v l_proj δ δ_lb α : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha' : 0 < a') (hb' : 0 < b')
    (h_astar : 0 < a_star) (hl_proj : 0 < l_proj)
    (hδ : 0 < δ) (hδ_lb : 0 < δ_lb) (hδ_le : δ_lb ≤ δ) (hα : 0 < α)
    (h_sum_nn : 0 ≤ sum_v) (h_ssum_nn : 0 ≤ s_sum)
    (ha'_lb : (3 * δ / 16) * a₁ ≤ a')
    (hb'_lb : (δ / 4) * b₁ ≤ b')
    (h_astar_lb : (3 * δ ^ 2 / 128) * a₁ ≤ a_star)
    (h_a1b1_lb : δ_lb * l_proj ^ 2 ≤ a₁ * b₁)
    (h_hθ_lb : α * (3 * δ ^ 2 / 128) * a₁ * b₁ ≤ h_θ)
    (h_inj : sum_v * h_θ ≤ d_aa * d_ba * l_proj)
    (h_rp : d_aa * d_ba * a' * b' ^ 2 ≤ s_sum ^ 5)
    (h_bsg : (δ ^ 5 / 2 ^ 14) * a₁ * b₁ * s_sum ≤ l_proj ^ 3) :
    sum_v ≤ ((2 : ℝ) ^ 92 / (27 * α * δ_lb ^ 40)) * a_star := by
  have hBSG_5 : (a₁ * b₁) ^ 5 * s_sum ^ 5 ≤ (2 ^ 14 / δ ^ 5) ^ 5 * l_proj ^ 15 := by
    have hmul := mul_le_mul_of_nonneg_left h_bsg (show 0 ≤ (2 : ℝ) ^ 14 / δ ^ 5 by positivity)
    have hL : (2 : ℝ) ^ 14 / δ ^ 5 * ((δ ^ 5 / 2 ^ 14) * a₁ * b₁ * s_sum) = (a₁ * b₁) * s_sum := by
      have hne : δ ^ 5 ≠ 0 := (pow_pos hδ 5).ne'
      field_simp [hne]
    rw [hL] at hmul
    have hpow := pow_le_pow_left₀ (by positivity) hmul 5
    calc
      (a₁ * b₁) ^ 5 * s_sum ^ 5 = ((a₁ * b₁) * s_sum) ^ 5 := by ring
      _ ≤ ((2 : ℝ) ^ 14 / δ ^ 5 * l_proj ^ 3) ^ 5 := hpow
      _ = (2 ^ 14 / δ ^ 5) ^ 5 * l_proj ^ 15 := by ring
  have hmaster : sum_v * (α * (9 * δ ^ 5 / 2 ^ 15) * (a₁ * b₁) ^ 8) ≤
      (2 ^ 70 / δ ^ 25) * l_proj ^ 16 * a₁ := by
    have hfac_lb : α * (9 * δ ^ 5 / 2 ^ 15) * (a₁ * b₁) ^ 8 ≤
        h_θ * (a' * b' ^ 2) * (a₁ * b₁) ^ 5 * a₁ := by
      have hhθ_nn : 0 ≤ h_θ := le_trans (by positivity) h_hθ_lb
      have hB'2 : (δ / 4) ^ 2 * b₁ ^ 2 ≤ b' ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hb'_lb 2
        simpa [mul_pow] using this
      have hcomb : (α * (3 * δ ^ 2 / 128) * a₁ * b₁) *
          (((3 * δ / 16) * a₁) * ((δ / 4) ^ 2 * b₁ ^ 2)) ≤ h_θ * (a' * b' ^ 2) := by gcongr
      have hmul := mul_le_mul_of_nonneg_right hcomb
        (show 0 ≤ (a₁ * b₁) ^ 5 * a₁ by positivity)
      have hrew : (α * (3 * δ ^ 2 / 128) * a₁ * b₁) *
          (((3 * δ / 16) * a₁) * ((δ / 4) ^ 2 * b₁ ^ 2)) * ((a₁ * b₁) ^ 5 * a₁) =
          α * (9 * δ ^ 5 / 2 ^ 15) * (a₁ * b₁) ^ 8 := by ring
      linarith only [hmul, hrew]
    calc
      sum_v * (α * (9 * δ ^ 5 / 2 ^ 15) * (a₁ * b₁) ^ 8)
          ≤ sum_v * (h_θ * (a' * b' ^ 2) * (a₁ * b₁) ^ 5 * a₁) :=
            mul_le_mul_of_nonneg_left hfac_lb h_sum_nn
      _ = (sum_v * h_θ) * (a' * b' ^ 2 * (a₁ * b₁) ^ 5 * a₁) := by ring
      _ ≤ (d_aa * d_ba * l_proj) * (a' * b' ^ 2 * (a₁ * b₁) ^ 5 * a₁) := by gcongr
      _ = (d_aa * d_ba * a' * b' ^ 2) * ((a₁ * b₁) ^ 5 * l_proj * a₁) := by ring
      _ ≤ s_sum ^ 5 * ((a₁ * b₁) ^ 5 * l_proj * a₁) := by gcongr
      _ = ((a₁ * b₁) ^ 5 * s_sum ^ 5) * (l_proj * a₁) := by ring
      _ ≤ ((2 ^ 14 / δ ^ 5) ^ 5 * l_proj ^ 15) * (l_proj * a₁) := by gcongr
      _ = (2 ^ 70 / δ ^ 25) * l_proj ^ 16 * a₁ := by ring
  have hA1_le_Astar : a₁ ≤ (128 / (3 * δ ^ 2)) * a_star := by
    have hmul := mul_le_mul_of_nonneg_left h_astar_lb (show 0 ≤ 128 / (3 * δ ^ 2) by positivity)
    have hL : 128 / (3 * δ ^ 2) * ((3 * δ ^ 2 / 128) * a₁) = a₁ := by
      have hne : δ ^ 2 ≠ 0 := (pow_pos hδ 2).ne'
      field_simp [hne]
    linarith only [hmul, hL]
  have hL16 : l_proj ^ 16 ≤ δ_lb⁻¹ ^ 8 * (a₁ * b₁) ^ 8 := by
    have h1 : l_proj ^ 2 ≤ δ_lb⁻¹ * (a₁ * b₁) := by
      have hmul := mul_le_mul_of_nonneg_left h_a1b1_lb (inv_nonneg.mpr hδ_lb.le)
      rw [← mul_assoc, inv_mul_cancel₀ hδ_lb.ne', one_mul] at hmul
      exact hmul
    have hpow := pow_le_pow_left₀ (by positivity) h1 8
    calc
      l_proj ^ 16 = (l_proj ^ 2) ^ 8 := by ring
      _ ≤ (δ_lb⁻¹ * (a₁ * b₁)) ^ 8 := hpow
      _ = δ_lb⁻¹ ^ 8 * (a₁ * b₁) ^ 8 := by ring
  have hfac_pos : 0 < α * (9 * δ ^ 5 / 2 ^ 15) * (a₁ * b₁) ^ 8 := by positivity
  have hrhs_le : (2 ^ 70 / δ ^ 25) * l_proj ^ 16 * a₁ ≤
      ((2 : ℝ) ^ 92 / (27 * α * δ_lb ^ 40)) * a_star *
        (α * (9 * δ ^ 5 / 2 ^ 15) * (a₁ * b₁) ^ 8) := by
    have h1 : (2 ^ 70 / δ ^ 25) * l_proj ^ 16 * a₁ ≤
        (2 ^ 70 / δ ^ 25) * (δ_lb⁻¹ ^ 8 * (a₁ * b₁) ^ 8) *
          ((128 / (3 * δ ^ 2)) * a_star) := by gcongr
    have h2 : (2 ^ 70 / δ ^ 25) * (δ_lb⁻¹ ^ 8 * (a₁ * b₁) ^ 8) *
        ((128 / (3 * δ ^ 2)) * a_star) =
        ((2 ^ 92 / (27 * α * δ ^ 32 * δ_lb ^ 8)) * a_star) *
          (α * (9 * δ ^ 5 / 2 ^ 15) * (a₁ * b₁) ^ 8) := by
      have hne1 : δ ≠ 0 := hδ.ne'
      have hne2 : δ_lb ≠ 0 := hδ_lb.ne'
      have hne3 : α ≠ 0 := hα.ne'
      field_simp [hne1, hne2, hne3]
      ring
    have h3 : (2 : ℝ) ^ 92 / (27 * α * δ ^ 32 * δ_lb ^ 8) ≤
        (2 : ℝ) ^ 92 / (27 * α * δ_lb ^ 40) := by
      have hδ32 : δ_lb ^ 32 ≤ δ ^ 32 := pow_le_pow_left₀ hδ_lb.le hδ_le 32
      have hden : 27 * α * δ_lb ^ 40 ≤ 27 * α * δ ^ 32 * δ_lb ^ 8 := by
        have : 27 * α * δ_lb ^ 40 = 27 * α * δ_lb ^ 32 * δ_lb ^ 8 := by ring
        rw [this]
        gcongr
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    calc
      (2 ^ 70 / δ ^ 25) * l_proj ^ 16 * a₁
          ≤ (2 ^ 70 / δ ^ 25) * (δ_lb⁻¹ ^ 8 * (a₁ * b₁) ^ 8) *
              ((128 / (3 * δ ^ 2)) * a_star) := h1
      _ = ((2 ^ 92 / (27 * α * δ ^ 32 * δ_lb ^ 8)) * a_star) *
            (α * (9 * δ ^ 5 / 2 ^ 15) * (a₁ * b₁) ^ 8) := h2
      _ ≤ (((2 : ℝ) ^ 92 / (27 * α * δ_lb ^ 40)) * a_star) *
            (α * (9 * δ ^ 5 / 2 ^ 15) * (a₁ * b₁) ^ 8) := by gcongr
  exact le_of_mul_le_mul_right (hmaster.trans hrhs_le) hfac_pos

/-- **Helper 2 (`bourgain_bsg_heavy_fiber_and_unit_expansion`)**:
Given the shell-extracted tuple `(x₁, x₂, x₃, v_a, v_b, S_sh, A_hi, A_123)` with non-concentrated
base direction `x₁`, constructs a nonempty heavy-fiber subset `A_* ⊆ TruncPoly F (m - r_*)`,
a dense direction subset `X_3 ⊆ S_sh`, and a base direction `x₃' ∈ X_3` such that:
1. `|A_*| ≤ L_proj`,
2. `A_*` obeys the uniform-measure Frostman bound for all scales `k₀ ≤ k ≤ m - r_*`,
3. `avg / 2 ≤ |X_3|`,
4. For every `θ ∈ X_3`, setting `u_of θ := mobiusUnit θ * (mobiusUnit x₃')⁻¹`, the unit-scaled
   sumset satisfies `|A_* + (u_of θ) • A_*| ≤ K_exp ^ 2 * |A_*|` with explicit polynomial `K_exp`. -/
theorem bourgain_bsg_heavy_fiber_and_unit_expansion
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m r_star k₀ : ℕ} (hr : r_star < m)
    {A : Finset (TruncPoly F m × TruncPoly F m)} (hA : A.Nonempty)
    {x₁ x₂ x₃ : TruncPoly F m} {v_a v_b : ℕ}
    (hsep12 : polyVal (x₂ - x₁) ≤ r_star) (hvb_le : v_b ≤ v_a) (hva_le : v_a ≤ r_star)
    {S_sh : Finset (TruncPoly F m)}
    {A_hi A_123 : Finset (TruncPoly F m × TruncPoly F m)}
    {A_of : TruncPoly F m → Finset (TruncPoly F m × TruncPoly F m)}
    (hS_prop : ∀ θ ∈ S_sh, θ ∈ sepDomain x₁ x₂ r_star ∧
      polyVal (θ - x₁) = v_a ∧ polyVal (x₂ - θ) = v_b)
    (hx₃ : x₃ ∈ S_sh)
    (hA123_sub_hi : A_123 ⊆ A_hi)
    (hAhi_sub_12 : A_hi ⊆ A_of x₁ ∩ A_of x₂)
    (hA123_sub_3 : A_123 ⊆ A_of x₃)
    (hAof1_sub : A_of x₁ ⊆ A)
    {L_proj L_card avg κ_ν K_bad : ℝ}
    (hL_proj_pos : 0 < L_proj) (hL_card_pos : 0 < L_card) (havg_pos : 0 < avg)
    (hK_bad_pos : 0 < K_bad)
    (hdeg_hi : ∀ z ∈ A_hi, avg ≤ ((S_sh.filter (fun θ => z ∈ A_of θ)).card : ℝ))
    (hA123_ge : (A.card : ℝ) ≤ L_card * (A_123.card : ℝ))
    (hproj1 : (((A_of x₁).image (projDir x₁)).card : ℝ) ≤ L_proj)
    (hproj2 : (((A_of x₂).image (projDir x₂)).card : ℝ) ≤ L_proj)
    (hproj_sh : ∀ θ ∈ S_sh, (((A_of θ).image (projDir θ)).card : ℝ) ≤ L_proj)
    (hx₁_nonconc : ∀ (k : ℕ) (hk : k ≤ m), k₀ ≤ k → ∀ y : TruncPoly F k,
      ((A.filter (fun z => truncMap hk (projDir x₁ z) = y)).card : ℝ) <
        K_bad⁻¹ * (Fintype.card F : ℝ) ^ (-κ_ν * (k : ℝ)) * (A.card : ℝ)) :
    let m' : ℕ := m - r_star
    let q : ℝ := (Fintype.card F : ℝ)
    let δ_lb : ℝ := (A.card : ℝ) / (L_card * q ^ (4 * r_star) * L_proj ^ 2)
    ∃ (A_star : Finset (TruncPoly F m')) (X_3 : Finset (TruncPoly F m)) (x₃' : TruncPoly F m),
      A_star.Nonempty ∧
      (A_star.card : ℝ) ≤ L_proj ∧
      X_3 ⊆ S_sh ∧ x₃' ∈ X_3 ∧
      avg / 2 ≤ (X_3.card : ℝ) ∧
      (∀ (k : ℕ) (hk : k ≤ m'), k₀ ≤ k → ∀ y : TruncPoly F k,
        pushProj hk (uniformMeasure A_star) y ≤
          K_bad⁻¹ * (1024 / (3 * δ_lb ^ 2)) * L_card * q ^ (4 * r_star) * q ^ (-κ_ν * (k : ℝ))) ∧
      (∀ θ ∈ X_3,
        let u_of : TruncPoly F m → (TruncPoly F m')ˣ := fun x =>
          mobiusUnit r_star hr x₁ x₂ x * (mobiusUnit r_star hr x₁ x₂ x₃')⁻¹
        let α : ℝ := avg / (2 * (S_sh.card : ℝ))
        ((A_star + (u_of θ) • A_star).card : ℝ) ≤
          ((2 : ℝ) ^ 92 / (27 * α * δ_lb ^ 40)) ^ 2 * (A_star.card : ℝ)) := by
  classical
  intro m' q δ_lb
  have hq_pos : 0 < q := by
    dsimp only [q]
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨0⟩ : 0 < Fintype.card F)
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hA123_pos : (0 : ℝ) < (A_123.card : ℝ) := by
    by_contra hle
    have h0 : (A_123.card : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
    rw [h0, mul_zero] at hA123_ge
    linarith
  have hA123_ne : A_123.Nonempty := Finset.card_pos.mp (by exact_mod_cast hA123_pos)
  have hS_ne : S_sh.Nonempty := ⟨x₃, hx₃⟩
  have hS_pos : (0 : ℝ) < (S_sh.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hδ_lb_pos : 0 < δ_lb :=
    div_pos hA_pos (mul_pos (mul_pos hL_card_pos (pow_pos hq_pos _)) (pow_pos hL_proj_pos 2))
  -- Step 1: Coordinate map `ψ` and Graph BSG on `H := A_123.image ψ ⊆ A₁ × B₁`.
  set Δv : ℕ := v_a - v_b
  have hΔv_le : Δv ≤ r_star := by dsimp only [Δv]; omega
  set u₃ : (TruncPoly F m')ˣ := mobiusUnit r_star hr x₁ x₂ x₃
  set lam₃ : TruncPoly F m' := tPow Δv * u₃.val
  let ψ : TruncPoly F m × TruncPoly F m → TruncPoly F m' × TruncPoly F m' :=
    fun z => (truncMap (Nat.sub_le m r_star) (projDir x₁ z),
      lam₃ * truncMap (Nat.sub_le m r_star) (projDir x₂ z))
  set A₁ : Finset (TruncPoly F m') :=
    A_123.image (fun z => truncMap (Nat.sub_le m r_star) (projDir x₁ z))
  set B₁ : Finset (TruncPoly F m') :=
    A_123.image (fun z => lam₃ * truncMap (Nat.sub_le m r_star) (projDir x₂ z))
  set H : Finset (TruncPoly F m' × TruncPoly F m') := A_123.image ψ
  have hH_sub : H ⊆ A₁ ×ˢ B₁ := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨z, hz, rfl⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hz, Finset.mem_image_of_mem _ hz⟩
  have hA₁_ne : A₁.Nonempty := hA123_ne.image _
  have hB₁_ne : B₁.Nonempty := hA123_ne.image _
  have hH_ne : H.Nonempty := hA123_ne.image _
  have hA₁_pos : (0 : ℝ) < (A₁.card : ℝ) := Nat.cast_pos.mpr hA₁_ne.card_pos
  have hB₁_pos : (0 : ℝ) < (B₁.card : ℝ) := Nat.cast_pos.mpr hB₁_ne.card_pos
  have hH_pos : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr hH_ne.card_pos
  have hA123_sub_1 : A_123 ⊆ A_of x₁ := fun z hz =>
    (Finset.mem_inter.mp (hAhi_sub_12 (hA123_sub_hi hz))).1
  have hA123_sub_2 : A_123 ⊆ A_of x₂ := fun z hz =>
    (Finset.mem_inter.mp (hAhi_sub_12 (hA123_sub_hi hz))).2
  have hA123_sub_A : A_123 ⊆ A := fun z hz => hAof1_sub (hA123_sub_1 hz)
  have hA₁_le : (A₁.card : ℝ) ≤ L_proj := by
    have hcard : A₁.card ≤ ((A_of x₁).image (projDir x₁)).card := by
      have hEq : A₁ = (A_123.image (projDir x₁)).image (truncMap (Nat.sub_le m r_star)) := by
        dsimp only [A₁]; rw [Finset.image_image]; rfl
      rw [hEq]
      exact Finset.card_image_le.trans (Finset.card_le_card (Finset.image_subset_image hA123_sub_1))
    exact (Nat.cast_le.mpr hcard).trans hproj1
  have hB₁_le : (B₁.card : ℝ) ≤ L_proj := by
    have hcard : B₁.card ≤ ((A_of x₂).image (projDir x₂)).card := by
      have hEq : B₁ = (A_123.image (projDir x₂)).image
          (fun w => lam₃ * truncMap (Nat.sub_le m r_star) w) := by
        dsimp only [B₁]; rw [Finset.image_image]; rfl
      rw [hEq]
      exact Finset.card_image_le.trans (Finset.card_le_card (Finset.image_subset_image hA123_sub_2))
    exact (Nat.cast_le.mpr hcard).trans hproj2
  have hSH_le : ((H.image (fun p => p.1 + p.2)).card : ℝ) ≤ L_proj := by
    have hEq : H.image (fun p => p.1 + p.2) =
        A_123.image (fun z => truncMap (Nat.sub_le m r_star) (projDir x₁ z) +
          lam₃ * truncMap (Nat.sub_le m r_star) (projDir x₂ z)) := by
      dsimp only [H, ψ]; rw [Finset.image_image]; rfl
    have hΔ₃ : polyVal (x₃ - x₁) - polyVal (x₂ - x₃) = Δv := by
      rw [(hS_prop x₃ hx₃).2.1, (hS_prop x₃ hx₃).2.2]
    have hvb₃ : polyVal (x₂ - x₃) ≤ polyVal (x₃ - x₁) := by
      rw [(hS_prop x₃ hx₃).2.1, (hS_prop x₃ hx₃).2.2]; exact hvb_le
    have hcoord := coordChange_proj_image_card_le hr (hS_prop x₃ hx₃).1 hvb₃ A_123
    dsimp only at hcoord
    rw [hΔ₃] at hcoord
    have hcard : (H.image (fun p => p.1 + p.2)).card ≤ ((A_of x₃).image (projDir x₃)).card := by
      rw [hEq]
      exact hcoord.trans (Finset.card_le_card (Finset.image_subset_image hA123_sub_3))
    exact (Nat.cast_le.mpr hcard).trans (hproj_sh x₃ hx₃)
  have hH_card_lb : (A.card : ℝ) / (L_card * q ^ (4 * r_star)) ≤ (H.card : ℝ) := by
    have hfib := shell_coord_map_card_le hr hΔv_le hsep12 u₃ A_123
    dsimp only at hfib
    rw [div_le_iff₀ (by positivity)]
    calc
      (A.card : ℝ) ≤ L_card * (A_123.card : ℝ) := hA123_ge
      _ ≤ L_card * (q ^ (4 * r_star) * (H.card : ℝ)) := by gcongr
      _ = (H.card : ℝ) * (L_card * q ^ (4 * r_star)) := by ring
  set δ : ℝ := (H.card : ℝ) / ((A₁.card : ℝ) * (B₁.card : ℝ))
  have hδ_pos : 0 < δ := div_pos hH_pos (mul_pos hA₁_pos hB₁_pos)
  have hδ_le : δ ≤ 1 := by
    dsimp only [δ]
    rw [div_le_one (mul_pos hA₁_pos hB₁_pos)]
    have hnat : H.card ≤ A₁.card * B₁.card := by
      simpa [Finset.card_product] using Finset.card_le_card hH_sub
    exact_mod_cast hnat
  have hH_eq_δ : δ * (A₁.card : ℝ) * (B₁.card : ℝ) ≤ (H.card : ℝ) := by
    dsimp only [δ]
    have hne : (A₁.card : ℝ) * (B₁.card : ℝ) ≠ 0 := (mul_pos hA₁_pos hB₁_pos).ne'
    have : (H.card : ℝ) / ((A₁.card : ℝ) * (B₁.card : ℝ)) * (A₁.card : ℝ) * (B₁.card : ℝ) =
        (H.card : ℝ) := by field_simp [hne]
    exact this.le
  have hA1B1_ge : δ_lb * L_proj ^ 2 ≤ (A₁.card : ℝ) * (B₁.card : ℝ) := by
    have hH_le_prod : (H.card : ℝ) ≤ (A₁.card : ℝ) * (B₁.card : ℝ) := by
      have hnat : H.card ≤ A₁.card * B₁.card := by
        simpa [Finset.card_product] using Finset.card_le_card hH_sub
      exact_mod_cast hnat
    have hrew : δ_lb * L_proj ^ 2 = (A.card : ℝ) / (L_card * q ^ (4 * r_star)) := by
      dsimp only [δ_lb]; field_simp [hL_proj_pos.ne']
    linarith only [hH_card_lb, hH_le_prod, hrew]
  have hδ_lb_le_δ : δ_lb ≤ δ := by
    dsimp only [δ, δ_lb]
    calc
      (A.card : ℝ) / (L_card * q ^ (4 * r_star) * L_proj ^ 2)
          = ((A.card : ℝ) / (L_card * q ^ (4 * r_star))) / L_proj ^ 2 := by
            rw [div_div]
      _ ≤ (H.card : ℝ) / L_proj ^ 2 := by gcongr
      _ ≤ (H.card : ℝ) / ((A₁.card : ℝ) * (B₁.card : ℝ)) := by
            gcongr
            nlinarith [hA₁_le, hB₁_le, hA₁_pos, hB₁_pos]
  obtain ⟨A', B', hA'_sub, hB'_sub, hA'_ne, hB'_ne, hA'_card, hB'_card, hH1_card, hBSG⟩ :=
    graph_bsg_dense_sumset hH_sub hδ_pos hδ_le hA₁_ne hB₁_ne hH_eq_δ
  have hA'_pos : (0 : ℝ) < (A'.card : ℝ) := Nat.cast_pos.mpr hA'_ne.card_pos
  have hB'_pos : (0 : ℝ) < (B'.card : ℝ) := Nat.cast_pos.mpr hB'_ne.card_pos
  set H₁ : Finset (TruncPoly F m' × TruncPoly F m') :=
    H.filter (fun p => p.1 ∈ A' ∧ p.2 ∈ B')
  -- Step 2: Heavy-fiber pruning `A_star ⊆ A'` and `H₀ := H₁.filter (p.1 ∈ A_star)`.
  let degH1 : TruncPoly F m' → ℕ := fun a => (B'.filter (fun b => (a, b) ∈ H₁)).card
  set thresh : ℝ := (δ / 8) * (B₁.card : ℝ)
  set A_star : Finset (TruncPoly F m') := A'.filter (fun a => thresh ≤ (degH1 a : ℝ))
  set H₀ : Finset (TruncPoly F m' × TruncPoly F m') := H₁.filter (fun p => p.1 ∈ A_star)
  have hH1_sum : (H₁.card : ℝ) = ∑ a ∈ A', (degH1 a : ℝ) := by
    have hnat : H₁.card = ∑ a ∈ A', degH1 a := by
      have hEq : H₁ = (A' ×ˢ B').filter (fun p => p ∈ H₁) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_product, H₁]
        exact ⟨fun h => ⟨⟨h.2.1, h.2.2⟩, h⟩, fun h => h.2⟩
      conv_lhs => rw [hEq]
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [degH1]
      rw [Finset.card_filter]
    exact_mod_cast hnat
  have hH0_sum : (H₀.card : ℝ) = ∑ a ∈ A_star, (degH1 a : ℝ) := by
    have hnat : H₀.card = ∑ a ∈ A_star, degH1 a := by
      have hEq : H₀ = (A_star ×ˢ B').filter (fun p => p ∈ H₁) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_product, H₀]
        constructor
        · intro h
          have hp2 : p.2 ∈ B' := (Finset.mem_filter.mp h.1).2.2
          exact ⟨⟨h.2, hp2⟩, h.1⟩
        · intro h
          exact ⟨h.2, h.1.1⟩
      conv_lhs => rw [hEq]
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [degH1]
      rw [Finset.card_filter]
    exact_mod_cast hnat
  have hH0_ge : (δ / 8) * (A'.card : ℝ) * (B₁.card : ℝ) ≤ (H₀.card : ℝ) := by
    have hsplit : ∑ a ∈ A', (degH1 a : ℝ) =
        ∑ a ∈ A_star, (degH1 a : ℝ) + ∑ a ∈ A' \ A_star, (degH1 a : ℝ) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hlow : ∑ a ∈ A' \ A_star, (degH1 a : ℝ) ≤ (δ / 8) * (A'.card : ℝ) * (B₁.card : ℝ) := by
      calc
        ∑ a ∈ A' \ A_star, (degH1 a : ℝ)
            ≤ ∑ _a ∈ A' \ A_star, thresh := by
              refine Finset.sum_le_sum fun a ha => ?_
              have ha' : a ∈ A' := (Finset.mem_sdiff.mp ha).1
              have hns : a ∉ A_star := (Finset.mem_sdiff.mp ha).2
              have hnot : ¬ thresh ≤ (degH1 a : ℝ) := fun hle =>
                hns (Finset.mem_filter.mpr ⟨ha', hle⟩)
              exact (lt_of_not_ge hnot).le
        _ = ((A' \ A_star).card : ℝ) * thresh := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (A'.card : ℝ) * thresh := by
              have hle : ((A' \ A_star).card : ℝ) ≤ (A'.card : ℝ) :=
                Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
              exact mul_le_mul_of_nonneg_right hle
                (mul_nonneg (div_nonneg hδ_pos.le (by norm_num)) hB₁_pos.le)
        _ = (δ / 8) * (A'.card : ℝ) * (B₁.card : ℝ) := by dsimp only [thresh]; ring
    linarith only [hH1_card, hH1_sum, hH0_sum, hsplit, hlow]
  have hH0_le_Astar_B1 : (H₀.card : ℝ) ≤ (A_star.card : ℝ) * (B₁.card : ℝ) := by
    have hsub : H₀ ⊆ A_star ×ˢ B₁ := by
      intro p hp
      have hp1 : p.1 ∈ A_star := (Finset.mem_filter.mp hp).2
      have hp2 : p.2 ∈ B' := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
      exact Finset.mem_product.mpr ⟨hp1, hB'_sub hp2⟩
    have hnat : H₀.card ≤ A_star.card * B₁.card := by
      simpa [Finset.card_product] using Finset.card_le_card hsub
    exact_mod_cast hnat
  have hAstar_ge_A' : (δ / 8) * (A'.card : ℝ) ≤ (A_star.card : ℝ) := by
    have hmul : (δ / 8) * (A'.card : ℝ) * (B₁.card : ℝ) ≤ (A_star.card : ℝ) * (B₁.card : ℝ) :=
      hH0_ge.trans hH0_le_Astar_B1
    exact le_of_mul_le_mul_right hmul hB₁_pos
  have hAstar_ge_A1 : (3 * δ ^ 2 / 128) * (A₁.card : ℝ) ≤ (A_star.card : ℝ) := by
    calc
      (3 * δ ^ 2 / 128) * (A₁.card : ℝ)
          = (δ / 8) * ((3 * δ / 16) * (A₁.card : ℝ)) := by ring
      _ ≤ (δ / 8) * (A'.card : ℝ) := by gcongr
      _ ≤ (A_star.card : ℝ) := hAstar_ge_A'
  have hAstar_pos : (0 : ℝ) < (A_star.card : ℝ) := by
    have : 0 < (3 * δ ^ 2 / 128) * (A₁.card : ℝ) :=
      mul_pos (div_pos (mul_pos (by norm_num) (pow_pos hδ_pos 2)) (by norm_num)) hA₁_pos
    linarith
  have hAstar_ne : A_star.Nonempty := Finset.card_pos.mp (by exact_mod_cast hAstar_pos)
  have hAstar_le : (A_star.card : ℝ) ≤ L_proj := by
    have hsub : A_star ⊆ A₁ := (Finset.filter_subset _ _).trans hA'_sub
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hA₁_le
  -- Step 3: Frostman inheritance on `A_star` for all scales `k₀ ≤ k ≤ m'`.
  have hAstar_frost : ∀ (k : ℕ) (hk : k ≤ m'), k₀ ≤ k → ∀ y : TruncPoly F k,
      pushProj hk (uniformMeasure A_star) y ≤
        K_bad⁻¹ * (1024 / (3 * δ_lb ^ 2)) * L_card * q ^ (4 * r_star) * q ^ (-κ_ν * (k : ℝ)) := by
    intro k hk hk0 y
    rw [pushProj_uniformMeasure]
    set S_y : Finset (TruncPoly F m') := A_star.filter (fun a => truncMap hk a = y)
    let fibA : TruncPoly F m' → Finset (TruncPoly F m × TruncPoly F m) := fun a =>
      A.filter (fun z => truncMap (Nat.sub_le m r_star) (projDir x₁ z) = a)
    have hfib_ge : ∀ a ∈ A_star, thresh ≤ ((fibA a).card : ℝ) := by
      intro a ha
      have hdeg_ge : thresh ≤ (degH1 a : ℝ) := (Finset.mem_filter.mp ha).2
      have hdeg_le_fib : degH1 a ≤ (fibA a).card := by
        let B_a : Finset (TruncPoly F m') := B'.filter (fun b => (a, b) ∈ H₁)
        have hchoose : ∀ b ∈ B_a, ∃ z ∈ A_123, ψ z = (a, b) := fun b hb =>
          Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).2).1
        let f : TruncPoly F m' → TruncPoly F m × TruncPoly F m := fun b =>
          if hb : b ∈ B_a then (hchoose b hb).choose else (0, 0)
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro b hb
          have hb' : b ∈ B_a := Finset.mem_coe.mp hb
          have hspec := (hchoose b hb').choose_spec
          have hf_eq : f b = (hchoose b hb').choose := by simp only [f, hb', ↓reduceDIte]
          rw [hf_eq]
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨hA123_sub_A hspec.1, (Prod.mk.inj hspec.2).1⟩)
        · intro b₁ hb₁ b₂ hb₂ heq
          have hb₁' : b₁ ∈ B_a := Finset.mem_coe.mp hb₁
          have hb₂' : b₂ ∈ B_a := Finset.mem_coe.mp hb₂
          have h1 := (hchoose b₁ hb₁').choose_spec.2
          have h2 := (hchoose b₂ hb₂').choose_spec.2
          simp only [f, hb₁', hb₂', ↓reduceDIte] at heq
          rw [heq] at h1
          exact (Prod.mk.inj (h1.symm.trans h2)).2
      exact hdeg_ge.trans (Nat.cast_le.mpr hdeg_le_fib)
    have hdisj : Set.PairwiseDisjoint (S_y : Set (TruncPoly F m')) fibA := by
      intro a₁ _ a₂ _ hne
      change Disjoint (fibA a₁) (fibA a₂)
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      exact hne ((Finset.mem_filter.mp hz₁).2.symm.trans (Finset.mem_filter.mp hz₂).2)
    have hkm : k ≤ m := hk.trans (Nat.sub_le m r_star)
    have hsub_A : S_y.biUnion fibA ⊆ A.filter (fun z => truncMap hkm (projDir x₁ z) = y) := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨a, haSy, hza⟩
      have hzaA : z ∈ A := (Finset.mem_filter.mp hza).1
      have hza_eq : truncMap (Nat.sub_le m r_star) (projDir x₁ z) = a :=
        (Finset.mem_filter.mp hza).2
      have hay : truncMap hk a = y := (Finset.mem_filter.mp haSy).2
      refine Finset.mem_filter.mpr ⟨hzaA, ?_⟩
      rw [← hay, ← hza_eq]
      ext i
      rw [truncMap_coeff, truncMap_coeff, truncMap_coeff]
    have hSy_mul : (S_y.card : ℝ) * thresh ≤
        K_bad⁻¹ * q ^ (-κ_ν * (k : ℝ)) * (A.card : ℝ) := by
      have hsum_ge : (S_y.card : ℝ) * thresh ≤ ∑ a ∈ S_y, ((fibA a).card : ℝ) := by
        calc
          (S_y.card : ℝ) * thresh = ∑ _a ∈ S_y, thresh := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ a ∈ S_y, ((fibA a).card : ℝ) :=
                Finset.sum_le_sum fun a ha => hfib_ge a (Finset.mem_filter.mp ha).1
      have hsum_eq : ∑ a ∈ S_y, ((fibA a).card : ℝ) = ((S_y.biUnion fibA).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion hdisj).symm
      have hcard_le : ((S_y.biUnion fibA).card : ℝ) ≤
          ((A.filter (fun z => truncMap hkm (projDir x₁ z) = y)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub_A)
      exact (hsum_ge.trans hsum_eq.le).trans (hcard_le.trans (hx₁_nonconc k hkm hk0 y).le)
    have hdenom_ge : (3 * δ_lb ^ 2 / 1024) * ((A.card : ℝ) / (L_card * q ^ (4 * r_star))) ≤
        thresh * (A_star.card : ℝ) := by
      have hprod_ge : (3 * δ ^ 2 / 1024) * (H.card : ℝ) ≤ thresh * (A_star.card : ℝ) := by
        calc
          (3 * δ ^ 2 / 1024) * (H.card : ℝ)
              = (3 * δ ^ 2 / 1024) * (δ * (A₁.card : ℝ) * (B₁.card : ℝ)) := by
                have hH_eq' : (H.card : ℝ) = δ * (A₁.card : ℝ) * (B₁.card : ℝ) := by
                  dsimp only [δ]
                  have hne : (A₁.card : ℝ) * (B₁.card : ℝ) ≠ 0 := (mul_pos hA₁_pos hB₁_pos).ne'
                  field_simp [hne]
                rw [hH_eq']
          _ = (δ / 8) * (B₁.card : ℝ) * ((3 * δ ^ 2 / 128) * (A₁.card : ℝ)) := by ring
          _ ≤ thresh * (A_star.card : ℝ) :=
                mul_le_mul_of_nonneg_left hAstar_ge_A1
                  (mul_nonneg (div_nonneg hδ_pos.le (by norm_num)) hB₁_pos.le)
      calc
        (3 * δ_lb ^ 2 / 1024) * ((A.card : ℝ) / (L_card * q ^ (4 * r_star)))
            ≤ (3 * δ ^ 2 / 1024) * (H.card : ℝ) :=
              mul_le_mul
                (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ_lb_pos.le hδ_lb_le_δ 2) (by norm_num))
                  (by norm_num))
                hH_card_lb
                (div_nonneg hA_pos.le (mul_nonneg hL_card_pos.le (pow_nonneg hq_pos.le _)))
                (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg δ)) (by norm_num))
        _ ≤ thresh * (A_star.card : ℝ) := hprod_ge
    have hthresh_pos : 0 < thresh := mul_pos (div_pos hδ_pos (by norm_num)) hB₁_pos
    rw [div_le_iff₀ hAstar_pos]
    have h1 : (S_y.card : ℝ) * thresh ≤
        K_bad⁻¹ * (1024 / (3 * δ_lb ^ 2)) * L_card * q ^ (4 * r_star) * q ^ (-κ_ν * (k : ℝ)) *
          (A_star.card : ℝ) * thresh := by
      have hrew : (1024 / (3 * δ_lb ^ 2)) * L_card * q ^ (4 * r_star) *
          ((3 * δ_lb ^ 2 / 1024) * ((A.card : ℝ) / (L_card * q ^ (4 * r_star)))) =
          (A.card : ℝ) := by
        have hne1 : δ_lb ≠ 0 := hδ_lb_pos.ne'
        have hne2 : L_card ≠ 0 := hL_card_pos.ne'
        have hne3 : q ^ (4 * r_star) ≠ 0 := (pow_pos hq_pos _).ne'
        field_simp [hne1, hne2, hne3]
      have hcoeff_nn : 0 ≤ K_bad⁻¹ * (1024 / (3 * δ_lb ^ 2)) * L_card * q ^ (4 * r_star) *
          q ^ (-κ_ν * (k : ℝ)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hK_bad_pos.le)
          (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg δ_lb))))
          hL_card_pos.le) (pow_nonneg hq_pos.le _)) (Real.rpow_nonneg hq_pos.le _)
      have hmul := mul_le_mul_of_nonneg_left hdenom_ge hcoeff_nn
      have hL : K_bad⁻¹ * (1024 / (3 * δ_lb ^ 2)) * L_card * q ^ (4 * r_star) *
          q ^ (-κ_ν * (k : ℝ)) *
          ((3 * δ_lb ^ 2 / 1024) * ((A.card : ℝ) / (L_card * q ^ (4 * r_star)))) =
          K_bad⁻¹ * q ^ (-κ_ν * (k : ℝ)) * (A.card : ℝ) := by
        calc
          K_bad⁻¹ * (1024 / (3 * δ_lb ^ 2)) * L_card * q ^ (4 * r_star) *
              q ^ (-κ_ν * (k : ℝ)) *
              ((3 * δ_lb ^ 2 / 1024) * ((A.card : ℝ) / (L_card * q ^ (4 * r_star))))
              = K_bad⁻¹ * q ^ (-κ_ν * (k : ℝ)) *
                  ((1024 / (3 * δ_lb ^ 2)) * L_card * q ^ (4 * r_star) *
                    ((3 * δ_lb ^ 2 / 1024) * ((A.card : ℝ) / (L_card * q ^ (4 * r_star))))) := by
                ring
          _ = K_bad⁻¹ * q ^ (-κ_ν * (k : ℝ)) * (A.card : ℝ) := by rw [hrew]
      have hR : K_bad⁻¹ * (1024 / (3 * δ_lb ^ 2)) * L_card * q ^ (4 * r_star) *
          q ^ (-κ_ν * (k : ℝ)) * (thresh * (A_star.card : ℝ)) =
          K_bad⁻¹ * (1024 / (3 * δ_lb ^ 2)) * L_card * q ^ (4 * r_star) *
            q ^ (-κ_ν * (k : ℝ)) * (A_star.card : ℝ) * thresh := by ring
      linarith only [hSy_mul, hmul, hL, hR]
    exact le_of_mul_le_mul_right h1 hthresh_pos
  -- Step 4: Section `A_sub ⊆ A_123` bijecting onto `H₀` and Markov extraction of `X_3 ⊆ S_sh`.
  have hH0_mem_im : ∀ p ∈ H₀, ∃ z ∈ A_123, ψ z = p := fun p hp =>
    Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  let sec : TruncPoly F m' × TruncPoly F m' → TruncPoly F m × TruncPoly F m := fun p =>
    if hp : p ∈ H₀ then (hH0_mem_im p hp).choose else (0, 0)
  set A_sub : Finset (TruncPoly F m × TruncPoly F m) := H₀.image sec
  have hAsub_sub_123 : A_sub ⊆ A_123 := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    have hsec : sec p = (hH0_mem_im p hp).choose := by simp only [sec, hp, ↓reduceDIte]
    rw [hsec]
    exact (hH0_mem_im p hp).choose_spec.1
  have hψ_sec : ∀ p ∈ H₀, ψ (sec p) = p := fun p hp => by
    have hsec : sec p = (hH0_mem_im p hp).choose := by simp only [sec, hp, ↓reduceDIte]
    rw [hsec]
    exact (hH0_mem_im p hp).choose_spec.2
  have hψ_inj_Asub : Set.InjOn ψ (A_sub : Set (TruncPoly F m × TruncPoly F m)) := by
    intro z₁ hz₁ z₂ hz₂ heq
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hz₁) with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hz₂) with ⟨p₂, hp₂, rfl⟩
    have hp : p₁ = p₂ := by rw [← hψ_sec p₁ hp₁, ← hψ_sec p₂ hp₂, heq]
    rw [hp]
  have hAsub_card : A_sub.card = H₀.card := by
    refine Finset.card_image_of_injOn ?_
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := hψ_sec p₁ (Finset.mem_coe.mp hp₁)
    have h2 := hψ_sec p₂ (Finset.mem_coe.mp hp₂)
    rw [← h1, ← h2, heq]
  have hH0_pos : (0 : ℝ) < (H₀.card : ℝ) := by
    have : 0 < (δ / 8) * (A'.card : ℝ) * (B₁.card : ℝ) :=
      mul_pos (mul_pos (div_pos hδ_pos (by norm_num)) hA'_pos) hB₁_pos
    linarith
  have hAsub_pos : (0 : ℝ) < (A_sub.card : ℝ) := by rw [hAsub_card]; exact hH0_pos
  set α : ℝ := avg / (2 * (S_sh.card : ℝ))
  have hα_pos : 0 < α := div_pos havg_pos (mul_pos (by norm_num) hS_pos)
  set X_3 : Finset (TruncPoly F m) :=
    S_sh.filter (fun θ => α * (A_sub.card : ℝ) ≤ ((A_sub ∩ A_of θ).card : ℝ))
  have hX3_ge : avg / 2 ≤ (X_3.card : ℝ) := by
    have hdouble : ∑ θ ∈ S_sh, ((A_sub ∩ A_of θ).card : ℝ) =
        ∑ z ∈ A_sub, ((S_sh.filter (fun θ => z ∈ A_of θ)).card : ℝ) := by
      have hnat : ∑ θ ∈ S_sh, (A_sub ∩ A_of θ).card =
          ∑ z ∈ A_sub, (S_sh.filter (fun θ => z ∈ A_of θ)).card := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun θ _ => ?_
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
      exact_mod_cast hnat
    have hsum_ge : (A_sub.card : ℝ) * avg ≤ ∑ θ ∈ S_sh, ((A_sub ∩ A_of θ).card : ℝ) := by
      rw [hdouble]
      calc
        (A_sub.card : ℝ) * avg = ∑ _z ∈ A_sub, avg := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ A_sub, ((S_sh.filter (fun θ => z ∈ A_of θ)).card : ℝ) :=
              Finset.sum_le_sum fun z hz => hdeg_hi z (hA123_sub_hi (hAsub_sub_123 hz))
    have hsplit : ∑ θ ∈ S_sh, ((A_sub ∩ A_of θ).card : ℝ) =
        ∑ θ ∈ X_3, ((A_sub ∩ A_of θ).card : ℝ) +
          ∑ θ ∈ S_sh \ X_3, ((A_sub ∩ A_of θ).card : ℝ) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hlow : ∑ θ ∈ S_sh \ X_3, ((A_sub ∩ A_of θ).card : ℝ) ≤
        (avg / 2) * (A_sub.card : ℝ) := by
      calc
        ∑ θ ∈ S_sh \ X_3, ((A_sub ∩ A_of θ).card : ℝ)
            ≤ ∑ _θ ∈ S_sh \ X_3, α * (A_sub.card : ℝ) := by
              refine Finset.sum_le_sum fun θ hθ => ?_
              have hθS : θ ∈ S_sh := (Finset.mem_sdiff.mp hθ).1
              have hnx : θ ∉ X_3 := (Finset.mem_sdiff.mp hθ).2
              have hnot : ¬ α * (A_sub.card : ℝ) ≤ ((A_sub ∩ A_of θ).card : ℝ) := fun hle =>
                hnx (Finset.mem_filter.mpr ⟨hθS, hle⟩)
              exact (lt_of_not_ge hnot).le
        _ = ((S_sh \ X_3).card : ℝ) * (α * (A_sub.card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (S_sh.card : ℝ) * (α * (A_sub.card : ℝ)) := by
              have hle : ((S_sh \ X_3).card : ℝ) ≤ (S_sh.card : ℝ) :=
                Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
              exact mul_le_mul_of_nonneg_right hle (mul_nonneg hα_pos.le hAsub_pos.le)
        _ = (avg / 2) * (A_sub.card : ℝ) := by
              have hmul : (S_sh.card : ℝ) * α = avg / 2 := by
                dsimp only [α]
                rw [div_eq_mul_inv, mul_inv, mul_comm (2 : ℝ)⁻¹, ← mul_assoc, ← mul_assoc,
                  mul_comm (S_sh.card : ℝ) avg, mul_assoc avg, mul_inv_cancel₀ hS_pos.ne',
                  mul_one, ← div_eq_mul_inv]
              rw [← mul_assoc, hmul]
    have hhigh : ∑ θ ∈ X_3, ((A_sub ∩ A_of θ).card : ℝ) ≤ (X_3.card : ℝ) * (A_sub.card : ℝ) := by
      calc
        ∑ θ ∈ X_3, ((A_sub ∩ A_of θ).card : ℝ)
            ≤ ∑ _θ ∈ X_3, (A_sub.card : ℝ) :=
              Finset.sum_le_sum fun θ _ =>
                Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
        _ = (X_3.card : ℝ) * (A_sub.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hmul : (avg / 2) * (A_sub.card : ℝ) ≤ (X_3.card : ℝ) * (A_sub.card : ℝ) := by
      linarith only [hsum_ge, hsplit, hlow, hhigh]
    exact le_of_mul_le_mul_right hmul hAsub_pos
  have hX3_pos : (0 : ℝ) < (X_3.card : ℝ) := by linarith
  have hX3_ne : X_3.Nonempty := Finset.card_pos.mp (by exact_mod_cast hX3_pos)
  obtain ⟨x₃', hx₃'⟩ := hX3_ne
  -- Step 5: Restricted-unit sumset upper bound for every `θ ∈ X_3`.
  set K_exp : ℝ := (2 : ℝ) ^ 92 / (27 * α * δ_lb ^ 40)
  have hK_exp_nn : 0 ≤ K_exp :=
    div_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) hα_pos.le) (pow_nonneg hδ_lb_pos.le 40))
  have hbound_v : ∀ θ ∈ X_3,
      let v : (TruncPoly F m')ˣ := mobiusUnit r_star hr x₁ x₂ θ * u₃⁻¹
      ((A_star + v • A_star).card : ℝ) ≤ K_exp * (A_star.card : ℝ) := by
    intro θ hθ v
    have hθS : θ ∈ S_sh := (Finset.mem_filter.mp hθ).1
    have hGθ_ge : α * (H₀.card : ℝ) ≤ ((A_sub ∩ A_of θ).card : ℝ) := by
      rw [← hAsub_card]; exact (Finset.mem_filter.mp hθ).2
    set G_θ : Finset (TruncPoly F m × TruncPoly F m) := A_sub ∩ A_of θ
    set H_θ : Finset (TruncPoly F m' × TruncPoly F m') := G_θ.image ψ
    have hHθ_card : H_θ.card = G_θ.card :=
      Finset.card_image_of_injOn (hψ_inj_Asub.mono (by
        intro z hz; exact Finset.mem_coe.mpr (Finset.mem_inter.mp (Finset.mem_coe.mp hz)).1))
    have hHθ_sub : H_θ ⊆ A_star ×ˢ B' := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨z, hz, rfl⟩
      have hzsub : z ∈ A_sub := (Finset.mem_inter.mp hz).1
      rcases Finset.mem_image.mp hzsub with ⟨p₀, hp₀, rfl⟩
      rw [hψ_sec p₀ hp₀]
      exact Finset.mem_product.mpr
        ⟨(Finset.mem_filter.mp hp₀).2,
         (Finset.mem_filter.mp (Finset.mem_filter.mp hp₀).1).2.2⟩
    have hHθ_ge : α * (3 * δ ^ 2 / 128) * (A₁.card : ℝ) * (B₁.card : ℝ) ≤ (H_θ.card : ℝ) := by
      rw [hHθ_card]
      calc
        α * (3 * δ ^ 2 / 128) * (A₁.card : ℝ) * (B₁.card : ℝ)
            = α * ((δ / 8) * ((3 * δ / 16) * (A₁.card : ℝ)) * (B₁.card : ℝ)) := by ring
        _ ≤ α * ((δ / 8) * (A'.card : ℝ) * (B₁.card : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hA'_card (div_nonneg hδ_pos.le (by norm_num)))
                  hB₁_pos.le)
                hα_pos.le
        _ ≤ α * (H₀.card : ℝ) := mul_le_mul_of_nonneg_left hH0_ge hα_pos.le
        _ ≤ (G_θ.card : ℝ) := hGθ_ge
    -- Projection image bound via `coordChange_proj_image_card_le`.
    have hIm_le : ((H_θ.image (fun p => p.1 + v.val * p.2)).card : ℝ) ≤ L_proj := by
      set lam_θ : TruncPoly F m' := tPow Δv * (mobiusUnit r_star hr x₁ x₂ θ).val
      have hv_lam : v.val * lam₃ = lam_θ := by
        dsimp only [v, lam₃, lam_θ]
        rw [Units.val_mul]
        calc
          (mobiusUnit r_star hr x₁ x₂ θ).val * u₃⁻¹.val * (tPow Δv * u₃.val)
              = tPow Δv * ((mobiusUnit r_star hr x₁ x₂ θ).val * (u₃⁻¹.val * u₃.val)) := by ring
          _ = tPow Δv * (mobiusUnit r_star hr x₁ x₂ θ).val := by
                rw [Units.inv_mul, mul_one]
      have hEq : H_θ.image (fun p => p.1 + v.val * p.2) =
          G_θ.image (fun z => truncMap (Nat.sub_le m r_star) (projDir x₁ z) +
            lam_θ * truncMap (Nat.sub_le m r_star) (projDir x₂ z)) := by
        dsimp only [H_θ]
        rw [Finset.image_image]
        refine Finset.image_congr fun z _ => ?_
        dsimp only [Function.comp_apply, ψ]
        rw [← mul_assoc, hv_lam]
      have hΔθ : polyVal (θ - x₁) - polyVal (x₂ - θ) = Δv := by
        rw [(hS_prop θ hθS).2.1, (hS_prop θ hθS).2.2]
      have hvbθ : polyVal (x₂ - θ) ≤ polyVal (θ - x₁) := by
        rw [(hS_prop θ hθS).2.1, (hS_prop θ hθS).2.2]; exact hvb_le
      have hcoord := coordChange_proj_image_card_le hr (hS_prop θ hθS).1 hvbθ G_θ
      dsimp only at hcoord
      rw [hΔθ] at hcoord
      have hcard : (H_θ.image (fun p => p.1 + v.val * p.2)).card ≤
          ((A_of θ).image (projDir θ)).card := by
        rw [hEq]
        exact hcoord.trans
          (Finset.card_le_card (Finset.image_subset_image Finset.inter_subset_right))
      exact (Nat.cast_le.mpr hcard).trans (hproj_sh θ hθS)
    -- Combine injective sumset bound, Ruzsa–Petridis, and Graph BSG.
    have hinj := injective_sumset_le_diff_mul_restricted_unit hHθ_sub v
    have hdiff_mono : ((A_star - A_star).card : ℝ) * ((B' - A_star).card : ℝ) ≤
        ((A' - A').card : ℝ) * ((B' - A').card : ℝ) := by
      have hsub' : A_star ⊆ A' := Finset.filter_subset _ _
      have h1 : (A_star - A_star).card ≤ (A' - A').card :=
        Finset.card_le_card (Finset.sub_subset_sub hsub' hsub')
      have h2 : (B' - A_star).card ≤ (B' - A').card :=
        Finset.card_le_card (Finset.sub_subset_sub (Subset.refl _) hsub')
      have h1r : ((A_star - A_star).card : ℝ) ≤ ((A' - A').card : ℝ) := Nat.cast_le.mpr h1
      have h2r : ((B' - A_star).card : ℝ) ≤ ((B' - A').card : ℝ) := Nat.cast_le.mpr h2
      exact mul_le_mul h1r h2r (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hstep1 : ((A_star + v • A_star).card : ℝ) * (H_θ.card : ℝ) ≤
        ((A' - A').card : ℝ) * ((B' - A').card : ℝ) * L_proj := by
      calc
        ((A_star + v • A_star).card : ℝ) * (H_θ.card : ℝ)
            ≤ ((A_star - A_star).card : ℝ) * ((B' - A_star).card : ℝ) *
                ((H_θ.image (fun p => p.1 + v.val * p.2)).card : ℝ) := hinj
        _ ≤ ((A' - A').card : ℝ) * ((B' - A').card : ℝ) * L_proj :=
              mul_le_mul hdiff_mono hIm_le (Nat.cast_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hrp := ruzsa_petridis_diff_product_bound A' B'
    have hBSG_L : (δ ^ 5 / 2 ^ 14) * (A₁.card : ℝ) * (B₁.card : ℝ) * ((A' + B').card : ℝ) ≤
        L_proj ^ 3 :=
      hBSG.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hSH_le 3)
    exact bsg_ruzsa_unit_sumset_algebra hA₁_pos hB₁_pos hA'_pos hB'_pos hAstar_pos hL_proj_pos
      hδ_pos hδ_lb_pos hδ_lb_le_δ hα_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      hA'_card hB'_card hAstar_ge_A1 hA1B1_ge hHθ_ge hstep1 hrp hBSG_L
  -- Step 6: Unit-shift invariance from basepoint `x₃` to `x₃' ∈ X_3` via Plünnecke–Ruzsa.
  refine ⟨A_star, X_3, x₃', hAstar_ne, hAstar_le, Finset.filter_subset _ _, hx₃',
    hX3_ge, hAstar_frost, ?_⟩
  intro θ hθ u_of _α
  set u₀ : (TruncPoly F m')ˣ := mobiusUnit r_star hr x₁ x₂ x₃' * u₃⁻¹
  have hv_eq : u_of θ * u₀ = mobiusUnit r_star hr x₁ x₂ θ * u₃⁻¹ := by
    dsimp only [u_of, u₀]
    rw [mul_assoc, ← mul_assoc (mobiusUnit r_star hr x₁ x₂ x₃')⁻¹, inv_mul_cancel, one_mul]
  have hcard_shift : (A_star + (u_of θ) • A_star).card =
      ((u_of θ * u₀) • A_star + u₀ • A_star).card := by
    have hEq : u₀ • (A_star + (u_of θ) • A_star) = u₀ • A_star + (u_of θ * u₀) • A_star := by
      ext y
      simp only [Finset.mem_smul_finset, Finset.mem_add]
      constructor
      · rintro ⟨w, ⟨a, ha, b, ⟨c, hc, rfl⟩, rfl⟩, rfl⟩
        refine ⟨u₀ • a, ⟨a, ha, rfl⟩, (u_of θ * u₀) • c, ⟨c, hc, rfl⟩, ?_⟩
        rw [smul_add, smul_comm u₀ (u_of θ) c, ← mul_smul]
      · rintro ⟨x, ⟨a, ha, rfl⟩, z, ⟨c, hc, rfl⟩, rfl⟩
        refine ⟨a + (u_of θ) • c, ⟨a, ha, (u_of θ) • c, ⟨c, hc, rfl⟩, rfl⟩, ?_⟩
        rw [smul_add, smul_comm u₀ (u_of θ) c, ← mul_smul]
    rw [add_comm ((u_of θ * u₀) • A_star) (u₀ • A_star), ← hEq]
    exact (Finset.card_smul_finset u₀ (A_star + (u_of θ) • A_star)).symm
  have htri_nat := Finset.ruzsa_triangle_inequality_add_add_add
    ((u_of θ * u₀) • A_star) A_star (u₀ • A_star)
  have htri : (((u_of θ * u₀) • A_star + u₀ • A_star).card : ℝ) * (A_star.card : ℝ) ≤
      (((u_of θ * u₀) • A_star + A_star).card : ℝ) * ((A_star + u₀ • A_star).card : ℝ) := by
    exact_mod_cast htri_nat
  rw [← hcard_shift, add_comm ((u_of θ * u₀) • A_star) A_star, hv_eq] at htri
  have hb1 : ((A_star + (mobiusUnit r_star hr x₁ x₂ θ * u₃⁻¹) • A_star).card : ℝ) ≤
      K_exp * (A_star.card : ℝ) := hbound_v θ hθ
  have hb2 : ((A_star + u₀ • A_star).card : ℝ) ≤ K_exp * (A_star.card : ℝ) := hbound_v x₃' hx₃'
  have hmul : ((A_star + (u_of θ) • A_star).card : ℝ) * (A_star.card : ℝ) ≤
      (K_exp ^ 2 * (A_star.card : ℝ)) * (A_star.card : ℝ) := by
    calc
      ((A_star + (u_of θ) • A_star).card : ℝ) * (A_star.card : ℝ)
          ≤ ((A_star + (mobiusUnit r_star hr x₁ x₂ θ * u₃⁻¹) • A_star).card : ℝ) *
              ((A_star + u₀ • A_star).card : ℝ) := htri
      _ ≤ (K_exp * (A_star.card : ℝ)) * (K_exp * (A_star.card : ℝ)) :=
            mul_le_mul hb1 hb2 (Nat.cast_nonneg _) (mul_nonneg hK_exp_nn hAstar_pos.le)
      _ = (K_exp ^ 2 * (A_star.card : ℝ)) * (A_star.card : ℝ) := by ring
  exact le_of_mul_le_mul_right hmul hAstar_pos

end BSGHeavyFiberAndExpansion

/-! ## Section 3: Discretized Sub-Half Bourgain Projection Theorems -/

section DiscretizedBourgainProjection

/-- Elementary exponential dominance over polynomials: for `q > 1`, `C > 0`, `γ > 0`, and `d : ℕ`,
there exists `m₀` such that `C * (m + 1)^d < q^(γ * m)` for all `m ≥ m₀`. -/
private lemma exists_m_poly_le_rpow {q C γ : ℝ} (d : ℕ)
    (hq : 1 < q) (hC : 0 < C) (hγ : 0 < γ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → C * ((m : ℝ) + 1) ^ d < q ^ (γ * (m : ℝ)) := by
  have hq_pos : 0 < q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos hq
  set a : ℝ := γ * Real.log q
  have ha_pos : 0 < a := mul_pos hγ hlogq
  set fac : ℝ := (Nat.factorial (d + 1) : ℝ)
  have hfac_pos : 0 < fac := Nat.cast_pos.mpr (Nat.factorial_pos _)
  set B : ℝ := C * (2 : ℝ) ^ d * fac / a ^ (d + 1)
  refine ⟨max 1 (Nat.floor B + 1), fun m hm => ?_⟩
  have hm1_nat : 1 ≤ m := le_trans (le_max_left _ _) hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1_nat
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_gt_B : B < (m : ℝ) := by
    have h1 : (Nat.floor B + 1 : ℕ) ≤ m := le_trans (le_max_right _ _) hm
    have h2 : B < ((Nat.floor B + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one B
    exact lt_of_lt_of_le h2 (by exact_mod_cast h1)
  have hpow_le : ((m : ℝ) + 1) ^ d ≤ (2 : ℝ) ^ d * (m : ℝ) ^ d := by
    have hle : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
    calc
      ((m : ℝ) + 1) ^ d ≤ (2 * (m : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) hle d
      _ = (2 : ℝ) ^ d * (m : ℝ) ^ d := mul_pow _ _ _
  have hpoly_lt : C * ((m : ℝ) + 1) ^ d < (a * (m : ℝ)) ^ (d + 1) / fac := by
    have hmul : C * (2 : ℝ) ^ d * fac < a ^ (d + 1) * (m : ℝ) := by
      have hB : B * a ^ (d + 1) = C * (2 : ℝ) ^ d * fac := by
        dsimp only [B]; exact div_mul_cancel₀ _ (pow_pos ha_pos _).ne'
      have hlt := mul_lt_mul_of_pos_right hm_gt_B (pow_pos ha_pos (d + 1))
      linarith only [hB, hlt]
    have hmul2 : C * (2 : ℝ) ^ d * (m : ℝ) ^ d * fac < (a * (m : ℝ)) ^ (d + 1) := by
      have hlt := mul_lt_mul_of_pos_right hmul (pow_pos hm_pos d)
      have hL : C * (2 : ℝ) ^ d * fac * (m : ℝ) ^ d = C * (2 : ℝ) ^ d * (m : ℝ) ^ d * fac := by ring
      have hR : a ^ (d + 1) * (m : ℝ) * (m : ℝ) ^ d = (a * (m : ℝ)) ^ (d + 1) := by
        rw [mul_pow, pow_succ]; ring
      linarith only [hlt, hL, hR]
    calc
      C * ((m : ℝ) + 1) ^ d ≤ C * ((2 : ℝ) ^ d * (m : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_left hpow_le hC.le
      _ = (C * (2 : ℝ) ^ d * (m : ℝ) ^ d * fac) / fac := by
            field_simp [hfac_pos.ne']
      _ < (a * (m : ℝ)) ^ (d + 1) / fac := div_lt_div_of_pos_right hmul2 hfac_pos
  have hexp_ge : (a * (m : ℝ)) ^ (d + 1) / fac ≤ Real.exp (a * (m : ℝ)) := by
    dsimp only [fac]
    exact Real.pow_div_factorial_le_exp (a * (m : ℝ)) (mul_nonneg ha_pos.le hm_pos.le) (d + 1)
  have hrew : Real.exp (a * (m : ℝ)) = q ^ (γ * (m : ℝ)) := by
    rw [Real.rpow_def_of_pos hq_pos]
    congr 1; dsimp only [a]; ring
  linarith only [hpoly_lt, hexp_ge, hrew]

/-- Monotonicity of 2D Frostman finsets in the exponent `s`. -/
private lemma isFrostmanFinset2D_mono_s {F : Type*} [Fintype F] [Nonempty F] [DecidableEq F] {m : ℕ}
    {s₁ s₂ C : ℝ} {A : Finset (TruncPoly F m × TruncPoly F m)}
    (hs : s₁ ≤ s₂) (hA : IsFrostmanFinset2D s₂ C A) :
    IsFrostmanFinset2D s₁ C A := by
  refine ⟨hA.1, fun k hk y => ?_⟩
  have hq_ge1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 1 ≤ Fintype.card F)
  have hC_nn : 0 ≤ C := by linarith [isFrostmanFinset2D_C_ge_one hA]
  have hrpow : (Fintype.card F : ℝ) ^ (-s₂ * (k : ℝ)) ≤ (Fintype.card F : ℝ) ^ (-s₁ * (k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hq_ge1 (by nlinarith only [hs, Nat.cast_nonneg (α := ℝ) k])
  exact (hA.2 k hk y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hC_nn) (Nat.cast_nonneg _))

/-- Monotonicity of 1D Frostman finsets in the exponent `t`. -/
private lemma isFrostmanFinset_mono_t {F : Type*} [Fintype F] [Nonempty F] [DecidableEq F] {m : ℕ}
    {t₁ t₂ C : ℝ} {X : Finset (TruncPoly F m)}
    (ht : t₁ ≤ t₂) (hX : IsFrostmanFinset t₂ C X) :
    IsFrostmanFinset t₁ C X := by
  refine ⟨hX.1, fun k hk y => ?_⟩
  have hq_ge1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 1 ≤ Fintype.card F)
  have hC_nn : 0 ≤ C := by linarith [isFrostmanFinset_C_ge_one hX]
  have hrpow : (Fintype.card F : ℝ) ^ (-t₂ * (k : ℝ)) ≤ (Fintype.card F : ℝ) ^ (-t₁ * (k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hq_ge1 (by nlinarith only [ht, Nat.cast_nonneg (α := ℝ) k])
  exact (hX.2 k hk y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hC_nn) (Nat.cast_nonneg _))

/-- Pure real-number algebra for the final expansion contradiction:
combines upper bounds on `α⁻¹` and `δ_lb⁻¹` with `h_contra` to refute
`q ^ (ε_flat * m'_r) ≤ (2 ^ 92 / (27 * α * δ_lb ^ 40)) ^ 2`. -/
private lemma bourgain_final_contra_algebra
    {q δ_lb α r1 ε₀ c c_star ε_flat m_r m'_r : ℝ}
    (hq_pos : 0 < q) (hδ_lb_pos : 0 < δ_lb) (hα_pos : 0 < α)
    (hδ_lb_inv : δ_lb⁻¹ ≤ 8 * r1 ^ 2 * q ^ ((4 * ε₀ + 2 * c + 4 * c_star) * m_r))
    (hα_inv : α⁻¹ ≤ 16 * r1 ^ 2 * q ^ (3 * ε₀ * m_r))
    (hq_exp_le : q ^ (ε_flat * m'_r) ≤ ((2 : ℝ) ^ 92 / (27 * α * δ_lb ^ 40)) ^ 2)
    (h_contra : ((2 : ℝ) ^ 92 / 27 * 16 * (8 : ℝ) ^ 40) ^ 2 * r1 ^ 164 *
      q ^ ((326 * ε₀ + 160 * c + 320 * c_star) * m_r) < q ^ (ε_flat * m'_r)) :
    False := by
  have hδ40 : (δ_lb ^ 40)⁻¹ ≤ (8 : ℝ) ^ 40 * r1 ^ 80 *
      q ^ ((160 * ε₀ + 80 * c + 160 * c_star) * m_r) := by
    rw [← inv_pow]
    have hpow := pow_le_pow_left₀ (inv_nonneg.mpr hδ_lb_pos.le) hδ_lb_inv 40
    have hq40 : (q ^ ((4 * ε₀ + 2 * c + 4 * c_star) * m_r)) ^ 40 =
        q ^ ((160 * ε₀ + 80 * c + 160 * c_star) * m_r) := by
      rw [← Real.rpow_natCast (q ^ ((4 * ε₀ + 2 * c + 4 * c_star) * m_r)) 40,
        ← Real.rpow_mul hq_pos.le]; congr 1; push_cast; ring
    have hr80 : (r1 ^ 2) ^ 40 = r1 ^ 80 := by ring
    rw [mul_pow, mul_pow, hr80, hq40] at hpow
    exact hpow
  have hK_ub : (2 : ℝ) ^ 92 / (27 * α * δ_lb ^ 40) ≤
      ((2 : ℝ) ^ 92 / 27 * 16 * (8 : ℝ) ^ 40) * r1 ^ 82 *
        q ^ ((163 * ε₀ + 80 * c + 160 * c_star) * m_r) := by
    have hrew : (2 : ℝ) ^ 92 / (27 * α * δ_lb ^ 40) =
        ((2 : ℝ) ^ 92 / 27) * α⁻¹ * (δ_lb ^ 40)⁻¹ := by
      field_simp [hα_pos.ne', (pow_pos hδ_lb_pos 40).ne']
    rw [hrew]
    calc
      ((2 : ℝ) ^ 92 / 27) * α⁻¹ * (δ_lb ^ 40)⁻¹
          ≤ ((2 : ℝ) ^ 92 / 27) * (16 * r1 ^ 2 * q ^ (3 * ε₀ * m_r)) *
              ((8 : ℝ) ^ 40 * r1 ^ 80 * q ^ ((160 * ε₀ + 80 * c + 160 * c_star) * m_r)) := by
            gcongr
      _ = ((2 : ℝ) ^ 92 / 27 * 16 * (8 : ℝ) ^ 40) * r1 ^ 82 *
            q ^ ((163 * ε₀ + 80 * c + 160 * c_star) * m_r) := by
            have hadd : q ^ (3 * ε₀ * m_r) *
                q ^ ((160 * ε₀ + 80 * c + 160 * c_star) * m_r) =
                q ^ ((163 * ε₀ + 80 * c + 160 * c_star) * m_r) := by
              rw [← Real.rpow_add hq_pos]; congr 1; ring
            calc
              ((2 : ℝ) ^ 92 / 27) * (16 * r1 ^ 2 * q ^ (3 * ε₀ * m_r)) *
                  ((8 : ℝ) ^ 40 * r1 ^ 80 * q ^ ((160 * ε₀ + 80 * c + 160 * c_star) * m_r))
                  = ((2 : ℝ) ^ 92 / 27 * 16 * (8 : ℝ) ^ 40) * r1 ^ 82 *
                      (q ^ (3 * ε₀ * m_r) * q ^ ((160 * ε₀ + 80 * c + 160 * c_star) * m_r)) := by
                    ring
              _ = ((2 : ℝ) ^ 92 / 27 * 16 * (8 : ℝ) ^ 40) * r1 ^ 82 *
                    q ^ ((163 * ε₀ + 80 * c + 160 * c_star) * m_r) := by rw [hadd]
  have hK_sq : ((2 : ℝ) ^ 92 / (27 * α * δ_lb ^ 40)) ^ 2 ≤
      ((2 : ℝ) ^ 92 / 27 * 16 * (8 : ℝ) ^ 40) ^ 2 * r1 ^ 164 *
        q ^ ((326 * ε₀ + 160 * c + 320 * c_star) * m_r) := by
    have hpow := pow_le_pow_left₀ (by positivity) hK_ub 2
    have hq2 : (q ^ ((163 * ε₀ + 80 * c + 160 * c_star) * m_r)) ^ 2 =
        q ^ ((326 * ε₀ + 160 * c + 320 * c_star) * m_r) := by
      rw [sq, ← Real.rpow_add hq_pos]; congr 1; ring
    have hr164 : (r1 ^ 82) ^ 2 = r1 ^ 164 := by ring
    rw [mul_pow, mul_pow, hr164, hq2] at hpow
    exact hpow
  linarith only [hq_exp_le, hK_sq, h_contra]

/-- Pure real-number algebra for the `A_star` Frostman prefactor bound. -/
private lemma bourgain_Astar_frostman_prefactor
    {q δ_lb r1 q4r ε₀ c c_star ε_fl0 m_r m'_r : ℝ}
    (hq_pos : 0 < q) (hδ_lb_pos : 0 < δ_lb) (hq4r_nn : 0 ≤ q4r)
    (hq4r_le : q4r ≤ q ^ (4 * c_star * m_r))
    (hδ_lb_inv : δ_lb⁻¹ ≤ 8 * r1 ^ 2 * q ^ ((4 * ε₀ + 2 * c + 4 * c_star) * m_r))
    (h_frost_A : (1024 / 3 : ℝ) * (8 * r1 ^ 2) ^ 3 *
      q ^ ((11 * ε₀ + 4 * c + 12 * c_star) * m_r) ≤ q ^ (ε_fl0 * m'_r)) :
    (1 : ℝ)⁻¹ * (1024 / (3 * δ_lb ^ 2)) * (8 * r1 ^ 2 * q ^ (3 * ε₀ * m_r)) * q4r ≤
      q ^ (ε_fl0 * m'_r) := by
  have hδ2 : (δ_lb ^ 2)⁻¹ ≤ (8 * r1 ^ 2) ^ 2 *
      q ^ ((8 * ε₀ + 4 * c + 8 * c_star) * m_r) := by
    rw [← inv_pow]
    have hpow := pow_le_pow_left₀ (inv_nonneg.mpr hδ_lb_pos.le) hδ_lb_inv 2
    have hsq : (q ^ ((4 * ε₀ + 2 * c + 4 * c_star) * m_r)) ^ 2 =
        q ^ ((8 * ε₀ + 4 * c + 8 * c_star) * m_r) := by
      rw [sq, ← Real.rpow_add hq_pos]; congr 1; ring
    rw [mul_pow, hsq] at hpow
    exact hpow
  calc
    (1 : ℝ)⁻¹ * (1024 / (3 * δ_lb ^ 2)) * (8 * r1 ^ 2 * q ^ (3 * ε₀ * m_r)) * q4r
        = (1024 / 3 : ℝ) * (δ_lb ^ 2)⁻¹ * (8 * r1 ^ 2 * q ^ (3 * ε₀ * m_r)) * q4r := by ring
    _ ≤ (1024 / 3 : ℝ) * ((8 * r1 ^ 2) ^ 2 * q ^ ((8 * ε₀ + 4 * c + 8 * c_star) * m_r)) *
          (8 * r1 ^ 2 * q ^ (3 * ε₀ * m_r)) * q ^ (4 * c_star * m_r) := by gcongr
    _ = (1024 / 3 : ℝ) * (8 * r1 ^ 2) ^ 3 * q ^ ((11 * ε₀ + 4 * c + 12 * c_star) * m_r) := by
          have hadd : q ^ ((8 * ε₀ + 4 * c + 8 * c_star) * m_r) * q ^ (3 * ε₀ * m_r) *
              q ^ (4 * c_star * m_r) = q ^ ((11 * ε₀ + 4 * c + 12 * c_star) * m_r) := by
            rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]; congr 1; ring
          calc
            (1024 / 3 : ℝ) * ((8 * r1 ^ 2) ^ 2 * q ^ ((8 * ε₀ + 4 * c + 8 * c_star) * m_r)) *
                (8 * r1 ^ 2 * q ^ (3 * ε₀ * m_r)) * q ^ (4 * c_star * m_r)
                = (1024 / 3 : ℝ) * (8 * r1 ^ 2) ^ 3 *
                    (q ^ ((8 * ε₀ + 4 * c + 8 * c_star) * m_r) * q ^ (3 * ε₀ * m_r) *
                      q ^ (4 * c_star * m_r)) := by ring
            _ = (1024 / 3 : ℝ) * (8 * r1 ^ 2) ^ 3 *
                  q ^ ((11 * ε₀ + 4 * c + 12 * c_star) * m_r) := by rw [hadd]
    _ ≤ q ^ (ε_fl0 * m'_r) := h_frost_A

/-- Second half of the core contradiction: given the BSG/heavy-fiber output `(A_star, X_3, x₃')`
from Helper 2, invokes `mobius_shell_frostman_and_tree`, `hflat_m'`, and
`l2_flattening_to_sumset_expansion` to derive `False`. -/
private lemma bourgain_flattening_contradiction_from_bsg
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m r_star k₀ : ℕ} (hr : r_star < m)
    {s_min σ σ_max t_eff η_top ε_T_min δ₀ δ_P c_star ε_fl0 ε_flat ε₀ c : ℝ}
    (ht_eff : 0 < t_eff) (ht_lt1 : t_eff < 1)
    (hη_pos : 0 < η_top) (hη_lt1 : η_top < 1)
    (hδ₀_pos : 0 < δ₀) (hεT_pos : 0 < ε_T_min) (hc_star_nn : 0 ≤ c_star)
    (hσ_le : σ ≤ σ_max) (hη_def : η_top = (2 - σ_max) / 4)
    (hr_le : (r_star : ℝ) ≤ c_star * (m : ℝ))
    (hm'_ge_half : (m : ℝ) / 2 ≤ ((m - r_star : ℕ) : ℝ))
    (hδP_def : δ_P = δ₀ / 2)
    (hk₀_floor : k₀ = Nat.floor ((η_top / 8) * ((m - r_star : ℕ) : ℝ)))
    (h_c_eta : c + c_star ≤ η_top)
    (h_frost_A : (1024 / 3 : ℝ) * (8 * ((r_star + 1 : ℕ) : ℝ) ^ 2) ^ 3 *
      (Fintype.card F : ℝ) ^ ((11 * ε₀ + 4 * c + 12 * c_star) * (m : ℝ)) ≤
      (Fintype.card F : ℝ) ^ (ε_fl0 * ((m - r_star : ℕ) : ℝ)))
    (h_frost_V : 32 * ((r_star + 1 : ℕ) : ℝ) ^ 2 *
      (Fintype.card F : ℝ) ^ ((5 * ε₀ + 3 * c_star) * (m : ℝ)) ≤
      (Fintype.card F : ℝ) ^ (ε_fl0 * ((m - r_star : ℕ) : ℝ)))
    (h_tree_V : 32 * ((r_star + 1 : ℕ) : ℝ) ^ 2 *
      (Fintype.card F : ℝ) ^ ((4 * ε₀ + 2 * c_star - ε_T_min) * (m : ℝ)) ≤
      (Fintype.card F : ℝ) ^ (-(ε_T_min / 2) * (m : ℝ)))
    (h_contra : ((2 : ℝ) ^ 92 / 27 * 16 * (8 : ℝ) ^ 40) ^ 2 *
      ((r_star + 1 : ℕ) : ℝ) ^ 164 *
      (Fintype.card F : ℝ) ^ ((326 * ε₀ + 160 * c + 320 * c_star) * (m : ℝ)) <
      (Fintype.card F : ℝ) ^ (ε_flat * ((m - r_star : ℕ) : ℝ)))
    {x₁ x₂ x₃' : TruncPoly F m} {v_a v_b : ℕ}
    (hsep12 : polyVal (x₂ - x₁) ≤ r_star) (hva_le : v_a ≤ r_star) (hvb_le : v_b ≤ r_star)
    {A : Finset (TruncPoly F m × TruncPoly F m)} (hA_ne : A.Nonempty)
    (hA_card : (Fintype.card F : ℝ) ^ ((σ - ε₀) * (m : ℝ)) ≤ (A.card : ℝ))
    {X X₁ S_sh X_3 : Finset (TruncPoly F m)}
    (hX_frost : IsFrostmanFinset t_eff ((Fintype.card F : ℝ) ^ (ε₀ * (m : ℝ))) X)
    (hS_sub_X₁ : S_sh ⊆ X₁) (hX3_sub_X : X_3 ⊆ X) (hx₃' : x₃' ∈ X_3)
    (hS_ne : S_sh.Nonempty) (hX₁_pos : (0 : ℝ) < (X₁.card : ℝ))
    (hX3_shell : ∀ x ∈ X_3, polyVal (x - x₁) = v_a ∧ polyVal (x₂ - x) = v_b)
    {A_star : Finset (TruncPoly F (m - r_star))}
    (hAstar_ne : A_star.Nonempty)
    (hAstar_le : (A_star.card : ℝ) ≤ (Fintype.card F : ℝ) ^ ((σ / 2 + c) * (m : ℝ)))
    (hX3_dense : (X.card : ℝ) ≤
      (32 * ((r_star + 1 : ℕ) : ℝ) ^ 2 * ((Fintype.card F : ℝ) ^ (ε₀ * (m : ℝ))) ^ 4) *
        (X_3.card : ℝ))
    (hAstar_frost : ∀ (k : ℕ) (hk : k ≤ m - r_star), k₀ ≤ k → ∀ y : TruncPoly F k,
      pushProj hk (uniformMeasure A_star) y ≤
        (1 : ℝ)⁻¹ *
          (1024 / (3 * ((A.card : ℝ) /
            ((8 * ((r_star + 1 : ℕ) : ℝ) ^ 2 * ((Fintype.card F : ℝ) ^ (ε₀ * (m : ℝ))) ^ 3) *
              (Fintype.card F : ℝ) ^ (4 * r_star) *
              ((Fintype.card F : ℝ) ^ ((σ / 2 + c) * (m : ℝ))) ^ 2)) ^ 2)) *
          (8 * ((r_star + 1 : ℕ) : ℝ) ^ 2 * ((Fintype.card F : ℝ) ^ (ε₀ * (m : ℝ))) ^ 3) *
          (Fintype.card F : ℝ) ^ (4 * r_star) *
          (Fintype.card F : ℝ) ^ (-(min s_min t_eff / 40) * (k : ℝ)))
    (hsumset_ub : ∀ θ ∈ X_3,
      let u_of : TruncPoly F m → (TruncPoly F (m - r_star))ˣ := fun x =>
        mobiusUnit r_star hr x₁ x₂ x * (mobiusUnit r_star hr x₁ x₂ x₃')⁻¹
      let avg : ℝ := (1 / (8 * ((r_star + 1 : ℕ) : ℝ) ^ 2)) *
        ((Fintype.card F : ℝ) ^ (ε₀ * (m : ℝ)))⁻¹ ^ 3 * (X₁.card : ℝ)
      let α : ℝ := avg / (2 * (S_sh.card : ℝ))
      let δ_lb : ℝ := (A.card : ℝ) /
        ((8 * ((r_star + 1 : ℕ) : ℝ) ^ 2 * ((Fintype.card F : ℝ) ^ (ε₀ * (m : ℝ))) ^ 3) *
          (Fintype.card F : ℝ) ^ (4 * r_star) *
          ((Fintype.card F : ℝ) ^ ((σ / 2 + c) * (m : ℝ))) ^ 2)
      ((A_star + (u_of θ) • A_star).card : ℝ) ≤
        ((2 : ℝ) ^ 92 / (27 * α * δ_lb ^ 40)) ^ 2 * (A_star.card : ℝ))
    (htree : ∀ (x₁ x₂ : TruncPoly F m), polyVal (x₂ - x₁) ≤ r_star →
      ∀ (d : ℕ) (E : Subfield F) (γ : Fˣ), isAdmissibleTreeParam d E →
      ∀ (S_T : Finset (TruncPoly F m)), S_T ⊆ X →
        isProjCrossRatioTree d E γ (Nat.ceil (δ_P * (m : ℝ))) r_star hr x₁ x₂ S_T →
        (S_T.card : ℝ) ≤ (Fintype.card F : ℝ) ^ (-ε_T_min * (m : ℝ)) * (X.card : ℝ))
    (hflat_m' : ∀ (ν : TruncPoly F (m - r_star) → ℝ) (σ_u : (TruncPoly F (m - r_star))ˣ → ℝ),
      (∀ x, 0 ≤ ν x) → (∑ x, ν x ≤ 1) →
      (∀ b, 0 ≤ σ_u b) → (∑ b, σ_u b ≤ 1) →
      (Fintype.card F : ℝ) ^ (-(1 - η_top) * ((m - r_star : ℕ) : ℝ)) ≤ l2NormSq ν →
      (∀ (k : ℕ) (hk : k ≤ m - r_star), (η_top / 8) * ((m - r_star : ℕ) : ℝ) ≤ (k : ℝ) →
        ∀ y : TruncPoly F k,
          pushProj hk ν y ≤
            (Fintype.card F : ℝ) ^ (-(min s_min t_eff / 40) * (k : ℝ) +
              ε_fl0 * ((m - r_star : ℕ) : ℝ))) →
      (∀ (k : ℕ) (hk : k ≤ m - r_star), 1 ≤ k →
        ∀ y : (TruncPoly F k)ˣ,
          pushProjUnit hk σ_u y ≤
            (Fintype.card F : ℝ) ^ (-t_eff * (k : ℝ) + ε_fl0 * ((m - r_star : ℕ) : ℝ))) →
      (∀ (d : ℕ) (E : Subfield F) (γ : Fˣ), isAdmissibleTreeParam d E →
        ∀ (B : Finset (TruncPoly F (m - r_star))ˣ),
          isQuotientTwistedTree d E γ (Nat.ceil (δ₀ * ((m - r_star : ℕ) : ℝ))) B →
          ∑ b ∈ B, σ_u b ≤
            (Fintype.card F : ℝ) ^ (-(ε_T_min / 2) * ((m - r_star : ℕ) : ℝ))) →
      ∑ b : (TruncPoly F (m - r_star))ˣ, σ_u b * l2NormSq (addConv ν (unitMulPush b ν)) ≤
        (Fintype.card F : ℝ) ^ (-ε_flat * ((m - r_star : ℕ) : ℝ)) * l2NormSq ν) :
    False := by
  classical
  let m' : ℕ := m - r_star
  set q : ℝ := (Fintype.card F : ℝ)
  set κ_ν : ℝ := min s_min t_eff / 40
  have hq_gt1 : (1 : ℝ) < q := by
    dsimp only [q]
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  have hq_pos : 0 < q := by linarith only [hq_gt1]
  set D_A : ℝ := q ^ (ε₀ * (m : ℝ))
  have hD_A_pos : 0 < D_A := Real.rpow_pos_of_pos hq_pos _
  set L_proj : ℝ := q ^ ((σ / 2 + c) * (m : ℝ))
  have hL_proj_pos : 0 < L_proj := Real.rpow_pos_of_pos hq_pos _
  set L_card : ℝ := 8 * ((r_star + 1 : ℕ) : ℝ) ^ 2 * D_A ^ 3
  have hL_card_pos : 0 < L_card := by dsimp only [L_card]; positivity
  set D_S : ℝ := 32 * ((r_star + 1 : ℕ) : ℝ) ^ 2 * D_A ^ 4
  have hD_S_pos : 0 < D_S := by dsimp only [D_S]; positivity
  set avg : ℝ := (1 / (8 * ((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (X₁.card : ℝ)
  have havg_pos : 0 < avg := by dsimp only [avg]; positivity
  have hmob := mobius_shell_frostman_and_tree hr hsep12 ht_eff.le hD_S_pos
    hX_frost hX3_sub_X hX3_dense hva_le hvb_le hX3_shell hx₃'
  dsimp only at hmob
  rcases hmob with ⟨hV_ne, _hX3_le_V, hV_frost, hV_tree⟩
  set u_of : TruncPoly F m → (TruncPoly F m')ˣ := fun x =>
    mobiusUnit r_star hr x₁ x₂ x * (mobiusUnit r_star hr x₁ x₂ x₃')⁻¹
  set V : Finset (TruncPoly F m')ˣ := X_3.image u_of
  -- (a) L² lower bound on `uniformMeasure A_star`.
  have hAstar_l2 : q ^ (-(1 - η_top) * (m' : ℝ)) ≤ l2NormSq (uniformMeasure A_star) := by
    rw [l2NormSq_uniformMeasure hAstar_ne]
    have hAstar_pos : (0 : ℝ) < (A_star.card : ℝ) := Nat.cast_pos.mpr hAstar_ne.card_pos
    have hexp : (σ / 2 + c) * (m : ℝ) ≤ (1 - η_top) * (m' : ℝ) := by
      have hm'_eq : (m' : ℝ) = (m : ℝ) - (r_star : ℝ) := Nat.cast_sub hr.le
      have hm'_ge : (1 - c_star) * (m : ℝ) ≤ (m' : ℝ) := by linarith only [hm'_eq, hr_le]
      have h1 : (1 - η_top) * ((1 - c_star) * (m : ℝ)) ≤ (1 - η_top) * (m' : ℝ) :=
        mul_le_mul_of_nonneg_left hm'_ge (by linarith only [hη_lt1])
      have h2 : (1 - η_top - c_star) * (m : ℝ) ≤ (1 - η_top) * ((1 - c_star) * (m : ℝ)) := by
        have hdiff : (1 - η_top) * ((1 - c_star) * (m : ℝ)) - (1 - η_top - c_star) * (m : ℝ) =
            η_top * c_star * (m : ℝ) := by ring
        have hnn : 0 ≤ η_top * c_star * (m : ℝ) :=
          mul_nonneg (mul_nonneg hη_pos.le hc_star_nn) (Nat.cast_nonneg m)
        linarith only [hdiff, hnn]
      have h3 : (σ / 2 + c) * (m : ℝ) ≤ (1 - η_top - c_star) * (m : ℝ) := by
        have hcoeff : σ / 2 + c ≤ 1 - η_top - c_star := by
          linarith only [hσ_le, hη_def, h_c_eta]
        exact mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg m)
      exact h3.trans (h2.trans h1)
    have hcard_le : (A_star.card : ℝ) ≤ q ^ ((1 - η_top) * (m' : ℝ)) :=
      hAstar_le.trans (Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp)
    rw [neg_mul, Real.rpow_neg hq_pos.le]
    exact inv_anti₀ hAstar_pos hcard_le
  -- Bound `δ_lb⁻¹`.
  set δ_lb : ℝ := (A.card : ℝ) / (L_card * q ^ (4 * r_star) * L_proj ^ 2)
  have hδ_lb_pos : 0 < δ_lb :=
    div_pos (Nat.cast_pos.mpr hA_ne.card_pos)
      (mul_pos (mul_pos hL_card_pos (pow_pos hq_pos _)) (pow_pos hL_proj_pos 2))
  have hq4r : q ^ (4 * r_star) ≤ q ^ (4 * c_star * (m : ℝ)) := by
    rw [← Real.rpow_natCast q (4 * r_star)]
    exact Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by push_cast; linarith only [hr_le])
  have hD3 : D_A ^ 3 = q ^ (3 * ε₀ * (m : ℝ)) := by
    dsimp only [D_A]
    rw [← Real.rpow_natCast (q ^ (ε₀ * (m : ℝ))) 3, ← Real.rpow_mul hq_pos.le]
    congr 1; push_cast; ring
  have hδ_lb_inv : δ_lb⁻¹ ≤ 8 * ((r_star + 1 : ℕ) : ℝ) ^ 2 *
      q ^ ((4 * ε₀ + 2 * c + 4 * c_star) * (m : ℝ)) := by
    have hLproj2 : L_proj ^ 2 = q ^ ((σ + 2 * c) * (m : ℝ)) := by
      dsimp only [L_proj]
      rw [sq, ← Real.rpow_add hq_pos]; congr 1; ring
    have hden_le : L_card * q ^ (4 * r_star) * L_proj ^ 2 ≤
        8 * ((r_star + 1 : ℕ) : ℝ) ^ 2 * q ^ ((3 * ε₀ + 4 * c_star + σ + 2 * c) * (m : ℝ)) := by
      dsimp only [L_card]
      rw [hD3, hLproj2]
      have hprod : q ^ (3 * ε₀ * (m : ℝ)) * q ^ (4 * r_star) * q ^ ((σ + 2 * c) * (m : ℝ)) ≤
          q ^ ((3 * ε₀ + 4 * c_star + σ + 2 * c) * (m : ℝ)) := by
        have h1 : q ^ (3 * ε₀ * (m : ℝ)) * q ^ (4 * r_star) ≤
            q ^ (3 * ε₀ * (m : ℝ)) * q ^ (4 * c_star * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hq4r (Real.rpow_nonneg hq_pos.le _)
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hq_pos.le ((σ + 2 * c) * (m : ℝ)))
        have hadd : q ^ (3 * ε₀ * (m : ℝ)) * q ^ (4 * c_star * (m : ℝ)) *
            q ^ ((σ + 2 * c) * (m : ℝ)) = q ^ ((3 * ε₀ + 4 * c_star + σ + 2 * c) * (m : ℝ)) := by
          rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]; congr 1; ring
        linarith only [h2, hadd]
      calc
        8 * ((r_star + 1 : ℕ) : ℝ) ^ 2 * q ^ (3 * ε₀ * (m : ℝ)) * q ^ (4 * r_star) *
            q ^ ((σ + 2 * c) * (m : ℝ))
            = 8 * ((r_star + 1 : ℕ) : ℝ) ^ 2 *
                (q ^ (3 * ε₀ * (m : ℝ)) * q ^ (4 * r_star) * q ^ ((σ + 2 * c) * (m : ℝ))) := by ring
        _ ≤ 8 * ((r_star + 1 : ℕ) : ℝ) ^ 2 *
              q ^ ((3 * ε₀ + 4 * c_star + σ + 2 * c) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hprod (mul_nonneg (by norm_num) (sq_nonneg _))
    dsimp only [δ_lb]
    rw [inv_div]
    calc
      L_card * q ^ (4 * r_star) * L_proj ^ 2 / (A.card : ℝ)
          ≤ (8 * ((r_star + 1 : ℕ) : ℝ) ^ 2 * q ^ ((3 * ε₀ + 4 * c_star + σ + 2 * c) * (m : ℝ))) /
              q ^ ((σ - ε₀) * (m : ℝ)) :=
            div_le_div₀ (by positivity) hden_le (Real.rpow_pos_of_pos hq_pos _) hA_card
      _ = 8 * ((r_star + 1 : ℕ) : ℝ) ^ 2 *
            (q ^ ((3 * ε₀ + 4 * c_star + σ + 2 * c) * (m : ℝ)) / q ^ ((σ - ε₀) * (m : ℝ))) := by
            ring
      _ = 8 * ((r_star + 1 : ℕ) : ℝ) ^ 2 * q ^ ((4 * ε₀ + 2 * c + 4 * c_star) * (m : ℝ)) := by
            rw [← Real.rpow_sub hq_pos]; congr 2; ring
  -- (b) Projected Frostman bound on `uniformMeasure A_star`.
  have hpre_Astar : (1 : ℝ)⁻¹ * (1024 / (3 * δ_lb ^ 2)) * L_card * q ^ (4 * r_star) ≤
      q ^ (ε_fl0 * (m' : ℝ)) := by
    have hL_eq : L_card = 8 * ((r_star + 1 : ℕ) : ℝ) ^ 2 * q ^ (3 * ε₀ * (m : ℝ)) := by
      dsimp only [L_card]; rw [hD3]
    rw [hL_eq]
    exact bourgain_Astar_frostman_prefactor hq_pos hδ_lb_pos (pow_nonneg hq_pos.le _) hq4r
      hδ_lb_inv h_frost_A
  have hν_frost : ∀ (k : ℕ) (hk : k ≤ m'), (η_top / 8) * (m' : ℝ) ≤ (k : ℝ) →
      ∀ y : TruncPoly F k,
        pushProj hk (uniformMeasure A_star) y ≤ q ^ (-κ_ν * (k : ℝ) + ε_fl0 * (m' : ℝ)) := by
    intro k hk hk_eta y
    have hk0 : k₀ ≤ k := by rw [hk₀_floor]; exact Nat.floor_le_of_le hk_eta
    have hbase := hAstar_frost k hk hk0 y
    calc
      pushProj hk (uniformMeasure A_star) y
          ≤ (1 : ℝ)⁻¹ * (1024 / (3 * δ_lb ^ 2)) * L_card * q ^ (4 * r_star) * q ^ (-κ_ν * (k : ℝ)) :=
            hbase
      _ ≤ q ^ (ε_fl0 * (m' : ℝ)) * q ^ (-κ_ν * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hpre_Astar (Real.rpow_nonneg hq_pos.le _)
      _ = q ^ (-κ_ν * (k : ℝ) + ε_fl0 * (m' : ℝ)) := by
            rw [← Real.rpow_add hq_pos]; congr 1; ring
  -- (c) Unit-projected Frostman bound on `uniformMeasure V`.
  have hpre_V : D_A * D_S * q ^ (2 * (r_star : ℝ) + t_eff * (r_star : ℝ)) ≤
      q ^ (ε_fl0 * (m' : ℝ)) := by
    have hD5 : D_A * D_A ^ 4 = q ^ (5 * ε₀ * (m : ℝ)) := by
      dsimp only [D_A]
      rw [← pow_succ', ← Real.rpow_natCast (q ^ (ε₀ * (m : ℝ))) 5, ← Real.rpow_mul hq_pos.le]
      congr 1; push_cast; ring
    have hqr : q ^ (2 * (r_star : ℝ) + t_eff * (r_star : ℝ)) ≤ q ^ (3 * c_star * (m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hq_gt1.le
        (by nlinarith only [ht_lt1, hr_le, Nat.cast_nonneg (α := ℝ) r_star])
    calc
      D_A * D_S * q ^ (2 * (r_star : ℝ) + t_eff * (r_star : ℝ))
          = 32 * ((r_star + 1 : ℕ) : ℝ) ^ 2 * (D_A * D_A ^ 4) *
              q ^ (2 * (r_star : ℝ) + t_eff * (r_star : ℝ)) := by dsimp only [D_S]; ring
      _ = 32 * ((r_star + 1 : ℕ) : ℝ) ^ 2 * q ^ (5 * ε₀ * (m : ℝ)) *
            q ^ (2 * (r_star : ℝ) + t_eff * (r_star : ℝ)) := by rw [hD5]
      _ ≤ 32 * ((r_star + 1 : ℕ) : ℝ) ^ 2 * q ^ (5 * ε₀ * (m : ℝ)) *
            q ^ (3 * c_star * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hqr
            (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Real.rpow_nonneg hq_pos.le _))
      _ = 32 * ((r_star + 1 : ℕ) : ℝ) ^ 2 * q ^ ((5 * ε₀ + 3 * c_star) * (m : ℝ)) := by
            rw [mul_assoc, ← Real.rpow_add hq_pos]; congr 2; ring
      _ ≤ q ^ (ε_fl0 * (m' : ℝ)) := h_frost_V
  have hσ_frost : ∀ (k : ℕ) (hk : k ≤ m'), 1 ≤ k → ∀ y : (TruncPoly F k)ˣ,
      pushProjUnit hk (uniformMeasure V) y ≤ q ^ (-t_eff * (k : ℝ) + ε_fl0 * (m' : ℝ)) := by
    intro k hk _ y
    have hbase := hV_frost k hk y
    calc
      pushProjUnit hk (uniformMeasure V) y
          ≤ D_A * D_S * q ^ (2 * (r_star : ℝ) + t_eff * (r_star : ℝ)) * q ^ (-t_eff * (k : ℝ)) :=
            hbase
      _ ≤ q ^ (ε_fl0 * (m' : ℝ)) * q ^ (-t_eff * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hpre_V (Real.rpow_nonneg hq_pos.le _)
      _ = q ^ (-t_eff * (k : ℝ) + ε_fl0 * (m' : ℝ)) := by
            rw [← Real.rpow_add hq_pos]; congr 1; ring
  -- (d) Quotient twisted-tree avoidance on `uniformMeasure V`.
  have hσ_tree : ∀ (d : ℕ) (E : Subfield F) (γ : Fˣ), isAdmissibleTreeParam d E →
      ∀ (B : Finset (TruncPoly F m')ˣ),
        isQuotientTwistedTree d E γ (Nat.ceil (δ₀ * (m' : ℝ))) B →
        ∑ b ∈ B, uniformMeasure V b ≤ q ^ (-(ε_T_min / 2) * (m' : ℝ)) := by
    intro d E γ hadm B hB
    obtain ⟨hSB_tree, hB_le⟩ := hV_tree d E γ (Nat.ceil (δ₀ * (m' : ℝ))) B hB
    set S_B : Finset (TruncPoly F m) := X_3.filter (fun x => u_of x ∈ B)
    have hL_le : Nat.ceil (δ_P * (m : ℝ)) ≤ Nat.ceil (δ₀ * (m' : ℝ)) := by
      refine Nat.ceil_mono ?_
      rw [hδP_def]
      nlinarith only [hδ₀_pos, hm'_ge_half]
    have hSB_tree' : isProjCrossRatioTree d E γ (Nat.ceil (δ_P * (m : ℝ))) r_star hr x₁ x₂ S_B :=
      isProjCrossRatioTree_mono_L hL_le hSB_tree
    have hSB_sub_X : S_B ⊆ X := (Finset.filter_subset _ _).trans hX3_sub_X
    have hSB_card : (S_B.card : ℝ) ≤ q ^ (-ε_T_min * (m : ℝ)) * (X.card : ℝ) :=
      htree x₁ x₂ hsep12 d E γ hadm S_B hSB_sub_X hSB_tree'
    have hX3_pos : (0 : ℝ) < (X_3.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨x₃', hx₃'⟩)
    have hSB_ratio : (S_B.card : ℝ) / (X_3.card : ℝ) ≤ D_S * q ^ (-ε_T_min * (m : ℝ)) := by
      rw [div_le_iff₀ hX3_pos]
      calc
        (S_B.card : ℝ) ≤ q ^ (-ε_T_min * (m : ℝ)) * (X.card : ℝ) := hSB_card
        _ ≤ q ^ (-ε_T_min * (m : ℝ)) * (D_S * (X_3.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hX3_dense (Real.rpow_nonneg hq_pos.le _)
        _ = D_S * q ^ (-ε_T_min * (m : ℝ)) * (X_3.card : ℝ) := by ring
    have hq2r : q ^ (2 * r_star) ≤ q ^ (2 * c_star * (m : ℝ)) := by
      rw [← Real.rpow_natCast q (2 * r_star)]
      exact Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by push_cast; linarith only [hr_le])
    have hD4 : D_A ^ 4 = q ^ (4 * ε₀ * (m : ℝ)) := by
      dsimp only [D_A]
      rw [← Real.rpow_natCast (q ^ (ε₀ * (m : ℝ))) 4, ← Real.rpow_mul hq_pos.le]
      congr 1; push_cast; ring
    have hm'_le_m : (m' : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le m r_star)
    have hq_m' : q ^ (-(ε_T_min / 2) * (m : ℝ)) ≤ q ^ (-(ε_T_min / 2) * (m' : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by nlinarith only [hεT_pos, hm'_le_m])
    calc
      ∑ b ∈ B, uniformMeasure V b
          ≤ q ^ (2 * r_star) * ((S_B.card : ℝ) / (X_3.card : ℝ)) := hB_le
      _ ≤ q ^ (2 * c_star * (m : ℝ)) * (D_S * q ^ (-ε_T_min * (m : ℝ))) :=
            mul_le_mul hq2r hSB_ratio (div_nonneg (Nat.cast_nonneg _) hX3_pos.le)
              (Real.rpow_nonneg hq_pos.le _)
      _ = 32 * ((r_star + 1 : ℕ) : ℝ) ^ 2 * q ^ ((4 * ε₀ + 2 * c_star - ε_T_min) * (m : ℝ)) := by
            dsimp only [D_S]; rw [hD4]
            have hadd : q ^ (2 * c_star * (m : ℝ)) * q ^ (4 * ε₀ * (m : ℝ)) *
                q ^ (-ε_T_min * (m : ℝ)) = q ^ ((4 * ε₀ + 2 * c_star - ε_T_min) * (m : ℝ)) := by
              rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]; congr 1; ring
            calc
              q ^ (2 * c_star * (m : ℝ)) *
                  (32 * ((r_star + 1 : ℕ) : ℝ) ^ 2 * q ^ (4 * ε₀ * (m : ℝ)) * q ^ (-ε_T_min * (m : ℝ)))
                  = 32 * ((r_star + 1 : ℕ) : ℝ) ^ 2 *
                      (q ^ (2 * c_star * (m : ℝ)) * q ^ (4 * ε₀ * (m : ℝ)) *
                        q ^ (-ε_T_min * (m : ℝ))) := by ring
              _ = 32 * ((r_star + 1 : ℕ) : ℝ) ^ 2 *
                    q ^ ((4 * ε₀ + 2 * c_star - ε_T_min) * (m : ℝ)) := by rw [hadd]
      _ ≤ q ^ (-(ε_T_min / 2) * (m : ℝ)) := h_tree_V
      _ ≤ q ^ (-(ε_T_min / 2) * (m' : ℝ)) := hq_m'
  -- (e) Apply `hflat_m'` + `l2_flattening_to_sumset_expansion` to derive the contradiction!
  have hflat := hflat_m' (uniformMeasure A_star) (uniformMeasure V)
    (uniformMeasure_nonneg A_star) (sum_uniformMeasure_le_one A_star)
    (uniformMeasure_nonneg V) (sum_uniformMeasure_le_one V)
    hAstar_l2 hν_frost hσ_frost hσ_tree
  rw [sum_uniformMeasure_mul] at hflat
  obtain ⟨u, huV, hexp_u⟩ := l2_flattening_to_sumset_expansion hAstar_ne hV_ne
    (Real.rpow_pos_of_pos hq_pos _) hflat
  rcases Finset.mem_image.mp huV with ⟨θ, hθX3, rfl⟩
  have hub := hsumset_ub θ hθX3
  dsimp only at hub
  have hAstar_pos : (0 : ℝ) < (A_star.card : ℝ) := Nat.cast_pos.mpr hAstar_ne.card_pos
  have hS_pos : (0 : ℝ) < (S_sh.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  set α : ℝ := avg / (2 * (S_sh.card : ℝ))
  have hα_pos : 0 < α := div_pos havg_pos (mul_pos (by norm_num) hS_pos)
  have hq_exp_le : q ^ (ε_flat * (m' : ℝ)) ≤ ((2 : ℝ) ^ 92 / (27 * α * δ_lb ^ 40)) ^ 2 := by
    have h1 : (q ^ (-ε_flat * (m' : ℝ)))⁻¹ * (A_star.card : ℝ) ≤
        ((2 : ℝ) ^ 92 / (27 * α * δ_lb ^ 40)) ^ 2 * (A_star.card : ℝ) := hexp_u.trans hub
    have hinv : (q ^ (-ε_flat * (m' : ℝ)))⁻¹ = q ^ (ε_flat * (m' : ℝ)) := by
      rw [neg_mul, Real.rpow_neg hq_pos.le, inv_inv]
    rw [hinv] at h1
    exact le_of_mul_le_mul_right h1 hAstar_pos
  have hα_inv : α⁻¹ ≤ 16 * ((r_star + 1 : ℕ) : ℝ) ^ 2 * q ^ (3 * ε₀ * (m : ℝ)) := by
    have hS_le_X₁ : (S_sh.card : ℝ) ≤ (X₁.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hS_sub_X₁)
    have hα_lb : (16 * ((r_star + 1 : ℕ) : ℝ) ^ 2 * q ^ (3 * ε₀ * (m : ℝ)))⁻¹ ≤ α := by
      dsimp only [α, avg]
      rw [← hD3]
      have hnum_nn : 0 ≤ (1 / (8 * ((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) :=
        mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg _)))
          (pow_nonneg (inv_nonneg.mpr hD_A_pos.le) 3)) hX₁_pos.le
      calc
        (16 * ((r_star + 1 : ℕ) : ℝ) ^ 2 * D_A ^ 3)⁻¹
            = (1 / (8 * ((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) /
                (2 * (X₁.card : ℝ)) := by
              have hne1 : ((r_star + 1 : ℕ) : ℝ) ^ 2 ≠ 0 :=
                (pow_pos (Nat.cast_pos.mpr (Nat.succ_pos r_star)) 2).ne'
              have hne2 : D_A ≠ 0 := hD_A_pos.ne'
              have hne3 : (X₁.card : ℝ) ≠ 0 := hX₁_pos.ne'
              rw [inv_pow]
              field_simp [hne1, hne2, hne3]
              ring
        _ ≤ (1 / (8 * ((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) /
              (2 * (S_sh.card : ℝ)) :=
            div_le_div_of_nonneg_left hnum_nn (mul_pos (by norm_num) hS_pos)
              (mul_le_mul_of_nonneg_left hS_le_X₁ (by norm_num))
    exact (inv_anti₀ (inv_pos.mpr (mul_pos (mul_pos (by norm_num)
      (pow_pos (Nat.cast_pos.mpr (Nat.succ_pos r_star)) 2)) (Real.rpow_pos_of_pos hq_pos _)))
      hα_lb).trans_eq (inv_inv _)
  exact bourgain_final_contra_algebra hq_pos hδ_lb_pos hα_pos
    hδ_lb_inv hα_inv hq_exp_le h_contra

/-- Core fixed-scale contradiction engine combining:
1. `bad_concentration_directions_small` (Step 1 pre-filter),
2. `bourgain_shell_high_degree_extraction` (Helper 1),
3. `bourgain_bsg_heavy_fiber_and_unit_expansion` (Helper 2),
4. `mobius_shell_frostman_and_tree`,
5. Unconditional `L²`-flattening (`hflat_m'`) + `l2_flattening_to_sumset_expansion`. -/
private lemma bourgain_projection_core_contradiction
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m r_star k₀ : ℕ} (hr : r_star < m) (hk₀ : 2 ≤ k₀) (hk₀m' : k₀ ≤ m - r_star)
    {s_min σ σ_max t_eff η_top ε_T_min δ₀ δ_P c_star ε_fl0 ε_flat ε₀ c : ℝ}
    (hs_min : 0 < s_min) (ht_eff : 0 < t_eff) (ht_lt1 : t_eff < 1)
    (hη_pos : 0 < η_top) (hη_lt1 : η_top < 1)
    (hδ₀_pos : 0 < δ₀) (hεT_pos : 0 < ε_T_min) (hc_star_nn : 0 ≤ c_star)
    (hσ_le : σ ≤ σ_max) (hη_def : η_top = (2 - σ_max) / 4)
    (hr_le : (r_star : ℝ) ≤ c_star * (m : ℝ))
    (hm'_ge_half : (m : ℝ) / 2 ≤ ((m - r_star : ℕ) : ℝ))
    (hδP_def : δ_P = δ₀ / 2)
    (hk₀_floor : k₀ = Nat.floor ((η_top / 8) * ((m - r_star : ℕ) : ℝ)))
    -- Explicit numerical threshold inequalities at scale `m`:
    (h_c_eta : c + c_star ≤ η_top)
    (h_cond1 : 6 * (Fintype.card F : ℝ) ^ (2 * ε₀ * (m : ℝ)) * (m : ℝ) ≤
      (Fintype.card F : ℝ) ^ (12 * (min s_min t_eff / 40) * (k₀ : ℝ)))
    (h_cond2 : 9 * (Fintype.card F : ℝ) ^ (ε₀ * (m : ℝ)) <
      (Fintype.card F : ℝ) ^ (18 * (min s_min t_eff / 40) * (k₀ : ℝ)))
    (h_sep : 12 * (Fintype.card F : ℝ) ^ (5 * ε₀ * (m : ℝ)) ≤
      (Fintype.card F : ℝ) ^ (t_eff * (r_star : ℝ)))
    (h_frost_A : (1024 / 3 : ℝ) * (8 * ((r_star + 1 : ℕ) : ℝ) ^ 2) ^ 3 *
      (Fintype.card F : ℝ) ^ ((11 * ε₀ + 4 * c + 12 * c_star) * (m : ℝ)) ≤
      (Fintype.card F : ℝ) ^ (ε_fl0 * ((m - r_star : ℕ) : ℝ)))
    (h_frost_V : 32 * ((r_star + 1 : ℕ) : ℝ) ^ 2 *
      (Fintype.card F : ℝ) ^ ((5 * ε₀ + 3 * c_star) * (m : ℝ)) ≤
      (Fintype.card F : ℝ) ^ (ε_fl0 * ((m - r_star : ℕ) : ℝ)))
    (h_tree_V : 32 * ((r_star + 1 : ℕ) : ℝ) ^ 2 *
      (Fintype.card F : ℝ) ^ ((4 * ε₀ + 2 * c_star - ε_T_min) * (m : ℝ)) ≤
      (Fintype.card F : ℝ) ^ (-(ε_T_min / 2) * (m : ℝ)))
    (h_contra : ((2 : ℝ) ^ 92 / 27 * 16 * (8 : ℝ) ^ 40) ^ 2 *
      ((r_star + 1 : ℕ) : ℝ) ^ 164 *
      (Fintype.card F : ℝ) ^ ((326 * ε₀ + 160 * c + 320 * c_star) * (m : ℝ)) <
      (Fintype.card F : ℝ) ^ (ε_flat * ((m - r_star : ℕ) : ℝ)))
    -- Input sets `A`, `X` and `L²`-flattening oracle at scale `m' = m - r_*`:
    {A : Finset (TruncPoly F m × TruncPoly F m)} {X : Finset (TruncPoly F m)}
    (hA_frost : IsFrostmanFinset2D s_min ((Fintype.card F : ℝ) ^ (ε₀ * (m : ℝ))) A)
    (hA_card : (Fintype.card F : ℝ) ^ ((σ - ε₀) * (m : ℝ)) ≤ (A.card : ℝ))
    (hX_frost : IsFrostmanFinset t_eff ((Fintype.card F : ℝ) ^ (ε₀ * (m : ℝ))) X)
    (htree : ∀ (x₁ x₂ : TruncPoly F m), polyVal (x₂ - x₁) ≤ r_star →
      ∀ (d : ℕ) (E : Subfield F) (γ : Fˣ), isAdmissibleTreeParam d E →
      ∀ (S_T : Finset (TruncPoly F m)), S_T ⊆ X →
        isProjCrossRatioTree d E γ (Nat.ceil (δ_P * (m : ℝ))) r_star hr x₁ x₂ S_T →
        (S_T.card : ℝ) ≤ (Fintype.card F : ℝ) ^ (-ε_T_min * (m : ℝ)) * (X.card : ℝ))
    (hflat_m' : ∀ (ν : TruncPoly F (m - r_star) → ℝ) (σ_u : (TruncPoly F (m - r_star))ˣ → ℝ),
      (∀ x, 0 ≤ ν x) → (∑ x, ν x ≤ 1) →
      (∀ b, 0 ≤ σ_u b) → (∑ b, σ_u b ≤ 1) →
      (Fintype.card F : ℝ) ^ (-(1 - η_top) * ((m - r_star : ℕ) : ℝ)) ≤ l2NormSq ν →
      (∀ (k : ℕ) (hk : k ≤ m - r_star), (η_top / 8) * ((m - r_star : ℕ) : ℝ) ≤ (k : ℝ) →
        ∀ y : TruncPoly F k,
          pushProj hk ν y ≤
            (Fintype.card F : ℝ) ^ (-(min s_min t_eff / 40) * (k : ℝ) +
              ε_fl0 * ((m - r_star : ℕ) : ℝ))) →
      (∀ (k : ℕ) (hk : k ≤ m - r_star), 1 ≤ k →
        ∀ y : (TruncPoly F k)ˣ,
          pushProjUnit hk σ_u y ≤
            (Fintype.card F : ℝ) ^ (-t_eff * (k : ℝ) + ε_fl0 * ((m - r_star : ℕ) : ℝ))) →
      (∀ (d : ℕ) (E : Subfield F) (γ : Fˣ), isAdmissibleTreeParam d E →
        ∀ (B : Finset (TruncPoly F (m - r_star))ˣ),
          isQuotientTwistedTree d E γ (Nat.ceil (δ₀ * ((m - r_star : ℕ) : ℝ))) B →
          ∑ b ∈ B, σ_u b ≤
            (Fintype.card F : ℝ) ^ (-(ε_T_min / 2) * ((m - r_star : ℕ) : ℝ))) →
      ∑ b : (TruncPoly F (m - r_star))ˣ, σ_u b * l2NormSq (addConv ν (unitMulPush b ν)) ≤
        (Fintype.card F : ℝ) ^ (-ε_flat * ((m - r_star : ℕ) : ℝ)) * l2NormSq ν) :
    ∃ Y : Finset (TruncPoly F m),
      Y ⊆ X ∧
      (1 - (Fintype.card F : ℝ) ^ (-ε₀ * (m : ℝ))) * (X.card : ℝ) ≤ (Y.card : ℝ) ∧
      ∀ θ ∈ Y, ∀ (A' : Finset (TruncPoly F m × TruncPoly F m)),
        A' ⊆ A →
        (Fintype.card F : ℝ) ^ (-ε₀ * (m : ℝ)) * (A.card : ℝ) ≤ (A'.card : ℝ) →
        (Fintype.card F : ℝ) ^ ((σ / 2 + c) * (m : ℝ)) ≤ ((A'.image (projDir θ)).card : ℝ) := by
  classical
  let m' : ℕ := m - r_star
  set q : ℝ := (Fintype.card F : ℝ)
  set κ_ν : ℝ := min s_min t_eff / 40
  have hq_gt1 : (1 : ℝ) < q := by
    dsimp only [q]
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  have hq_pos : 0 < q := by linarith
  set D_A : ℝ := q ^ (ε₀ * (m : ℝ))
  have hD_A_pos : 0 < D_A := Real.rpow_pos_of_pos hq_pos _
  set L_proj : ℝ := q ^ ((σ / 2 + c) * (m : ℝ))
  have hL_proj_pos : 0 < L_proj := Real.rpow_pos_of_pos hq_pos _
  set X_bad : Finset (TruncPoly F m) :=
    X.filter (fun θ => ∃ A' : Finset (TruncPoly F m × TruncPoly F m),
      A' ⊆ A ∧ D_A⁻¹ * (A.card : ℝ) ≤ (A'.card : ℝ) ∧ ((A'.image (projDir θ)).card : ℝ) < L_proj)
  have hD_A_inv : D_A⁻¹ = q ^ (-ε₀ * (m : ℝ)) := by
    dsimp only [D_A]
    rw [← Real.rpow_neg hq_pos.le, neg_mul]
  suffices hXbad_small : (X_bad.card : ℝ) < D_A⁻¹ * (X.card : ℝ) by
    refine ⟨X \ X_bad, Finset.sdiff_subset, ?_, ?_⟩
    · have hcard : ((X \ X_bad).card : ℝ) = (X.card : ℝ) - (X_bad.card : ℝ) := by
        have hsub : X_bad ⊆ X := Finset.filter_subset _ _
        have hnat : (X \ X_bad).card + X_bad.card = X.card :=
          Finset.card_sdiff_add_card_eq_card hsub
        have hreal : ((X \ X_bad).card : ℝ) + (X_bad.card : ℝ) = (X.card : ℝ) := by
          exact_mod_cast hnat
        linarith
      rw [hcard, ← hD_A_inv]
      linarith
    · intro θ hθ A' hA'_sub hA'_card
      have hθX : θ ∈ X := (Finset.mem_sdiff.mp hθ).1
      have hθnb : θ ∉ X_bad := (Finset.mem_sdiff.mp hθ).2
      by_contra hlt
      apply hθnb
      refine Finset.mem_filter.mpr ⟨hθX, A', hA'_sub, ?_, not_le.mp hlt⟩
      rwa [hD_A_inv]
  -- Proof by contradiction: suppose `D_A⁻¹ * |X| ≤ |X_bad|`.
  by_contra hnot
  have hXbad_ge : D_A⁻¹ * (X.card : ℝ) ≤ (X_bad.card : ℝ) := not_lt.mp hnot
  -- Step 1: Pre-filter concentrated directions `X_conc ⊆ X_bad`.
  set X_conc : Finset (TruncPoly F m) :=
    X_bad.filter (fun x => ∃ (k : ℕ) (hk : k ≤ m), k₀ ≤ k ∧ ∃ y : TruncPoly F k,
      (1 : ℝ)⁻¹ * q ^ (-κ_ν * (k : ℝ)) * (A.card : ℝ) ≤
        ((A.filter (fun z => truncMap hk (projDir x z) = y)).card : ℝ))
  have hk₀m : k₀ ≤ m := hk₀m'.trans (Nat.sub_le m r_star)
  have hXconc_sub_X : X_conc ⊆ X := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hD_conc_pos : 0 < 2 * D_A := mul_pos (by norm_num) hD_A_pos
  have hcond1_rw : 3 * (1 : ℝ) * D_A * (2 * D_A) * (m : ℝ) ≤ q ^ (12 * κ_ν * (k₀ : ℝ)) := by
    have hrew : 3 * (1 : ℝ) * D_A * (2 * D_A) * (m : ℝ) =
        6 * q ^ (2 * ε₀ * (m : ℝ)) * (m : ℝ) := by
      dsimp only [D_A]
      have hadd : q ^ (ε₀ * (m : ℝ)) * q ^ (ε₀ * (m : ℝ)) = q ^ (2 * ε₀ * (m : ℝ)) := by
        rw [← Real.rpow_add hq_pos]; congr 1; ring
      calc
        3 * (1 : ℝ) * q ^ (ε₀ * (m : ℝ)) * (2 * q ^ (ε₀ * (m : ℝ))) * (m : ℝ)
            = 6 * (q ^ (ε₀ * (m : ℝ)) * q ^ (ε₀ * (m : ℝ))) * (m : ℝ) := by ring
        _ = 6 * q ^ (2 * ε₀ * (m : ℝ)) * (m : ℝ) := by rw [hadd]
    rw [hrew]; exact h_cond1
  have hcond2_rw : 9 * (1 : ℝ) ^ 2 * D_A < q ^ (18 * κ_ν * (k₀ : ℝ)) := by
    simpa [D_A] using h_cond2
  have hXconc_small : (X_conc.card : ℝ) < (2 * D_A)⁻¹ * (X.card : ℝ) :=
    bad_concentration_directions_small hk₀ hk₀m hs_min ht_eff le_rfl hD_conc_pos
      hA_frost hX_frost hXconc_sub_X (fun x hx => (Finset.mem_filter.mp hx).2)
      hcond1_rw hcond2_rw
  set X₁ : Finset (TruncPoly F m) := X_bad \ X_conc
  have hX₁_sub_X : X₁ ⊆ X := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have hX₁_dense : (2 * D_A)⁻¹ * (X.card : ℝ) ≤ (X₁.card : ℝ) := by
    have hcard : (X₁.card : ℝ) = (X_bad.card : ℝ) - (X_conc.card : ℝ) := by
      have hsub : X_conc ⊆ X_bad := Finset.filter_subset _ _
      have hnat : X₁.card + X_conc.card = X_bad.card := Finset.card_sdiff_add_card_eq_card hsub
      have hreal : (X₁.card : ℝ) + (X_conc.card : ℝ) = (X_bad.card : ℝ) := by exact_mod_cast hnat
      linarith
    have h2 : (2 * D_A)⁻¹ + (2 * D_A)⁻¹ = D_A⁻¹ := by
      rw [mul_inv]; ring
    rw [hcard]
    have hsum : (2 * D_A)⁻¹ * (X.card : ℝ) + (2 * D_A)⁻¹ * (X.card : ℝ) = D_A⁻¹ * (X.card : ℝ) := by
      rw [← add_mul, h2]
    linarith only [hXbad_ge, hXconc_small, hsum]
  -- Define `A_of θ` on `X₁ ⊆ X_bad` by choice.
  have hX₁_bad : ∀ θ ∈ X₁, ∃ A' : Finset (TruncPoly F m × TruncPoly F m),
      A' ⊆ A ∧ D_A⁻¹ * (A.card : ℝ) ≤ (A'.card : ℝ) ∧ ((A'.image (projDir θ)).card : ℝ) < L_proj :=
    fun θ hθ => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hθ).1).2
  let A_of : TruncPoly F m → Finset (TruncPoly F m × TruncPoly F m) := fun θ =>
    if hθ : θ ∈ X₁ then (hX₁_bad θ hθ).choose else ∅
  have hA_of_spec : ∀ θ ∈ X₁, A_of θ ⊆ A ∧ D_A⁻¹ * (A.card : ℝ) ≤ ((A_of θ).card : ℝ) ∧
      ((A_of θ).image (projDir θ)).card < L_proj := by
    intro θ hθ
    have hEq : A_of θ = (hX₁_bad θ hθ).choose := by simp only [A_of, hθ, ↓reduceDIte]
    rw [hEq]
    exact (hX₁_bad θ hθ).choose_spec
  -- Step 2: Apply Helper 1 (`bourgain_shell_high_degree_extraction`).
  have hsep_cond : 6 * D_A * q ^ (-t_eff * (r_star : ℝ)) * (2 * D_A) ≤ D_A⁻¹ ^ 3 := by
    have hpos_r : 0 < q ^ (t_eff * (r_star : ℝ)) := Real.rpow_pos_of_pos hq_pos _
    have hpos_d : 0 < D_A ^ 3 := pow_pos hD_A_pos 3
    have hmul := mul_le_mul_of_nonneg_right h_sep
      (inv_nonneg.mpr (mul_pos hpos_r hpos_d).le)
    have hL : 12 * q ^ (5 * ε₀ * (m : ℝ)) * (q ^ (t_eff * (r_star : ℝ)) * D_A ^ 3)⁻¹ =
        6 * D_A * q ^ (-t_eff * (r_star : ℝ)) * (2 * D_A) := by
      dsimp only [D_A]
      rw [mul_inv, ← Real.rpow_neg hq_pos.le, neg_mul]
      have h5 : q ^ (5 * ε₀ * (m : ℝ)) =
          (q ^ (ε₀ * (m : ℝ))) ^ 2 * (q ^ (ε₀ * (m : ℝ))) ^ 3 := by
        rw [← Real.rpow_natCast (q ^ (ε₀ * (m : ℝ))) 2,
          ← Real.rpow_natCast (q ^ (ε₀ * (m : ℝ))) 3,
          ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hq_pos.le, ← Real.rpow_add hq_pos]
        congr 1; push_cast; ring
      rw [h5]
      have hne : (q ^ (ε₀ * (m : ℝ))) ^ 3 ≠ 0 := (pow_pos (Real.rpow_pos_of_pos hq_pos _) 3).ne'
      field_simp [hne]
      ring
    have hR : q ^ (t_eff * (r_star : ℝ)) * (q ^ (t_eff * (r_star : ℝ)) * D_A ^ 3)⁻¹ = D_A⁻¹ ^ 3 := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hpos_r.ne', one_mul, inv_pow]
    linarith only [hmul, hL, hR]
  obtain ⟨x₁, x₂, x₃, v_a, v_b, S_sh, A_hi, A_123,
      hx₁, hx₂, hsep12, hvb_le, hva_le, hS_sub_X₁, hS_prop, hx₃,
      hA123_sub_hi, hAhi_sub_12, hA123_sub_3, hdeg_hi, hA123_ge_raw⟩ :=
    bourgain_shell_high_degree_extraction hr hA_frost.1 hX_frost hX₁_sub_X hD_conc_pos hX₁_dense
      hD_A_pos (fun θ hθ => ⟨(hA_of_spec θ hθ).1, (hA_of_spec θ hθ).2.1⟩) hsep_cond
  -- Step 3: Apply Helper 2 (`bourgain_bsg_heavy_fiber_and_unit_expansion`).
  set L_card : ℝ := 8 * ((r_star + 1 : ℕ) : ℝ) ^ 2 * D_A ^ 3
  have hL_card_pos : 0 < L_card := by dsimp only [L_card]; positivity
  set avg : ℝ := (1 / (8 * ((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (X₁.card : ℝ)
  have hX₁_pos : (0 : ℝ) < (X₁.card : ℝ) := by
    have hX_pos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hX_frost.1.card_pos
    have : 0 < (2 * D_A)⁻¹ * (X.card : ℝ) := mul_pos (inv_pos.mpr hD_conc_pos) hX_pos
    linarith
  have havg_pos : 0 < avg := by dsimp only [avg]; positivity
  have hA123_ge : (A.card : ℝ) ≤ L_card * (A_123.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hA123_ge_raw hL_card_pos.le
    have hL : L_card * ((1 / (8 * ((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (A.card : ℝ)) =
        (A.card : ℝ) := by
      dsimp only [L_card]
      have hne1 : ((r_star + 1 : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
      have hne2 : D_A ^ 3 ≠ 0 := (pow_pos hD_A_pos 3).ne'
      rw [inv_pow]
      field_simp [hne1, hne2]
    linarith only [hmul, hL]
  have hx₁_nonconc : ∀ (k : ℕ) (hk : k ≤ m), k₀ ≤ k → ∀ y : TruncPoly F k,
      ((A.filter (fun z => truncMap hk (projDir x₁ z) = y)).card : ℝ) <
        (1 : ℝ)⁻¹ * q ^ (-κ_ν * (k : ℝ)) * (A.card : ℝ) := by
    intro k hk hk0 y
    have hx₁_bad : x₁ ∈ X_bad := (Finset.mem_sdiff.mp hx₁).1
    have hx₁_nc : x₁ ∉ X_conc := (Finset.mem_sdiff.mp hx₁).2
    by_contra hge
    exact hx₁_nc (Finset.mem_filter.mpr ⟨hx₁_bad, k, hk, hk0, y, not_lt.mp hge⟩)
  obtain ⟨A_star, X_3, x₃', hAstar_ne, hAstar_le, hX3_sub_S, hx₃', hX3_ge, hAstar_frost,
      hsumset_ub⟩ :=
    bourgain_bsg_heavy_fiber_and_unit_expansion hr hA_frost.1 hsep12 hvb_le hva_le hS_prop hx₃
      hA123_sub_hi hAhi_sub_12 hA123_sub_3 (hA_of_spec x₁ hx₁).1
      hL_proj_pos hL_card_pos havg_pos one_pos hdeg_hi hA123_ge
      (hA_of_spec x₁ hx₁).2.2.le (hA_of_spec x₂ hx₂).2.2.le
      (fun θ hθ => (hA_of_spec θ (hS_sub_X₁ hθ)).2.2.le) hx₁_nonconc
  -- Step 4: Delegate Möbius-shell + `L²`-flattening contradiction to `bourgain_flattening_contradiction_from_bsg`.
  set D_S : ℝ := 32 * ((r_star + 1 : ℕ) : ℝ) ^ 2 * D_A ^ 4
  have hD_S_pos : 0 < D_S := by dsimp only [D_S]; positivity
  have hX3_sub_X : X_3 ⊆ X := hX3_sub_S.trans (hS_sub_X₁.trans hX₁_sub_X)
  have hX3_dense : (X.card : ℝ) ≤ D_S * (X_3.card : ℝ) := by
    have h1 : (D_S)⁻¹ * (X.card : ℝ) ≤ (X_3.card : ℝ) := by
      have hrew : (D_S)⁻¹ = (1 / (16 * ((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (2 * D_A)⁻¹ := by
        dsimp only [D_S]
        have hne1 : ((r_star + 1 : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
        have hne2 : D_A ≠ 0 := hD_A_pos.ne'
        field_simp [hne1, hne2]
        ring
      calc
        D_S⁻¹ * (X.card : ℝ)
            = (1 / (16 * ((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 *
                ((2 * D_A)⁻¹ * (X.card : ℝ)) := by rw [hrew]; ring
        _ ≤ (1 / (16 * ((r_star + 1 : ℕ) : ℝ) ^ 2)) * D_A⁻¹ ^ 3 * (X₁.card : ℝ) :=
              mul_le_mul_of_nonneg_left hX₁_dense (by positivity)
        _ = avg / 2 := by dsimp only [avg]; ring
        _ ≤ (X_3.card : ℝ) := hX3_ge
    have hmul := mul_le_mul_of_nonneg_left h1 hD_S_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hD_S_pos.ne', one_mul] at hmul
  exact bourgain_flattening_contradiction_from_bsg hr ht_eff ht_lt1 hη_pos hη_lt1
    hδ₀_pos hεT_pos hc_star_nn hσ_le hη_def hr_le hm'_ge_half hδP_def hk₀_floor h_c_eta
    h_frost_A h_frost_V h_tree_V h_contra hsep12 hva_le (hvb_le.trans hva_le) hA_frost.1 hA_card
    hX_frost hS_sub_X₁ hX3_sub_X hx₃' ⟨x₃, hx₃⟩ hX₁_pos (fun x hx => (hS_prop x (hX3_sub_S hx)).2)
    hAstar_ne hAstar_le hX3_dense hAstar_frost hsumset_ub htree hflat_m'

/-- Explicit projective-tree depth constant `δ_P(p, F, σ_max, t_min)` appearing in the
discretized Bourgain projection theorem. Crucially, it depends only on `(p, F, σ_max, t_min)`
and is independent of the tree-avoidance exponent `ε_T`, enabling non-circular specialization
to regular-branching Cantor digit sets. -/
noncomputable def bourgainTreeDepth
    (p : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F]
    (σ_max t_min : ℝ) : ℝ :=
  let t_eff : ℝ := min t_min (3 / 4)
  let η_top : ℝ := (2 - σ_max) / 4
  let f : ℕ := Module.finrank (ZMod p) F
  let r₀ : ℕ := Nat.ceil (6 / t_eff)
  let r₁ : ℕ := Nat.ceil (3 / t_eff)
  η_top / (32 * (4 * (f : ℝ) * (r₀ : ℝ) + (r₁ : ℝ) + 2 * (f : ℝ)))

/-- **Explicit-Depth Compact-Box Discretized Bourgain Projection Theorem**:
Identical to `discretized_bourgain_projection_compact_box`, except that the projective-tree
depth `δ_P := bourgainTreeDepth p F σ_max t_min` is exposed explicitly (independently of
`ε_T_min`) together with the shell-cutoff bound `c_star ≤ δ_P / 16`. -/
theorem discretized_bourgain_projection_explicit_deltaP
    (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F]
    [CharP F p] [Algebra (ZMod p) F]
    (s_min σ_max t_min ε_T_min : ℝ)
    (hs_min : 0 < s_min) (hσ_ge : s_min ≤ σ_max) (hσ_lt : σ_max < 2)
    (ht_min : 0 < t_min) (_ht_le : t_min ≤ 1) (hε_T_min : 0 < ε_T_min) :
    let δ_P : ℝ := bourgainTreeDepth p F σ_max t_min
    ∃ (c ε₀ c_star : ℝ) (m₀ : ℕ),
      0 < c ∧ 0 < ε₀ ∧ 0 < δ_P ∧ 0 < c_star ∧ c_star ≤ δ_P / 16 ∧ c_star < 1 / 2 ∧
      ∀ (s₀ σ t ε_T : ℝ),
        s_min ≤ s₀ → σ ≤ σ_max → t_min ≤ t → t ≤ 1 → ε_T_min ≤ ε_T →
        ∀ (m : ℕ), m₀ ≤ m →
          ∀ (A : Finset (TruncPoly F m × TruncPoly F m)) (X : Finset (TruncPoly F m)),
            IsFrostmanFinset2D s₀ ((Fintype.card F : ℝ) ^ (ε₀ * (m : ℝ))) A →
            (Fintype.card F : ℝ) ^ ((σ - ε₀) * (m : ℝ)) ≤ (A.card : ℝ) →
            IsFrostmanFinset t ((Fintype.card F : ℝ) ^ (ε₀ * (m : ℝ))) X →
            (∀ (r_star : ℕ) (hr : r_star < m), (r_star : ℝ) ≤ c_star * (m : ℝ) →
              ∀ (x₁ x₂ : TruncPoly F m), polyVal (x₂ - x₁) ≤ r_star →
              ∀ (d : ℕ) (E : Subfield F) (γ : Fˣ), isAdmissibleTreeParam d E →
              ∀ (S_T : Finset (TruncPoly F m)), S_T ⊆ X →
                isProjCrossRatioTree d E γ (Nat.ceil (δ_P * (m : ℝ))) r_star hr x₁ x₂ S_T →
                (S_T.card : ℝ) ≤ (Fintype.card F : ℝ) ^ (-ε_T * (m : ℝ)) * (X.card : ℝ)) →
            ∃ Y : Finset (TruncPoly F m),
              Y ⊆ X ∧
              (1 - (Fintype.card F : ℝ) ^ (-ε₀ * (m : ℝ))) * (X.card : ℝ) ≤ (Y.card : ℝ) ∧
              ∀ θ ∈ Y, ∀ (A' : Finset (TruncPoly F m × TruncPoly F m)),
                A' ⊆ A →
                (Fintype.card F : ℝ) ^ (-ε₀ * (m : ℝ)) * (A.card : ℝ) ≤ (A'.card : ℝ) →
                (Fintype.card F : ℝ) ^ ((σ / 2 + c) * (m : ℝ)) ≤
                  ((A'.image (projDir θ)).card : ℝ) := by
  intro δ_P
  obtain ⟨c₁, c₂, c₃, c₀, hc₁, hc₂, hc₃, hc₀, hthm15⟩ :=
    CharpSumProduct.theorem1_5_subhalf_asymmetric_l2_flattening
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_gt1 : (1 : ℝ) < q := by
    dsimp only [q]
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  have hq_pos : 0 < q := by linarith
  -- De-circularized parameter hierarchy depending ONLY on `(p, F, s_min, σ_max, t_min, ε_T_min)`.
  set t_eff : ℝ := min t_min (3 / 4)
  have ht_eff_pos : 0 < t_eff := lt_min ht_min (by norm_num)
  have ht_eff_lt1 : t_eff < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have ht_eff_le : t_eff ≤ t_min := min_le_left _ _
  set κ_ν : ℝ := min s_min t_eff / 40
  have hκν_pos : 0 < κ_ν := by dsimp only [κ_ν]; exact div_pos (lt_min hs_min ht_eff_pos) (by norm_num)
  have hκν_lt1 : κ_ν < 1 := by
    have h1 : min s_min t_eff ≤ t_eff := min_le_right _ _
    dsimp only [κ_ν]; linarith
  set η_top : ℝ := (2 - σ_max) / 4
  have hη_pos : 0 < η_top := by dsimp only [η_top]; linarith
  have hη_lt1 : η_top < 1 := by dsimp only [η_top]; linarith
  set ε_T_fl : ℝ := ε_T_min / 2
  have hεTfl_pos : 0 < ε_T_fl := by dsimp only [ε_T_fl]; linarith
  obtain ⟨m₁, hm₁⟩ := hthm15 p F κ_ν t_eff η_top ε_T_fl
    hκν_pos hκν_lt1 ht_eff_pos ht_eff_lt1 hη_pos hη_lt1 hεTfl_pos
  set f : ℕ := Module.finrank (ZMod p) F
  set r₀ : ℕ := Nat.ceil (6 / t_eff)
  set r₁ : ℕ := Nat.ceil (3 / t_eff)
  set δ₀ : ℝ := η_top / (16 * (4 * (f : ℝ) * (r₀ : ℝ) + (r₁ : ℝ) + 2 * (f : ℝ)))
  set ε_flat : ℝ :=
    min (c₁ * κ_ν * t_eff * η_top ^ 2 / ((f : ℝ) ^ 2 * (p : ℝ) ^ 3))
      (min (c₂ * t_eff ^ 3 * η_top / (f : ℝ)) (c₃ * ε_T_fl))
  set ε_fl0 : ℝ :=
    c₀ * min (κ_ν * η_top / (p : ℝ) ^ 3) (min (t_eff ^ 2 * δ₀) ε_T_fl)
  have hf_pos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  have hεflat_pos : 0 < ε_flat := by
    dsimp only [ε_flat]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hεfl0_pos : 0 < ε_fl0 := by
    dsimp only [ε_fl0]
    exact mul_pos hc₀ (lt_min (by positivity) (lt_min (by positivity) hεTfl_pos))
  -- Output parameters `(c_star, ε₀, c)` with `δ_P = δ₀ / 2` already fixed above.
  have hδP_eq : δ_P = δ₀ / 2 := by
    change η_top / (32 * (4 * (f : ℝ) * (r₀ : ℝ) + (r₁ : ℝ) + 2 * (f : ℝ))) =
      (η_top / (16 * (4 * (f : ℝ) * (r₀ : ℝ) + (r₁ : ℝ) + 2 * (f : ℝ)))) / 2
    rw [div_div η_top]
    congr 1
    ring
  have hδP_pos : 0 < δ_P := by rw [hδP_eq]; positivity
  set c_star : ℝ :=
    min (δ_P / 16)
      (min (1 / 4) (min (η_top / 4) (min (ε_fl0 / 40) (min (ε_T_min / 8) (ε_flat / 2000)))))
  have hc_star_pos : 0 < c_star := by
    dsimp only [c_star]
    exact lt_min (by positivity) (lt_min (by norm_num) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  have hc_star_le_δP : c_star ≤ δ_P / 16 := min_le_left _ _
  have hc_star_le_quarter : c_star ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hc_star_lt_half : c_star < 1 / 2 := by linarith
  set ε₀ : ℝ :=
    min (κ_ν * η_top / 16)
      (min (t_eff * c_star / 10)
        (min (ε_fl0 / 100) (min (ε_T_min / 32) (ε_flat / 4000))))
  have hε₀_pos : 0 < ε₀ := by
    dsimp only [ε₀]
    exact lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  set c : ℝ := min (η_top / 4) (min (ε_fl0 / 100) (ε_flat / 4000))
  have hc_pos : 0 < c := by
    dsimp only [c]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  -- Component inequalities on `c_star, ε₀, c`.
  have hcs_eta : c_star ≤ η_top / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcs_fl0 : c_star ≤ ε_fl0 / 40 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hcs_eT : c_star ≤ ε_T_min / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hcs_flat : c_star ≤ ε_flat / 2000 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have he0_kn : ε₀ ≤ κ_ν * η_top / 16 := min_le_left _ _
  have he0_cs : ε₀ ≤ t_eff * c_star / 10 := (min_le_right _ _).trans (min_le_left _ _)
  have he0_fl0 : ε₀ ≤ ε_fl0 / 100 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have he0_eT : ε₀ ≤ ε_T_min / 32 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have he0_flat : ε₀ ≤ ε_flat / 4000 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hc_eta : c ≤ η_top / 4 := min_le_left _ _
  have hc_fl0 : c ≤ ε_fl0 / 100 := (min_le_right _ _).trans (min_le_left _ _)
  have hc_flat : c ≤ ε_flat / 4000 := (min_le_right _ _).trans (min_le_right _ _)
  -- Choose threshold `m₀` via `exists_m_poly_le_rpow` for each of the 7 exponential margins.
  obtain ⟨m_c1, hm_c1⟩ :=
    exists_m_poly_le_rpow (q := q) (C := 6) (γ := κ_ν * η_top / 4) 1 hq_gt1 (by norm_num) (by positivity)
  obtain ⟨m_c2, hm_c2⟩ :=
    exists_m_poly_le_rpow (q := q) (C := 9) (γ := κ_ν * η_top / 2) 0 hq_gt1 (by norm_num) (by positivity)
  obtain ⟨m_sep, hm_sep⟩ :=
    exists_m_poly_le_rpow (q := q) (C := 12 * q ^ t_eff) (γ := t_eff * c_star / 2) 0
      hq_gt1 (by positivity) (by positivity)
  obtain ⟨m_fA, hm_fA⟩ :=
    exists_m_poly_le_rpow (q := q) (C := (1024 / 3 : ℝ) * 8 ^ 3) (γ := ε_fl0 / 20) 6
      hq_gt1 (by norm_num) (by positivity)
  obtain ⟨m_fV, hm_fV⟩ :=
    exists_m_poly_le_rpow (q := q) (C := 32) (γ := 3 * ε_fl0 / 8) 2
      hq_gt1 (by norm_num) (by positivity)
  obtain ⟨m_tV, hm_tV⟩ :=
    exists_m_poly_le_rpow (q := q) (C := 32) (γ := ε_T_min / 8) 2
      hq_gt1 (by norm_num) (by positivity)
  obtain ⟨m_con, hm_con⟩ :=
    exists_m_poly_le_rpow (q := q) (C := ((2 : ℝ) ^ 92 / 27 * 16 * (8 : ℝ) ^ 40) ^ 2)
      (γ := 874 * ε_flat / 4000) 164 hq_gt1 (by positivity) (by positivity)
  set m_k0 : ℕ := Nat.ceil (96 / η_top)
  set m₀ : ℕ :=
    max (max (max (2 * m₁) 4) (max m_k0 (max m_c1 m_c2)))
      (max (max m_sep m_fA) (max m_fV (max m_tV m_con)))
  refine ⟨c, ε₀, c_star, m₀, hc_pos, hε₀_pos, hδP_pos, hc_star_pos, hc_star_le_δP, hc_star_lt_half, ?_⟩
  intro s₀ σ t ε_T hs₀_ge hσ_le ht_ge _ht_le hεT_ge m hm A X hA_frost hA_card hX_frost htree
  -- Unpack `m₀ ≤ m`.
  have hm_2m1 : 2 * m₁ ≤ m :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hm
  have hm_4 : 4 ≤ m :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hm
  have hm_k0 : m_k0 ≤ m :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hm)
  have hm_c1' : m_c1 ≤ m :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
      (le_trans (le_max_left _ _) hm)
  have hm_c2' : m_c2 ≤ m :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
      (le_trans (le_max_left _ _) hm)
  have hm_sep' : m_sep ≤ m :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hm)
  have hm_fA' : m_fA ≤ m :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hm)
  have hm_fV' : m_fV ≤ m :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hm)
  have hm_tV' : m_tV ≤ m :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
      (le_trans (le_max_right _ _) hm)
  have hm_con' : m_con ≤ m :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
      (le_trans (le_max_right _ _) hm)
  -- Instantiate `r_star := ⌊c_star * m⌋` and `k₀ := ⌊(η_top / 8) * m'⌋`.
  set r_star : ℕ := Nat.floor (c_star * (m : ℝ))
  have hr_le : (r_star : ℝ) ≤ c_star * (m : ℝ) := Nat.floor_le (by positivity)
  have hr_gt : c_star * (m : ℝ) - 1 < (r_star : ℝ) := by
    have := Nat.lt_floor_add_one (c_star * (m : ℝ))
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_lt_m : r_star < m := by
    have : (r_star : ℝ) < (m : ℝ) := by nlinarith only [hr_le, hc_star_le_quarter, hm_pos]
    exact_mod_cast this
  set m' : ℕ := m - r_star
  have hm'_cast : (m' : ℝ) = (m : ℝ) - (r_star : ℝ) := Nat.cast_sub hr_lt_m.le
  have hm'_ge_half : (m : ℝ) / 2 ≤ (m' : ℝ) := by
    nlinarith only [hm'_cast, hr_le, hc_star_le_quarter, hm_pos]
  have hm'_ge_m1 : m₁ ≤ m' := by
    have : (m₁ : ℝ) ≤ (m' : ℝ) := by
      have h1 : 2 * (m₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_2m1
      linarith only [h1, hm'_ge_half]
    exact_mod_cast this
  set k₀ : ℕ := Nat.floor ((η_top / 8) * (m' : ℝ))
  have hk₀_ge_m : (η_top / 32) * (m : ℝ) ≤ (k₀ : ℝ) := by
    have h1 : (96 / η_top : ℝ) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hm_k0)
    have h2 : (3 : ℝ) ≤ (η_top / 32) * (m : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ η_top / 32)
      have hL : η_top / 32 * (96 / η_top) = 3 := by field_simp [hη_pos.ne']; ring
      linarith only [hmul, hL]
    have h3 : (η_top / 8) * (m' : ℝ) - 1 < (k₀ : ℝ) := by
      have := Nat.lt_floor_add_one ((η_top / 8) * (m' : ℝ))
      linarith only [this]
    nlinarith only [h2, h3, hm'_ge_half, hη_pos]
  have hk₀_ge_2 : 2 ≤ k₀ := by
    have h1 : (96 / η_top : ℝ) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hm_k0)
    have h2 : (3 : ℝ) ≤ (η_top / 32) * (m : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ η_top / 32)
      have hL : η_top / 32 * (96 / η_top) = 3 := by field_simp [hη_pos.ne']; ring
      linarith only [hmul, hL]
    have : (2 : ℝ) ≤ (k₀ : ℝ) := by linarith only [h2, hk₀_ge_m]
    exact_mod_cast this
  have hk₀_le_m' : k₀ ≤ m' := by
    have : (k₀ : ℝ) ≤ (m' : ℝ) :=
      (Nat.floor_le (by positivity)).trans
        (by nlinarith only [hη_lt1, Nat.cast_nonneg (α := ℝ) m'])
    exact_mod_cast this
  have hr1_le_m1 : ((r_star + 1 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
    push_cast; linarith only [Nat.cast_le (α := ℝ).mpr hr_lt_m.le]
  -- Verify all 7 explicit threshold inequalities for `bourgain_projection_core_contradiction`.
  have h_cond1 : 6 * q ^ (2 * ε₀ * (m : ℝ)) * (m : ℝ) ≤ q ^ (12 * κ_ν * (k₀ : ℝ)) := by
    have h1 := hm_c1 m hm_c1'
    have h2 : 6 * (m : ℝ) ≤ q ^ (κ_ν * η_top / 4 * (m : ℝ)) := by
      have : (m : ℝ) ≤ ((m : ℝ) + 1) ^ 1 := by simp
      linarith only [h1, mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 6)]
    have h3 : 6 * (m : ℝ) * q ^ (2 * ε₀ * (m : ℝ)) ≤
        q ^ (κ_ν * η_top / 4 * (m : ℝ)) * q ^ (2 * ε₀ * (m : ℝ)) :=
      mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hq_pos.le _)
    have hexp : κ_ν * η_top / 4 * (m : ℝ) + 2 * ε₀ * (m : ℝ) ≤ 12 * κ_ν * (k₀ : ℝ) := by
      nlinarith only [he0_kn, hk₀_ge_m, hm_pos, hκν_pos]
    calc
      6 * q ^ (2 * ε₀ * (m : ℝ)) * (m : ℝ) = 6 * (m : ℝ) * q ^ (2 * ε₀ * (m : ℝ)) := by ring
      _ ≤ q ^ (κ_ν * η_top / 4 * (m : ℝ)) * q ^ (2 * ε₀ * (m : ℝ)) := h3
      _ = q ^ (κ_ν * η_top / 4 * (m : ℝ) + 2 * ε₀ * (m : ℝ)) := (Real.rpow_add hq_pos _ _).symm
      _ ≤ q ^ (12 * κ_ν * (k₀ : ℝ)) := Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp
  have h_cond2 : 9 * q ^ (ε₀ * (m : ℝ)) < q ^ (18 * κ_ν * (k₀ : ℝ)) := by
    have h1 : (9 : ℝ) < q ^ (κ_ν * η_top / 2 * (m : ℝ)) := by simpa using hm_c2 m hm_c2'
    have h2 := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hq_pos (ε₀ * (m : ℝ)))
    have hexp : κ_ν * η_top / 2 * (m : ℝ) + ε₀ * (m : ℝ) ≤ 18 * κ_ν * (k₀ : ℝ) := by
      nlinarith only [he0_kn, hk₀_ge_m, hm_pos, hκν_pos]
    calc
      9 * q ^ (ε₀ * (m : ℝ))
          < q ^ (κ_ν * η_top / 2 * (m : ℝ)) * q ^ (ε₀ * (m : ℝ)) := h2
      _ = q ^ (κ_ν * η_top / 2 * (m : ℝ) + ε₀ * (m : ℝ)) := (Real.rpow_add hq_pos _ _).symm
      _ ≤ q ^ (18 * κ_ν * (k₀ : ℝ)) := Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp
  have h_sep : 12 * q ^ (5 * ε₀ * (m : ℝ)) ≤ q ^ (t_eff * (r_star : ℝ)) := by
    have h1 : 12 * q ^ t_eff < q ^ (t_eff * c_star / 2 * (m : ℝ)) := by simpa using hm_sep m hm_sep'
    have h2 : (12 : ℝ) < q ^ (t_eff * c_star / 2 * (m : ℝ) - t_eff) := by
      rw [Real.rpow_sub hq_pos, lt_div_iff₀ (Real.rpow_pos_of_pos hq_pos _)]
      exact h1
    have h3 := mul_le_mul_of_nonneg_right h2.le (Real.rpow_nonneg hq_pos.le (5 * ε₀ * (m : ℝ)))
    have hexp : (t_eff * c_star / 2 * (m : ℝ) - t_eff) + 5 * ε₀ * (m : ℝ) ≤
        t_eff * (r_star : ℝ) := by nlinarith only [he0_cs, hr_gt, hm_pos, ht_eff_pos]
    calc
      12 * q ^ (5 * ε₀ * (m : ℝ))
          ≤ q ^ (t_eff * c_star / 2 * (m : ℝ) - t_eff) * q ^ (5 * ε₀ * (m : ℝ)) := h3
      _ = q ^ ((t_eff * c_star / 2 * (m : ℝ) - t_eff) + 5 * ε₀ * (m : ℝ)) :=
            (Real.rpow_add hq_pos _ _).symm
      _ ≤ q ^ (t_eff * (r_star : ℝ)) := Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp
  have h_frost_A : (1024 / 3 : ℝ) * (8 * ((r_star + 1 : ℕ) : ℝ) ^ 2) ^ 3 *
      q ^ ((11 * ε₀ + 4 * c + 12 * c_star) * (m : ℝ)) ≤ q ^ (ε_fl0 * (m' : ℝ)) := by
    have h1 := hm_fA m hm_fA'
    have hpoly : (1024 / 3 : ℝ) * (8 * ((r_star + 1 : ℕ) : ℝ) ^ 2) ^ 3 ≤
        (1024 / 3 : ℝ) * 8 ^ 3 * ((m : ℝ) + 1) ^ 6 := by
      have hp6 : (((r_star + 1 : ℕ) : ℝ) ^ 2) ^ 3 ≤ ((m : ℝ) + 1) ^ 6 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg _) hr1_le_m1 6
        simpa [← pow_mul] using this
      calc
        (1024 / 3 : ℝ) * (8 * ((r_star + 1 : ℕ) : ℝ) ^ 2) ^ 3
            = (1024 / 3 : ℝ) * 8 ^ 3 * (((r_star + 1 : ℕ) : ℝ) ^ 2) ^ 3 := by ring
        _ ≤ (1024 / 3 : ℝ) * 8 ^ 3 * ((m : ℝ) + 1) ^ 6 :=
            mul_le_mul_of_nonneg_left hp6 (by positivity)
    have h2 : (1024 / 3 : ℝ) * (8 * ((r_star + 1 : ℕ) : ℝ) ^ 2) ^ 3 ≤
        q ^ (ε_fl0 / 20 * (m : ℝ)) := hpoly.trans h1.le
    have h3 := mul_le_mul_of_nonneg_right h2
      (Real.rpow_nonneg hq_pos.le ((11 * ε₀ + 4 * c + 12 * c_star) * (m : ℝ)))
    have hexp : ε_fl0 / 20 * (m : ℝ) + (11 * ε₀ + 4 * c + 12 * c_star) * (m : ℝ) ≤
        ε_fl0 * (m' : ℝ) := by nlinarith only [he0_fl0, hc_fl0, hcs_fl0, hm'_ge_half, hm_pos, hεfl0_pos]
    calc
      (1024 / 3 : ℝ) * (8 * ((r_star + 1 : ℕ) : ℝ) ^ 2) ^ 3 *
          q ^ ((11 * ε₀ + 4 * c + 12 * c_star) * (m : ℝ))
          ≤ q ^ (ε_fl0 / 20 * (m : ℝ)) * q ^ ((11 * ε₀ + 4 * c + 12 * c_star) * (m : ℝ)) := h3
      _ = q ^ (ε_fl0 / 20 * (m : ℝ) + (11 * ε₀ + 4 * c + 12 * c_star) * (m : ℝ)) :=
            (Real.rpow_add hq_pos _ _).symm
      _ ≤ q ^ (ε_fl0 * (m' : ℝ)) := Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp
  have h_frost_V : 32 * ((r_star + 1 : ℕ) : ℝ) ^ 2 *
      q ^ ((5 * ε₀ + 3 * c_star) * (m : ℝ)) ≤ q ^ (ε_fl0 * (m' : ℝ)) := by
    have h1 := hm_fV m hm_fV'
    have hpoly : 32 * ((r_star + 1 : ℕ) : ℝ) ^ 2 ≤ 32 * ((m : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hr1_le_m1 2) (by norm_num)
    have h2 : 32 * ((r_star + 1 : ℕ) : ℝ) ^ 2 ≤ q ^ (3 * ε_fl0 / 8 * (m : ℝ)) := hpoly.trans h1.le
    have h3 := mul_le_mul_of_nonneg_right h2
      (Real.rpow_nonneg hq_pos.le ((5 * ε₀ + 3 * c_star) * (m : ℝ)))
    have hexp : 3 * ε_fl0 / 8 * (m : ℝ) + (5 * ε₀ + 3 * c_star) * (m : ℝ) ≤
        ε_fl0 * (m' : ℝ) := by nlinarith only [he0_fl0, hcs_fl0, hm'_ge_half, hm_pos, hεfl0_pos]
    calc
      32 * ((r_star + 1 : ℕ) : ℝ) ^ 2 * q ^ ((5 * ε₀ + 3 * c_star) * (m : ℝ))
          ≤ q ^ (3 * ε_fl0 / 8 * (m : ℝ)) * q ^ ((5 * ε₀ + 3 * c_star) * (m : ℝ)) := h3
      _ = q ^ (3 * ε_fl0 / 8 * (m : ℝ) + (5 * ε₀ + 3 * c_star) * (m : ℝ)) :=
            (Real.rpow_add hq_pos _ _).symm
      _ ≤ q ^ (ε_fl0 * (m' : ℝ)) := Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp
  have h_tree_V : 32 * ((r_star + 1 : ℕ) : ℝ) ^ 2 *
      q ^ ((4 * ε₀ + 2 * c_star - ε_T_min) * (m : ℝ)) ≤ q ^ (-(ε_T_min / 2) * (m : ℝ)) := by
    have h1 := hm_tV m hm_tV'
    have hpoly : 32 * ((r_star + 1 : ℕ) : ℝ) ^ 2 ≤ 32 * ((m : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hr1_le_m1 2) (by norm_num)
    have h2 : 32 * ((r_star + 1 : ℕ) : ℝ) ^ 2 ≤ q ^ (ε_T_min / 8 * (m : ℝ)) := hpoly.trans h1.le
    have h3 := mul_le_mul_of_nonneg_right h2
      (Real.rpow_nonneg hq_pos.le ((4 * ε₀ + 2 * c_star - ε_T_min) * (m : ℝ)))
    have hexp : ε_T_min / 8 * (m : ℝ) + (4 * ε₀ + 2 * c_star - ε_T_min) * (m : ℝ) ≤
        -(ε_T_min / 2) * (m : ℝ) := by nlinarith only [he0_eT, hcs_eT, hm_pos]
    calc
      32 * ((r_star + 1 : ℕ) : ℝ) ^ 2 * q ^ ((4 * ε₀ + 2 * c_star - ε_T_min) * (m : ℝ))
          ≤ q ^ (ε_T_min / 8 * (m : ℝ)) * q ^ ((4 * ε₀ + 2 * c_star - ε_T_min) * (m : ℝ)) := h3
      _ = q ^ (ε_T_min / 8 * (m : ℝ) + (4 * ε₀ + 2 * c_star - ε_T_min) * (m : ℝ)) :=
            (Real.rpow_add hq_pos _ _).symm
      _ ≤ q ^ (-(ε_T_min / 2) * (m : ℝ)) := Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp
  have h_contra : ((2 : ℝ) ^ 92 / 27 * 16 * (8 : ℝ) ^ 40) ^ 2 *
      ((r_star + 1 : ℕ) : ℝ) ^ 164 *
      q ^ ((326 * ε₀ + 160 * c + 320 * c_star) * (m : ℝ)) < q ^ (ε_flat * (m' : ℝ)) := by
    have h1 := hm_con m hm_con'
    have hpoly : ((2 : ℝ) ^ 92 / 27 * 16 * (8 : ℝ) ^ 40) ^ 2 * ((r_star + 1 : ℕ) : ℝ) ^ 164 ≤
        ((2 : ℝ) ^ 92 / 27 * 16 * (8 : ℝ) ^ 40) ^ 2 * ((m : ℝ) + 1) ^ 164 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hr1_le_m1 164) (by positivity)
    have h2 : ((2 : ℝ) ^ 92 / 27 * 16 * (8 : ℝ) ^ 40) ^ 2 * ((r_star + 1 : ℕ) : ℝ) ^ 164 <
        q ^ (874 * ε_flat / 4000 * (m : ℝ)) := lt_of_le_of_lt hpoly h1
    have h3 := mul_lt_mul_of_pos_right h2
      (Real.rpow_pos_of_pos hq_pos ((326 * ε₀ + 160 * c + 320 * c_star) * (m : ℝ)))
    have hexp : 874 * ε_flat / 4000 * (m : ℝ) + (326 * ε₀ + 160 * c + 320 * c_star) * (m : ℝ) ≤
        ε_flat * (m' : ℝ) := by
      nlinarith only [he0_flat, hc_flat, hcs_flat, hm'_ge_half, hm_pos, hεflat_pos]
    calc
      ((2 : ℝ) ^ 92 / 27 * 16 * (8 : ℝ) ^ 40) ^ 2 * ((r_star + 1 : ℕ) : ℝ) ^ 164 *
          q ^ ((326 * ε₀ + 160 * c + 320 * c_star) * (m : ℝ))
          < q ^ (874 * ε_flat / 4000 * (m : ℝ)) *
              q ^ ((326 * ε₀ + 160 * c + 320 * c_star) * (m : ℝ)) := h3
      _ = q ^ (874 * ε_flat / 4000 * (m : ℝ) + (326 * ε₀ + 160 * c + 320 * c_star) * (m : ℝ)) :=
            (Real.rpow_add hq_pos _ _).symm
      _ ≤ q ^ (ε_flat * (m' : ℝ)) := Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp
  have htree_min : ∀ (x₁ x₂ : TruncPoly F m), polyVal (x₂ - x₁) ≤ r_star →
      ∀ (d : ℕ) (E : Subfield F) (γ : Fˣ), isAdmissibleTreeParam d E →
      ∀ (S_T : Finset (TruncPoly F m)), S_T ⊆ X →
        isProjCrossRatioTree d E γ (Nat.ceil (δ_P * (m : ℝ))) r_star hr_lt_m x₁ x₂ S_T →
        (S_T.card : ℝ) ≤ q ^ (-ε_T_min * (m : ℝ)) * (X.card : ℝ) := by
    intro x₁ x₂ hsep d E γ hadm S_T hST_sub hST_tree
    have h1 := htree r_star hr_lt_m hr_le x₁ x₂ hsep d E γ hadm S_T hST_sub hST_tree
    have hq_mono : q ^ (-ε_T * (m : ℝ)) ≤ q ^ (-ε_T_min * (m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by nlinarith only [hεT_ge, hm_pos])
    exact h1.trans (mul_le_mul_of_nonneg_right hq_mono (Nat.cast_nonneg _))
  exact bourgain_projection_core_contradiction hr_lt_m hk₀_ge_2 hk₀_le_m'
    hs_min ht_eff_pos ht_eff_lt1 hη_pos hη_lt1 hδ₀_pos hε_T_min hc_star_pos.le
    hσ_le rfl hr_le hm'_ge_half hδP_eq rfl
    (by linarith only [hc_eta, hcs_eta, hη_pos]) h_cond1 h_cond2 h_sep h_frost_A h_frost_V h_tree_V h_contra
    (isFrostmanFinset2D_mono_s hs₀_ge hA_frost) hA_card
    (isFrostmanFinset_mono_t (ht_eff_le.trans ht_ge) hX_frost) htree_min
    (fun ν σ_u hν0 hν1 hσ0 hσ1 hl2 hνf hσf hσt =>
      hm₁ m' hm'_ge_m1 ε_fl0 hεfl0_pos le_rfl ν σ_u hν0 hν1 hσ0 hσ1 hl2 hνf hσf hσt)

/-- **Compact-Box Uniform Discretized Bourgain Projection Theorem over `𝔽_q[[t]] / (t^m)`**:
Uniform over every compact parameter box `s_min ≤ s₀`, `σ ≤ σ_max < 2`, `t_min ≤ t ≤ 1`,
`ε_T_min ≤ ε_T`: produces uniform positive constants `(c, ε₀, δ_P, c_star, m₀)` such that for
every `m ≥ m₀`, every 2D `(s₀, q^{ε₀ m})`-Frostman set `A` of cardinality `≥ q^{(σ - ε₀) m}`,
and every 1D `(t, q^{ε₀ m})`-Frostman direction set `X` avoiding projective cross-ratio trees at
depth `⌈δ_P m⌉` and shell cutoff `r_* ≤ c_star m`, all directions `θ ∈ Y ⊆ X` outside an
exceptional set of fraction `< q^{-ε₀ m}` satisfy the robust projection lower bound
`|π_θ(A')| ≥ q^{(σ/2 + c) m}` for every subset `A' ⊆ A` with `|A'| ≥ q^{-ε₀ m} |A|`. -/
theorem discretized_bourgain_projection_compact_box
    (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F]
    [CharP F p] [Algebra (ZMod p) F]
    (s_min σ_max t_min ε_T_min : ℝ)
    (hs_min : 0 < s_min) (hσ_ge : s_min ≤ σ_max) (hσ_lt : σ_max < 2)
    (ht_min : 0 < t_min) (ht_le : t_min ≤ 1) (hε_T_min : 0 < ε_T_min) :
    ∃ (c ε₀ δ_P c_star : ℝ) (m₀ : ℕ),
      0 < c ∧ 0 < ε₀ ∧ 0 < δ_P ∧ 0 < c_star ∧ c_star < 1 / 2 ∧
      ∀ (s₀ σ t ε_T : ℝ),
        s_min ≤ s₀ → σ ≤ σ_max → t_min ≤ t → t ≤ 1 → ε_T_min ≤ ε_T →
        ∀ (m : ℕ), m₀ ≤ m →
          ∀ (A : Finset (TruncPoly F m × TruncPoly F m)) (X : Finset (TruncPoly F m)),
            IsFrostmanFinset2D s₀ ((Fintype.card F : ℝ) ^ (ε₀ * (m : ℝ))) A →
            (Fintype.card F : ℝ) ^ ((σ - ε₀) * (m : ℝ)) ≤ (A.card : ℝ) →
            IsFrostmanFinset t ((Fintype.card F : ℝ) ^ (ε₀ * (m : ℝ))) X →
            (∀ (r_star : ℕ) (hr : r_star < m), (r_star : ℝ) ≤ c_star * (m : ℝ) →
              ∀ (x₁ x₂ : TruncPoly F m), polyVal (x₂ - x₁) ≤ r_star →
              ∀ (d : ℕ) (E : Subfield F) (γ : Fˣ), isAdmissibleTreeParam d E →
              ∀ (S_T : Finset (TruncPoly F m)), S_T ⊆ X →
                isProjCrossRatioTree d E γ (Nat.ceil (δ_P * (m : ℝ))) r_star hr x₁ x₂ S_T →
                (S_T.card : ℝ) ≤ (Fintype.card F : ℝ) ^ (-ε_T * (m : ℝ)) * (X.card : ℝ)) →
            ∃ Y : Finset (TruncPoly F m),
              Y ⊆ X ∧
              (1 - (Fintype.card F : ℝ) ^ (-ε₀ * (m : ℝ))) * (X.card : ℝ) ≤ (Y.card : ℝ) ∧
              ∀ θ ∈ Y, ∀ (A' : Finset (TruncPoly F m × TruncPoly F m)),
                A' ⊆ A →
                (Fintype.card F : ℝ) ^ (-ε₀ * (m : ℝ)) * (A.card : ℝ) ≤ (A'.card : ℝ) →
                (Fintype.card F : ℝ) ^ ((σ / 2 + c) * (m : ℝ)) ≤
                  ((A'.image (projDir θ)).card : ℝ) := by
  obtain ⟨c, ε₀, c_star, m₀, hc, hε₀, hδP, hc_star, _, hc_half, hbox⟩ :=
    discretized_bourgain_projection_explicit_deltaP p F s_min σ_max t_min ε_T_min
      hs_min hσ_ge hσ_lt ht_min ht_le hε_T_min
  exact ⟨c, ε₀, bourgainTreeDepth p F σ_max t_min, c_star, m₀,
    hc, hε₀, hδP, hc_star, hc_half, hbox⟩

/-- **Discretized Sub-Half Bourgain Projection Theorem over `𝔽_q[[t]] / (t^m)`**:
Pointwise specialization of `discretized_bourgain_projection_compact_box` to fixed parameters
`0 < s₀ ≤ σ < 2`, `0 < t ≤ 1`, and `0 < ε_T`. -/
theorem discretized_bourgain_projection_subhalf
    (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F]
    [CharP F p] [Algebra (ZMod p) F]
    (s₀ σ t ε_T : ℝ)
    (hs₀ : 0 < s₀) (hσ_ge : s₀ ≤ σ) (hσ_lt : σ < 2)
    (ht : 0 < t) (ht_le : t ≤ 1) (hε_T : 0 < ε_T) :
    ∃ (c ε₀ δ_P c_star : ℝ) (m₀ : ℕ),
      0 < c ∧ 0 < ε₀ ∧ 0 < δ_P ∧ 0 < c_star ∧ c_star < 1 / 2 ∧
      ∀ (m : ℕ), m₀ ≤ m →
        ∀ (A : Finset (TruncPoly F m × TruncPoly F m)) (X : Finset (TruncPoly F m)),
          IsFrostmanFinset2D s₀ ((Fintype.card F : ℝ) ^ (ε₀ * (m : ℝ))) A →
          (Fintype.card F : ℝ) ^ ((σ - ε₀) * (m : ℝ)) ≤ (A.card : ℝ) →
          IsFrostmanFinset t ((Fintype.card F : ℝ) ^ (ε₀ * (m : ℝ))) X →
          (∀ (r_star : ℕ) (hr : r_star < m), (r_star : ℝ) ≤ c_star * (m : ℝ) →
            ∀ (x₁ x₂ : TruncPoly F m), polyVal (x₂ - x₁) ≤ r_star →
            ∀ (d : ℕ) (E : Subfield F) (γ : Fˣ), isAdmissibleTreeParam d E →
            ∀ (S_T : Finset (TruncPoly F m)), S_T ⊆ X →
              isProjCrossRatioTree d E γ (Nat.ceil (δ_P * (m : ℝ))) r_star hr x₁ x₂ S_T →
              (S_T.card : ℝ) ≤ (Fintype.card F : ℝ) ^ (-ε_T * (m : ℝ)) * (X.card : ℝ)) →
          ∃ Y : Finset (TruncPoly F m),
            Y ⊆ X ∧
            (1 - (Fintype.card F : ℝ) ^ (-ε₀ * (m : ℝ))) * (X.card : ℝ) ≤ (Y.card : ℝ) ∧
            ∀ θ ∈ Y, ∀ (A' : Finset (TruncPoly F m × TruncPoly F m)),
              A' ⊆ A →
              (Fintype.card F : ℝ) ^ (-ε₀ * (m : ℝ)) * (A.card : ℝ) ≤ (A'.card : ℝ) →
              (Fintype.card F : ℝ) ^ ((σ / 2 + c) * (m : ℝ)) ≤
                ((A'.image (projDir θ)).card : ℝ) := by
  obtain ⟨c, ε₀, δ_P, c_star, m₀, hc, hε₀, hδ_P, hc_star, hc_half, hbox⟩ :=
    discretized_bourgain_projection_compact_box p F s₀ σ t ε_T hs₀ hσ_ge hσ_lt ht ht_le hε_T
  exact ⟨c, ε₀, δ_P, c_star, m₀, hc, hε₀, hδ_P, hc_star, hc_half,
    fun m hm A X hA hAc hX ht' => hbox s₀ σ t ε_T le_rfl le_rfl le_rfl ht_le le_rfl m hm A X hA hAc hX ht'⟩

end DiscretizedBourgainProjection

end CharpProjections
