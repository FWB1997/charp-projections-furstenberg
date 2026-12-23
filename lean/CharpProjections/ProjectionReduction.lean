module

public import CharpProjections.LocalSimilitudePruning
public import CharpProjections.BabyProjection
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-!
# Projection Reduction Infrastructure on `TruncPoly F m`

This module provides the four self-contained combinatorial and algebraic reduction blocks
supporting the Bourgain projection theorem over `𝔽_q[[t]] / (t^m)`:

1. **Section 1 — Graph BSG, Ruzsa–Petridis, and Injective Sumset Upper Bound**:
   - `graph_bsg_dense_sumset`: Sudakov–Szemerédi–Vu / Gowers 3-path graph BSG lemma with explicit
     constants (`|A'| ≥ (3 δ / 16) |A₁|`, `|B'| ≥ (δ / 4) |B₁|`,
     `|H'| ≥ (δ / 4) |A'| |B₁|`, `(δ^5 / 2^14) |A₁| |B₁| |A' + B'| ≤ |S_H|^3`).
   - `ruzsa_diff_self_le`, `ruzsa_petridis_diff_le`, and `ruzsa_petridis_diff_product_bound`:
     `|A - A| |B - A| |A| |B|^2 ≤ |A + B|^5`.
   - `injective_sumset_le_diff_mul_restricted` (and unit version):
     `|A + v • A| |H'| ≤ |A - A| |B - A| |H'.image (p ↦ p.1 + v * p.2)|`.

2. **Section 2 — 2D Frostman Finsets & Non-Concentration Pre-Filtering**:
   - `truncMap2D`, `IsFrostmanFinset2D`, `projDir`.
   - `proj_strip_inter_in_ball`: transverse strip intersection lies in a single `(k - j)`-ball.
   - `exists_separated_subset_of_frostman`: extraction of a `j`-separated subset.
   - `bad_concentration_directions_small`: de-circularized Step 1 pre-filtering bound via
     pigeonhole and truncated inclusion–exclusion.

3. **Section 3 — Fixed-Shell Möbius Bi-Lipschitz, Frostman Inheritance & Cross-Ratio Trees**:
   - `mobiusUnit_sub_val_bounds`: sharp `polyVal (x - y) ≥ k - r_*` bound on fixed valuation pairs.
   - `mobius_shell_frostman_and_tree`: fiber bound `|S| ≤ q^{2 r_*} |V|`, Frostman inheritance
     on `V ⊆ (TruncPoly F (m - r_*))ˣ`, and pullback of quotient twisted trees to projective
     cross-ratio trees.

4. **Section 4 — Coordinate-Change Algebraic Identity in `TruncPoly F (m - r_*)`**:
   - `coordChange`, `coordChange_fiber_le`, `coordChange_card_le`.
   - `coordChange_proj_identity`, `coordChange_proj_image_card_le`, and `tPow_mul_unit_eq_tMul`.
-/

@[expose] public section

open scoped BigOperators Pointwise
open Finset CharpSumProduct

namespace CharpProjections

/-! ## Section 1: Graph BSG, Ruzsa–Petridis, and Injective Sumset Upper Bound -/

section GraphBSGAndRuzsa

/-- Step 1–4 of Graph BSG: extract `U ⊆ A₁`, `A' ⊆ U`, and `B' ⊆ B₁` with density and
bounded bad-codegree properties. -/
private lemma bsg_extract_good_subsets {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A₁ B₁ : Finset G} {H : Finset (G × G)}
    (hH_sub : H ⊆ A₁ ×ˢ B₁)
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hA₁ : A₁.Nonempty) (hB₁ : B₁.Nonempty)
    (hH : δ * (A₁.card : ℝ) * (B₁.card : ℝ) ≤ (H.card : ℝ)) :
    ∃ U A' B' : Finset G,
      A' ⊆ U ∧ A' ⊆ A₁ ∧ B' ⊆ B₁ ∧ A'.Nonempty ∧ B'.Nonempty ∧
      (δ / 4) * (A₁.card : ℝ) ≤ (U.card : ℝ) ∧
      (3 / 4) * (U.card : ℝ) ≤ (A'.card : ℝ) ∧
      (3 * δ / 16) * (A₁.card : ℝ) ≤ (A'.card : ℝ) ∧
      (δ / 4) * (B₁.card : ℝ) ≤ (B'.card : ℝ) ∧
      (δ / 4) * (A'.card : ℝ) * (B₁.card : ℝ) ≤
        ((H.filter (fun p => p.1 ∈ A' ∧ p.2 ∈ B')).card : ℝ) ∧
      (∀ a ∈ A',
        ((U.filter (fun a' =>
          ((B₁.filter (fun b => (a, b) ∈ H ∧ (a', b) ∈ H)).card : ℝ) <
            (δ ^ 3 / 512) * (B₁.card : ℝ))).card : ℝ) ≤ (δ / 16) * (U.card : ℝ)) ∧
      (∀ b ∈ B',
        (δ / 4) * (A'.card : ℝ) ≤ ((A'.filter (fun a => (a, b) ∈ H)).card : ℝ)) := by
  classical
  have hA₁_pos : (0 : ℝ) < (A₁.card : ℝ) := Nat.cast_pos.mpr hA₁.card_pos
  have hB₁_pos : (0 : ℝ) < (B₁.card : ℝ) := Nat.cast_pos.mpr hB₁.card_pos
  let degA : G → ℕ := fun a => (B₁.filter (fun b => (a, b) ∈ H)).card
  let A₀ : Finset G := A₁.filter (fun a => (δ / 2) * (B₁.card : ℝ) ≤ (degA a : ℝ))
  have hH_card_sum : H.card = ∑ a ∈ A₁, degA a := by
    have hEq : H = (A₁ ×ˢ B₁).filter (fun p => p ∈ H) := by
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun hp => ⟨hH_sub hp, hp⟩, fun h => h.2⟩
    conv_lhs => rw [hEq]
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [degA]
    rw [Finset.card_filter]
  have hsum_A₀ : (δ / 2) * (A₁.card : ℝ) * (B₁.card : ℝ) ≤ ∑ a ∈ A₀, (degA a : ℝ) := by
    have hsplit : ∑ a ∈ A₁, (degA a : ℝ) =
        ∑ a ∈ A₀, (degA a : ℝ) + ∑ a ∈ A₁ \ A₀, (degA a : ℝ) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hlow : ∑ a ∈ A₁ \ A₀, (degA a : ℝ) ≤ (δ / 2) * (A₁.card : ℝ) * (B₁.card : ℝ) := by
      calc
        ∑ a ∈ A₁ \ A₀, (degA a : ℝ)
            ≤ ∑ _a ∈ A₁ \ A₀, (δ / 2) * (B₁.card : ℝ) := by
              refine Finset.sum_le_sum fun a ha => ?_
              have ha1 : a ∈ A₁ := (Finset.mem_sdiff.mp ha).1
              have ha0 : a ∉ A₀ := (Finset.mem_sdiff.mp ha).2
              have hnot : ¬ (δ / 2) * (B₁.card : ℝ) ≤ (degA a : ℝ) := fun hle =>
                ha0 (Finset.mem_filter.mpr ⟨ha1, hle⟩)
              exact (lt_of_not_ge hnot).le
        _ = ((A₁ \ A₀).card : ℝ) * ((δ / 2) * (B₁.card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (A₁.card : ℝ) * ((δ / 2) * (B₁.card : ℝ)) := by
              have hsub : ((A₁ \ A₀).card : ℝ) ≤ (A₁.card : ℝ) :=
                Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
              exact mul_le_mul_of_nonneg_right hsub (by positivity)
        _ = (δ / 2) * (A₁.card : ℝ) * (B₁.card : ℝ) := by ring
    have hH_real : (H.card : ℝ) = ∑ a ∈ A₁, (degA a : ℝ) := by exact_mod_cast hH_card_sum
    linarith only [hH, hH_real, hsplit, hlow]
  let codeg : G → G → ℕ := fun a a' =>
    (B₁.filter (fun b => (a, b) ∈ H ∧ (a', b) ∈ H)).card
  let bad : G → G → Prop := fun a a' =>
    (codeg a a' : ℝ) < (δ ^ 3 / 512) * (B₁.card : ℝ)
  let U_of : G → Finset G := fun b => A₀.filter (fun a => (a, b) ∈ H)
  let badPairs : Finset G → Finset (G × G) := fun U =>
    (U ×ˢ U).filter (fun p => bad p.1 p.2)
  have hsum_U : ∑ b ∈ B₁, (U_of b).card = ∑ a ∈ A₀, degA a := by
    simp only [U_of, degA, Finset.card_filter]
    exact Finset.sum_comm
  have hsum_U_sq : (δ ^ 2 / 4) * (A₁.card : ℝ) ^ 2 * (B₁.card : ℝ) ≤
      ∑ b ∈ B₁, ((U_of b).card : ℝ) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq B₁ (fun _ => (1 : ℝ)) (fun b => ((U_of b).card : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsum_real : (δ / 2) * (A₁.card : ℝ) * (B₁.card : ℝ) ≤
        ∑ b ∈ B₁, ((U_of b).card : ℝ) := by
      have hEq : ∑ b ∈ B₁, ((U_of b).card : ℝ) = ∑ a ∈ A₀, (degA a : ℝ) := by
        exact_mod_cast hsum_U
      linarith only [hsum_A₀, hEq]
    have hsq : ((δ / 2) * (A₁.card : ℝ) * (B₁.card : ℝ)) ^ 2 ≤
        (B₁.card : ℝ) * ∑ b ∈ B₁, ((U_of b).card : ℝ) ^ 2 := by
      have hnn : 0 ≤ (δ / 2) * (A₁.card : ℝ) * (B₁.card : ℝ) := by positivity
      calc
        ((δ / 2) * (A₁.card : ℝ) * (B₁.card : ℝ)) ^ 2
            ≤ (∑ b ∈ B₁, ((U_of b).card : ℝ)) ^ 2 :=
              pow_le_pow_left₀ hnn hsum_real 2
        _ ≤ (B₁.card : ℝ) * ∑ b ∈ B₁, ((U_of b).card : ℝ) ^ 2 := hcs
    have hrew : ((δ / 2) * (A₁.card : ℝ) * (B₁.card : ℝ)) ^ 2 =
        ((δ ^ 2 / 4) * (A₁.card : ℝ) ^ 2 * (B₁.card : ℝ)) * (B₁.card : ℝ) := by ring
    rw [hrew, mul_comm (B₁.card : ℝ)] at hsq
    exact le_of_mul_le_mul_right hsq hB₁_pos
  have hsum_bad : ∑ b ∈ B₁, ((badPairs (U_of b)).card : ℝ) ≤
      (δ ^ 3 / 512) * (A₁.card : ℝ) ^ 2 * (B₁.card : ℝ) := by
    have hswap : ∑ b ∈ B₁, (badPairs (U_of b)).card =
        ∑ p ∈ badPairs A₀, codeg p.1 p.2 := by
      have h1 : ∀ b ∈ B₁, (badPairs (U_of b)).card =
          ∑ p ∈ badPairs A₀, if (p.1, b) ∈ H ∧ (p.2, b) ∈ H then 1 else 0 := by
        intro b _
        have hEq : badPairs (U_of b) =
            (badPairs A₀).filter (fun p => (p.1, b) ∈ H ∧ (p.2, b) ∈ H) := by
          ext ⟨a, a'⟩
          simp only [badPairs, U_of, Finset.mem_filter, Finset.mem_product]
          tauto
        rw [hEq, Finset.card_filter]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [codeg]
      rw [Finset.card_filter]
    have hswap_real : ∑ b ∈ B₁, ((badPairs (U_of b)).card : ℝ) =
        ∑ p ∈ badPairs A₀, (codeg p.1 p.2 : ℝ) := by exact_mod_cast hswap
    rw [hswap_real]
    have hA₀_le : (A₀.card : ℝ) ≤ (A₁.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    have hbp_le : ((badPairs A₀).card : ℝ) ≤ (A₁.card : ℝ) ^ 2 := by
      have h1 : (badPairs A₀).card ≤ (A₀ ×ˢ A₀).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_product] at h1
      have h1r : ((badPairs A₀).card : ℝ) ≤ (A₀.card : ℝ) * (A₀.card : ℝ) := by exact_mod_cast h1
      calc
        ((badPairs A₀).card : ℝ) ≤ (A₀.card : ℝ) * (A₀.card : ℝ) := h1r
        _ ≤ (A₁.card : ℝ) * (A₁.card : ℝ) :=
              mul_le_mul hA₀_le hA₀_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ = (A₁.card : ℝ) ^ 2 := by ring
    calc
      ∑ p ∈ badPairs A₀, (codeg p.1 p.2 : ℝ)
          ≤ ∑ _p ∈ badPairs A₀, (δ ^ 3 / 512) * (B₁.card : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            exact (Finset.mem_filter.mp hp).2.le
      _ = ((badPairs A₀).card : ℝ) * ((δ ^ 3 / 512) * (B₁.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A₁.card : ℝ) ^ 2 * ((δ ^ 3 / 512) * (B₁.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hbp_le (by positivity)
      _ = (δ ^ 3 / 512) * (A₁.card : ℝ) ^ 2 * (B₁.card : ℝ) := by ring
  let score : G → ℝ := fun b =>
    ((U_of b).card : ℝ) ^ 2 - (64 / δ) * ((badPairs (U_of b)).card : ℝ)
  have hsum_score : (δ ^ 2 / 8) * (A₁.card : ℝ) ^ 2 * (B₁.card : ℝ) ≤ ∑ b ∈ B₁, score b := by
    have hlin : ∑ b ∈ B₁, score b =
        (∑ b ∈ B₁, ((U_of b).card : ℝ) ^ 2) -
          (64 / δ) * ∑ b ∈ B₁, ((badPairs (U_of b)).card : ℝ) := by
      simp only [score, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hbad_mul : (64 / δ) * ∑ b ∈ B₁, ((badPairs (U_of b)).card : ℝ) ≤
        (δ ^ 2 / 8) * (A₁.card : ℝ) ^ 2 * (B₁.card : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hsum_bad (by positivity : 0 ≤ 64 / δ)
      have hrew : (64 / δ) * ((δ ^ 3 / 512) * (A₁.card : ℝ) ^ 2 * (B₁.card : ℝ)) =
          (δ ^ 2 / 8) * (A₁.card : ℝ) ^ 2 * (B₁.card : ℝ) := by
        field_simp [hδ_pos.ne']
        ring
      linarith only [h1, hrew]
    linarith only [hlin, hsum_U_sq, hbad_mul]
  obtain ⟨b₀, _, hb₀_max⟩ := Finset.exists_max_image B₁ score hB₁
  have hscore_b₀ : (δ ^ 2 / 8) * (A₁.card : ℝ) ^ 2 ≤ score b₀ := by
    have hsum_le : ∑ b ∈ B₁, score b ≤ (B₁.card : ℝ) * score b₀ := by
      calc
        ∑ b ∈ B₁, score b ≤ ∑ _b ∈ B₁, score b₀ := Finset.sum_le_sum fun b hb => hb₀_max b hb
        _ = (B₁.card : ℝ) * score b₀ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hmul : ((δ ^ 2 / 8) * (A₁.card : ℝ) ^ 2) * (B₁.card : ℝ) ≤ score b₀ * (B₁.card : ℝ) := by
      linarith only [hsum_score, hsum_le]
    exact le_of_mul_le_mul_right hmul hB₁_pos
  set U : Finset G := U_of b₀
  have hU_sq : (δ ^ 2 / 8) * (A₁.card : ℝ) ^ 2 ≤ (U.card : ℝ) ^ 2 := by
    have hnn : 0 ≤ (64 / δ) * ((badPairs U).card : ℝ) := by positivity
    dsimp only [score] at hscore_b₀
    linarith only [hscore_b₀, hnn]
  have hU_ge : (δ / 4) * (A₁.card : ℝ) ≤ (U.card : ℝ) := by
    have hsq : ((δ / 4) * (A₁.card : ℝ)) ^ 2 ≤ (U.card : ℝ) ^ 2 := by
      have h1 : ((δ / 4) * (A₁.card : ℝ)) ^ 2 = (δ ^ 2 / 16) * (A₁.card : ℝ) ^ 2 := by ring
      have h2 : (δ ^ 2 / 16) * (A₁.card : ℝ) ^ 2 ≤ (δ ^ 2 / 8) * (A₁.card : ℝ) ^ 2 := by
        nlinarith [sq_nonneg δ, sq_nonneg (A₁.card : ℝ)]
      linarith only [h1, h2, hU_sq]
    nlinarith [Nat.cast_nonneg (α := ℝ) U.card, hδ_pos, hA₁_pos]
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := lt_of_lt_of_le (by positivity) hU_ge
  have hbad_U : ((badPairs U).card : ℝ) ≤ (δ / 64) * (U.card : ℝ) ^ 2 := by
    have hpos_sc : 0 ≤ score b₀ := le_trans (by positivity) hscore_b₀
    dsimp only [score] at hpos_sc
    have hmul : (64 / δ) * ((badPairs U).card : ℝ) ≤ (U.card : ℝ) ^ 2 := by linarith only [hpos_sc]
    have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ δ / 64)
    have hL : (δ / 64) * ((64 / δ) * ((badPairs U).card : ℝ)) = ((badPairs U).card : ℝ) := by
      field_simp [hδ_pos.ne']
    linarith only [hmul2, hL]
  let A' : Finset G := U.filter (fun a =>
    ((U.filter (fun a' => bad a a')).card : ℝ) ≤ (δ / 16) * (U.card : ℝ))
  have hA'_sub_U : A' ⊆ U := Finset.filter_subset _ _
  have hU_sub_A₀ : U ⊆ A₀ := Finset.filter_subset _ _
  have hA₀_sub_A₁ : A₀ ⊆ A₁ := Finset.filter_subset _ _
  have hA'_sub_A₁ : A' ⊆ A₁ := hA'_sub_U.trans (hU_sub_A₀.trans hA₀_sub_A₁)
  have hA'_ge_U : (3 / 4) * (U.card : ℝ) ≤ (A'.card : ℝ) := by
    have hsum_bp : ∑ a ∈ U, ((U.filter (fun a' => bad a a')).card : ℝ) =
        ((badPairs U).card : ℝ) := by
      have hnat : ∑ a ∈ U, (U.filter (fun a' => bad a a')).card = (badPairs U).card := by
        simp only [badPairs, Finset.card_filter, Finset.sum_product]
      exact_mod_cast hnat
    have hdiff_mul : ((U \ A').card : ℝ) * ((δ / 16) * (U.card : ℝ)) ≤ ((badPairs U).card : ℝ) := by
      calc
        ((U \ A').card : ℝ) * ((δ / 16) * (U.card : ℝ))
            = ∑ _a ∈ U \ A', (δ / 16) * (U.card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ U \ A', ((U.filter (fun a' => bad a a')).card : ℝ) := by
              refine Finset.sum_le_sum fun a ha => ?_
              have haU : a ∈ U := (Finset.mem_sdiff.mp ha).1
              have haA' : a ∉ A' := (Finset.mem_sdiff.mp ha).2
              have hnot : ¬ ((U.filter (fun a' => bad a a')).card : ℝ) ≤
                  (δ / 16) * (U.card : ℝ) := fun hle =>
                haA' (Finset.mem_filter.mpr ⟨haU, hle⟩)
              exact (lt_of_not_ge hnot).le
        _ ≤ ∑ a ∈ U, ((U.filter (fun a' => bad a a')).card : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ =>
                Nat.cast_nonneg _
        _ = ((badPairs U).card : ℝ) := hsum_bp
    have hdiff_le : ((U \ A').card : ℝ) ≤ (1 / 4) * (U.card : ℝ) := by
      have h1 : ((U \ A').card : ℝ) * ((δ / 16) * (U.card : ℝ)) ≤
          ((1 / 4) * (U.card : ℝ)) * ((δ / 16) * (U.card : ℝ)) := by
        have hrew : ((1 / 4) * (U.card : ℝ)) * ((δ / 16) * (U.card : ℝ)) =
            (δ / 64) * (U.card : ℝ) ^ 2 := by ring
        linarith only [hdiff_mul, hbad_U, hrew]
      exact le_of_mul_le_mul_right h1 (by positivity)
    have hcard_sdiff : ((U \ A').card : ℝ) = (U.card : ℝ) - (A'.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hA'_sub_U, Nat.cast_sub (Finset.card_le_card hA'_sub_U)]
    linarith only [hdiff_le, hcard_sdiff]
  have hA'_ge_A₁ : (3 * δ / 16) * (A₁.card : ℝ) ≤ (A'.card : ℝ) := by
    calc
      (3 * δ / 16) * (A₁.card : ℝ) = (3 / 4) * ((δ / 4) * (A₁.card : ℝ)) := by ring
      _ ≤ (3 / 4) * (U.card : ℝ) := mul_le_mul_of_nonneg_left hU_ge (by norm_num)
      _ ≤ (A'.card : ℝ) := hA'_ge_U
  have hA'_pos : (0 : ℝ) < (A'.card : ℝ) := lt_of_lt_of_le (by positivity) hA'_ge_A₁
  have hA'_ne : A'.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hA'_pos)
  let degA' : G → ℕ := fun b => (A'.filter (fun a => (a, b) ∈ H)).card
  let B' : Finset G := B₁.filter (fun b => (δ / 4) * (A'.card : ℝ) ≤ (degA' b : ℝ))
  have hB'_sub_B₁ : B' ⊆ B₁ := Finset.filter_subset _ _
  have hsum_degA' : (δ / 2) * (A'.card : ℝ) * (B₁.card : ℝ) ≤ ∑ b ∈ B₁, (degA' b : ℝ) := by
    have hswap : ∑ b ∈ B₁, degA' b = ∑ a ∈ A', degA a := by
      simp only [degA', degA, Finset.card_filter]
      exact Finset.sum_comm
    have hswap_real : ∑ b ∈ B₁, (degA' b : ℝ) = ∑ a ∈ A', (degA a : ℝ) := by
      exact_mod_cast hswap
    rw [hswap_real]
    calc
      (δ / 2) * (A'.card : ℝ) * (B₁.card : ℝ)
          = ∑ _a ∈ A', (δ / 2) * (B₁.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ a ∈ A', (degA a : ℝ) := by
            refine Finset.sum_le_sum fun a ha => ?_
            exact (Finset.mem_filter.mp (hU_sub_A₀ (hA'_sub_U ha))).2
  have hH'_eq : (H.filter (fun p => p.1 ∈ A' ∧ p.2 ∈ B')).card = ∑ b ∈ B', degA' b := by
    have hEq : H.filter (fun p => p.1 ∈ A' ∧ p.2 ∈ B') =
        (A' ×ˢ B').filter (fun p => p ∈ H) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product]
      tauto
    rw [hEq, Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [degA']
    rw [Finset.card_filter]
  have hH'_ge : (δ / 4) * (A'.card : ℝ) * (B₁.card : ℝ) ≤
      ((H.filter (fun p => p.1 ∈ A' ∧ p.2 ∈ B')).card : ℝ) := by
    have hsplit : ∑ b ∈ B₁, (degA' b : ℝ) =
        ∑ b ∈ B', (degA' b : ℝ) + ∑ b ∈ B₁ \ B', (degA' b : ℝ) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset hB'_sub_B₁]
    have hlow : ∑ b ∈ B₁ \ B', (degA' b : ℝ) ≤ (δ / 4) * (A'.card : ℝ) * (B₁.card : ℝ) := by
      calc
        ∑ b ∈ B₁ \ B', (degA' b : ℝ)
            ≤ ∑ _b ∈ B₁ \ B', (δ / 4) * (A'.card : ℝ) := by
              refine Finset.sum_le_sum fun b hb => ?_
              have hb1 : b ∈ B₁ := (Finset.mem_sdiff.mp hb).1
              have hb' : b ∉ B' := (Finset.mem_sdiff.mp hb).2
              have hnot : ¬ (δ / 4) * (A'.card : ℝ) ≤ (degA' b : ℝ) := fun hle =>
                hb' (Finset.mem_filter.mpr ⟨hb1, hle⟩)
              exact (lt_of_not_ge hnot).le
        _ = ((B₁ \ B').card : ℝ) * ((δ / 4) * (A'.card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (B₁.card : ℝ) * ((δ / 4) * (A'.card : ℝ)) := by
              have hsub : ((B₁ \ B').card : ℝ) ≤ (B₁.card : ℝ) :=
                Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
              exact mul_le_mul_of_nonneg_right hsub (by positivity)
        _ = (δ / 4) * (A'.card : ℝ) * (B₁.card : ℝ) := by ring
    have hH'_real : ((H.filter (fun p => p.1 ∈ A' ∧ p.2 ∈ B')).card : ℝ) =
        ∑ b ∈ B', (degA' b : ℝ) := by exact_mod_cast hH'_eq
    linarith only [hsum_degA', hsplit, hlow, hH'_real]
  have hB'_ge : (δ / 4) * (B₁.card : ℝ) ≤ (B'.card : ℝ) := by
    have hup : ∑ b ∈ B', (degA' b : ℝ) ≤ (B'.card : ℝ) * (A'.card : ℝ) := by
      calc
        ∑ b ∈ B', (degA' b : ℝ)
            ≤ ∑ _b ∈ B', (A'.card : ℝ) := by
              refine Finset.sum_le_sum fun b _ => ?_
              exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
        _ = (B'.card : ℝ) * (A'.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hH'_real : ((H.filter (fun p => p.1 ∈ A' ∧ p.2 ∈ B')).card : ℝ) =
        ∑ b ∈ B', (degA' b : ℝ) := by exact_mod_cast hH'_eq
    have hmul : ((δ / 4) * (B₁.card : ℝ)) * (A'.card : ℝ) ≤ (B'.card : ℝ) * (A'.card : ℝ) := by
      linarith only [hH'_ge, hH'_real, hup]
    exact le_of_mul_le_mul_right hmul hA'_pos
  have hB'_pos : (0 : ℝ) < (B'.card : ℝ) := lt_of_lt_of_le (by positivity) hB'_ge
  have hB'_ne : B'.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hB'_pos)
  exact ⟨U, A', B', hA'_sub_U, hA'_sub_A₁, hB'_sub_B₁, hA'_ne, hB'_ne,
    hU_ge, hA'_ge_U, hA'_ge_A₁, hB'_ge, hH'_ge,
    fun a ha => (Finset.mem_filter.mp ha).2,
    fun b hb => (Finset.mem_filter.mp hb).2⟩

/-- Step 5 of Graph BSG: 3-path injection from `A' + B'` into `S_H × S_H × S_H`. -/
private lemma bsg_three_path_bound {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A₁ B₁ U A' B' : Finset G} {H : Finset (G × G)}
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hA'_sub_U : A' ⊆ U)
    (hU_ge : (δ / 4) * (A₁.card : ℝ) ≤ (U.card : ℝ))
    (hA'_ge_U : (3 / 4) * (U.card : ℝ) ≤ (A'.card : ℝ))
    (hA'_bad : ∀ a ∈ A',
      ((U.filter (fun a' =>
        ((B₁.filter (fun b => (a, b) ∈ H ∧ (a', b) ∈ H)).card : ℝ) <
          (δ ^ 3 / 512) * (B₁.card : ℝ))).card : ℝ) ≤ (δ / 16) * (U.card : ℝ))
    (hB'_deg : ∀ b ∈ B',
      (δ / 4) * (A'.card : ℝ) ≤ ((A'.filter (fun a => (a, b) ∈ H)).card : ℝ)) :
    (δ ^ 5 / 2 ^ 14) * (A₁.card : ℝ) * (B₁.card : ℝ) * ((A' + B').card : ℝ) ≤
      ((H.image (fun p => p.1 + p.2)).card : ℝ) ^ 3 := by
  classical
  set S_H : Finset G := H.image (fun p => p.1 + p.2)
  let codeg : G → G → ℕ := fun a a' =>
    (B₁.filter (fun b => (a, b) ∈ H ∧ (a', b) ∈ H)).card
  let bad : G → G → Prop := fun a a' =>
    (codeg a a' : ℝ) < (δ ^ 3 / 512) * (B₁.card : ℝ)
  have hsum_rep : ∀ x ∈ A' + B', ∃ p : G × G, p.1 ∈ A' ∧ p.2 ∈ B' ∧ p.1 + p.2 = x := by
    intro x hx
    rcases Finset.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
    exact ⟨(a, b), ha, hb, rfl⟩
  let rep : G → G × G := fun x =>
    if hx : x ∈ A' + B' then Classical.choose (hsum_rep x hx) else (0, 0)
  have hrep_spec : ∀ x ∈ A' + B',
      (rep x).1 ∈ A' ∧ (rep x).2 ∈ B' ∧ (rep x).1 + (rep x).2 = x := by
    intro x hx
    simp only [rep, hx, ↓reduceDIte]
    exact Classical.choose_spec (hsum_rep x hx)
  let paths : G → Finset (G × G) := fun x =>
    (A' ×ˢ B₁).filter (fun q =>
      ((rep x).1, q.2) ∈ H ∧ (q.1, q.2) ∈ H ∧ (q.1, (rep x).2) ∈ H)
  have hpaths_ge : ∀ x ∈ A' + B',
      (δ ^ 5 / 2 ^ 14) * (A₁.card : ℝ) * (B₁.card : ℝ) ≤ ((paths x).card : ℝ) := by
    intro x hx
    obtain ⟨ha_mem, hb_mem, _⟩ := hrep_spec x hx
    set a := (rep x).1
    set b := (rep x).2
    let goodA₁ : Finset G :=
      A'.filter (fun a₁ => (a₁, b) ∈ H ∧ ¬ bad a a₁)
    have hgood_ge : (δ / 8) * (U.card : ℝ) ≤ (goodA₁.card : ℝ) := by
      have hnb_ge : (3 * δ / 16) * (U.card : ℝ) ≤ ((A'.filter (fun a₁ => (a₁, b) ∈ H)).card : ℝ) := by
        have hb_deg := hB'_deg b hb_mem
        calc
          (3 * δ / 16) * (U.card : ℝ) = (δ / 4) * ((3 / 4) * (U.card : ℝ)) := by ring
          _ ≤ (δ / 4) * (A'.card : ℝ) :=
                mul_le_mul_of_nonneg_left hA'_ge_U (div_nonneg hδ_pos.le (by norm_num))
          _ ≤ ((A'.filter (fun a₁ => (a₁, b) ∈ H)).card : ℝ) := hb_deg
      have hbad_a : ((U.filter (fun a₁ => bad a a₁)).card : ℝ) ≤ (δ / 16) * (U.card : ℝ) :=
        hA'_bad a ha_mem
      have hsub_union : A'.filter (fun a₁ => (a₁, b) ∈ H) ⊆
          goodA₁ ∪ U.filter (fun a₁ => bad a a₁) := by
        intro a₁ ha₁
        rcases Finset.mem_filter.mp ha₁ with ⟨ha₁A', hab⟩
        by_cases hbad_aa₁ : bad a a₁
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA'_sub_U ha₁A', hbad_aa₁⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha₁A', hab, hbad_aa₁⟩)
      have hcard_le : ((A'.filter (fun a₁ => (a₁, b) ∈ H)).card : ℝ) ≤
          (goodA₁.card : ℝ) + ((U.filter (fun a₁ => bad a a₁)).card : ℝ) := by
        have hnat := (Finset.card_le_card hsub_union).trans (Finset.card_union_le _ _)
        exact_mod_cast hnat
      linarith only [hnb_ge, hbad_a, hcard_le]
    have hpaths_sum : ∑ a₁ ∈ goodA₁, codeg a a₁ ≤ (paths x).card := by
      have hsub : (goodA₁.sigma (fun a₁ => B₁.filter (fun b₁ => (a, b₁) ∈ H ∧ (a₁, b₁) ∈ H))).card ≤
          (paths x).card := by
        refine Finset.card_le_card_of_injOn (fun p => (p.1, p.2)) ?_ ?_
        · intro p hp
          rw [Finset.mem_coe, Finset.mem_sigma] at hp
          rcases hp with ⟨hp1, hp2⟩
          rcases Finset.mem_filter.mp hp1 with ⟨ha₁A', ha₁b, _⟩
          rcases Finset.mem_filter.mp hp2 with ⟨hb₁B₁, hab₁, ha₁b₁⟩
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨ha₁A', hb₁B₁⟩, hab₁, ha₁b₁, ha₁b⟩)
        · intro p₁ _ p₂ _ heq
          rcases p₁ with ⟨a₁, b₁⟩
          rcases p₂ with ⟨a₂, b₂⟩
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          rfl
      rw [Finset.card_sigma] at hsub
      exact hsub
    have hpaths_real : ∑ a₁ ∈ goodA₁, (codeg a a₁ : ℝ) ≤ ((paths x).card : ℝ) := by
      exact_mod_cast hpaths_sum
    have hgood_sum : (goodA₁.card : ℝ) * ((δ ^ 3 / 512) * (B₁.card : ℝ)) ≤
        ∑ a₁ ∈ goodA₁, (codeg a a₁ : ℝ) := by
      calc
        (goodA₁.card : ℝ) * ((δ ^ 3 / 512) * (B₁.card : ℝ))
            = ∑ _a₁ ∈ goodA₁, (δ ^ 3 / 512) * (B₁.card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a₁ ∈ goodA₁, (codeg a a₁ : ℝ) := by
              refine Finset.sum_le_sum fun a₁ ha₁ => ?_
              exact not_lt.mp (Finset.mem_filter.mp ha₁).2.2
    have hconst_nn : 0 ≤ (δ ^ 3 / 512) * (B₁.card : ℝ) :=
      mul_nonneg (div_nonneg (pow_nonneg hδ_pos.le 3) (by norm_num)) (Nat.cast_nonneg _)
    calc
      (δ ^ 5 / 2 ^ 14) * (A₁.card : ℝ) * (B₁.card : ℝ)
          = ((δ / 8) * ((δ / 4) * (A₁.card : ℝ))) * ((δ ^ 3 / 512) * (B₁.card : ℝ)) := by ring
      _ ≤ ((δ / 8) * (U.card : ℝ)) * ((δ ^ 3 / 512) * (B₁.card : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hU_ge (by linarith)) hconst_nn
      _ ≤ (goodA₁.card : ℝ) * ((δ ^ 3 / 512) * (B₁.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hgood_ge hconst_nn
      _ ≤ ∑ a₁ ∈ goodA₁, (codeg a a₁ : ℝ) := hgood_sum
      _ ≤ ((paths x).card : ℝ) := hpaths_real
  let totalPaths : Finset (Σ _x : G, G × G) := (A' + B').sigma paths
  have hinj_total : totalPaths.card ≤ (S_H ×ˢ (S_H ×ˢ S_H)).card := by
    refine Finset.card_le_card_of_injOn
      (fun t => ((rep t.1).1 + t.2.2, (t.2.1 + t.2.2, t.2.1 + (rep t.1).2))) ?_ ?_
    · intro t ht
      rw [Finset.mem_coe, Finset.mem_sigma] at ht
      rcases Finset.mem_filter.mp ht.2 with ⟨_, h1, h2, h3⟩
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩)
      · exact Finset.mem_image.mpr ⟨((rep t.1).1, t.2.2), h1, rfl⟩
      · exact Finset.mem_image.mpr ⟨(t.2.1, t.2.2), h2, rfl⟩
      · exact Finset.mem_image.mpr ⟨(t.2.1, (rep t.1).2), h3, rfl⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_coe, Finset.mem_sigma] at ht₁ ht₂
      rcases t₁ with ⟨x₁, ⟨a₁, b₁⟩⟩
      rcases t₂ with ⟨x₂, ⟨a₂, b₂⟩⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨heq1, heq2, heq3⟩
      have hx₁ := (hrep_spec x₁ ht₁.1).2.2
      have hx₂ := (hrep_spec x₂ ht₂.1).2.2
      have hx_eq : x₁ = x₂ := by
        calc
          x₁ = (rep x₁).1 + (rep x₁).2 := hx₁.symm
          _ = ((rep x₁).1 + b₁) - (a₁ + b₁) + (a₁ + (rep x₁).2) := by abel
          _ = ((rep x₂).1 + b₂) - (a₂ + b₂) + (a₂ + (rep x₂).2) := by
                rw [heq1, heq2, heq3]
          _ = (rep x₂).1 + (rep x₂).2 := by abel
          _ = x₂ := hx₂
      subst hx_eq
      have hb_eq : b₁ = b₂ := add_left_cancel heq1
      have ha_eq : a₁ = a₂ := add_right_cancel heq3
      subst ha_eq; subst hb_eq
      rfl
  have htotal_real : ∑ x ∈ A' + B', ((paths x).card : ℝ) ≤ (S_H.card : ℝ) ^ 3 := by
    have h1 : ∑ x ∈ A' + B', (paths x).card ≤ S_H.card ^ 3 := by
      calc
        ∑ x ∈ A' + B', (paths x).card = totalPaths.card := (Finset.card_sigma _ _).symm
        _ ≤ (S_H ×ˢ (S_H ×ˢ S_H)).card := hinj_total
        _ = S_H.card ^ 3 := by
              rw [Finset.card_product, Finset.card_product]; ring
    exact_mod_cast h1
  calc
    (δ ^ 5 / 2 ^ 14) * (A₁.card : ℝ) * (B₁.card : ℝ) * ((A' + B').card : ℝ)
        = ∑ _x ∈ A' + B', (δ ^ 5 / 2 ^ 14) * (A₁.card : ℝ) * (B₁.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ x ∈ A' + B', ((paths x).card : ℝ) := Finset.sum_le_sum hpaths_ge
    _ ≤ (S_H.card : ℝ) ^ 3 := htotal_real

/-- **Graph Balog–Szemerédi–Gowers Lemma (3-path Sudakov–Szemerédi–Vu / Gowers version)**:
Given nonempty finite subsets `A₁, B₁` of an additive abelian group `G` and a dense bipartite
graph `H ⊆ A₁ ×ˢ B₁` with `|H| ≥ δ |A₁| |B₁|` (`0 < δ ≤ 1`), there exist nonempty subsets
`A' ⊆ A₁` and `B' ⊆ B₁` such that:
- `|A'| ≥ (3 δ / 16) |A₁|`,
- `|B'| ≥ (δ / 4) |B₁|`,
- `|H ∩ (A' × B')| ≥ (δ / 4) |A'| |B₁|`, and
- `(δ^5 / 2^14) |A₁| |B₁| |A' + B'| ≤ |H.image (p ↦ p.1 + p.2)|^3`. -/
theorem graph_bsg_dense_sumset {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A₁ B₁ : Finset G} {H : Finset (G × G)}
    (hH_sub : H ⊆ A₁ ×ˢ B₁)
    {δ : ℝ} (hδ_pos : 0 < δ) (_hδ_le : δ ≤ 1)
    (hA₁ : A₁.Nonempty) (hB₁ : B₁.Nonempty)
    (hH : δ * (A₁.card : ℝ) * (B₁.card : ℝ) ≤ (H.card : ℝ)) :
    let S_H : Finset G := H.image (fun p => p.1 + p.2)
    ∃ A' B' : Finset G,
      A' ⊆ A₁ ∧ B' ⊆ B₁ ∧ A'.Nonempty ∧ B'.Nonempty ∧
      (3 * δ / 16) * (A₁.card : ℝ) ≤ (A'.card : ℝ) ∧
      (δ / 4) * (B₁.card : ℝ) ≤ (B'.card : ℝ) ∧
      (δ / 4) * (A'.card : ℝ) * (B₁.card : ℝ) ≤
        ((H.filter (fun p => p.1 ∈ A' ∧ p.2 ∈ B')).card : ℝ) ∧
      (δ ^ 5 / 2 ^ 14) * (A₁.card : ℝ) * (B₁.card : ℝ) * ((A' + B').card : ℝ) ≤
        (S_H.card : ℝ) ^ 3 := by
  intro S_H
  obtain ⟨U, A', B', hA'_sub_U, hA'_sub_A₁, hB'_sub_B₁, hA'_ne, hB'_ne,
    hU_ge, hA'_ge_U, hA'_ge_A₁, hB'_ge, hH'_ge, hA'_bad, hB'_deg⟩ :=
    bsg_extract_good_subsets hH_sub hδ_pos hA₁ hB₁ hH
  exact ⟨A', B', hA'_sub_A₁, hB'_sub_B₁, hA'_ne, hB'_ne, hA'_ge_A₁, hB'_ge, hH'_ge,
    bsg_three_path_bound hδ_pos hA'_sub_U hU_ge hA'_ge_U hA'_bad hB'_deg⟩

/-- Ruzsa triangle inequality for self-difference: `|A - A| * |B| ≤ |A + B|^2`. -/
lemma ruzsa_diff_self_le {G : Type*} [AddCommGroup G] [DecidableEq G] (A B : Finset G) :
    ((A - A).card : ℝ) * (B.card : ℝ) ≤ ((A + B).card : ℝ) ^ 2 := by
  have hnat := Finset.ruzsa_triangle_inequality_sub_add_add A B A
  have hreal : ((A - A).card : ℝ) * (B.card : ℝ) ≤ ((A + B).card : ℝ) * ((A + B).card : ℝ) := by
    exact_mod_cast hnat
  simpa [sq] using hreal

/-- Plünnecke–Petridis + Ruzsa triangle inequality for mixed difference:
`|B - A| * |A| * |B| ≤ |A + B|^3`. -/
lemma ruzsa_petridis_diff_le {G : Type*} [AddCommGroup G] [DecidableEq G] (A B : Finset G) :
    ((B - A).card : ℝ) * (A.card : ℝ) * (B.card : ℝ) ≤ ((A + B).card : ℝ) ^ 3 := by
  have h1 : ((B + B).card : ℝ) * (A.card : ℝ) ≤ ((A + B).card : ℝ) ^ 2 := by
    have hnat := Finset.ruzsa_triangle_inequality_add_add_add B A B
    rw [add_comm B A] at hnat
    have hreal : ((B + B).card : ℝ) * (A.card : ℝ) ≤
        ((A + B).card : ℝ) * ((A + B).card : ℝ) := by exact_mod_cast hnat
    simpa [sq] using hreal
  have h2 : ((B - A).card : ℝ) * (B.card : ℝ) ≤ ((B + B).card : ℝ) * ((A + B).card : ℝ) := by
    have hnat := Finset.ruzsa_triangle_inequality_sub_add_add B B A
    exact_mod_cast hnat
  calc
    ((B - A).card : ℝ) * (A.card : ℝ) * (B.card : ℝ)
        = (((B - A).card : ℝ) * (B.card : ℝ)) * (A.card : ℝ) := by ring
    _ ≤ (((B + B).card : ℝ) * ((A + B).card : ℝ)) * (A.card : ℝ) := by gcongr
    _ = (((B + B).card : ℝ) * (A.card : ℝ)) * ((A + B).card : ℝ) := by ring
    _ ≤ ((A + B).card : ℝ) ^ 2 * ((A + B).card : ℝ) := by gcongr
    _ = ((A + B).card : ℝ) ^ 3 := by ring

/-- **Combined Ruzsa–Petridis Difference Product Bound**:
For any finite subsets `A, B` of an additive abelian group `G`:
`|A - A| * |B - A| * |A| * |B|^2 ≤ |A + B|^5`. -/
theorem ruzsa_petridis_diff_product_bound {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) :
    ((A - A).card : ℝ) * ((B - A).card : ℝ) * (A.card : ℝ) * (B.card : ℝ) ^ 2 ≤
      ((A + B).card : ℝ) ^ 5 := by
  have h1 := ruzsa_diff_self_le A B
  have h2 := ruzsa_petridis_diff_le A B
  calc
    ((A - A).card : ℝ) * ((B - A).card : ℝ) * (A.card : ℝ) * (B.card : ℝ) ^ 2
        = (((A - A).card : ℝ) * (B.card : ℝ)) *
            (((B - A).card : ℝ) * (A.card : ℝ) * (B.card : ℝ)) := by ring
    _ ≤ ((A + B).card : ℝ) ^ 2 * ((A + B).card : ℝ) ^ 3 := by
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = ((A + B).card : ℝ) ^ 5 := by ring

/-- **Exact Injective Sumset Upper Bound**:
For any `A, B : Finset R` in a commutative ring `R`, `H' ⊆ A ×ˢ B`, and any `v : R`:
`|A + v • A| * |H'| ≤ |A - A| * |B - A| * |H'.image (p ↦ p.1 + v * p.2)|`. -/
theorem injective_sumset_le_diff_mul_restricted {R : Type*} [CommRing R] [DecidableEq R]
    {A B : Finset R} {H' : Finset (R × R)} (hH' : H' ⊆ A ×ˢ B) (v : R) :
    ((A + v • A).card : ℝ) * (H'.card : ℝ) ≤
      ((A - A).card : ℝ) * ((B - A).card : ℝ) *
        ((H'.image (fun p => p.1 + v * p.2)).card : ℝ) := by
  classical
  have hrep : ∀ w ∈ A + v • A, ∃ p : R × R, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + v * p.2 = w := by
    intro w hw
    rcases Finset.mem_add.mp hw with ⟨a₁, ha₁, _, h2, rfl⟩
    rcases Finset.mem_smul_finset.mp h2 with ⟨a₂, ha₂, rfl⟩
    exact ⟨(a₁, a₂), ha₁, ha₂, rfl⟩
  let a1 : R → R := fun w => if hw : w ∈ A + v • A then (Classical.choose (hrep w hw)).1 else 0
  let a2 : R → R := fun w => if hw : w ∈ A + v • A then (Classical.choose (hrep w hw)).2 else 0
  have ha_spec : ∀ w ∈ A + v • A, a1 w ∈ A ∧ a2 w ∈ A ∧ a1 w + v * a2 w = w := by
    intro w hw
    simp only [a1, a2, hw, ↓reduceDIte]
    exact Classical.choose_spec (hrep w hw)
  have hnat : ((A + v • A) ×ˢ H').card ≤
      ((A - A) ×ˢ ((B - A) ×ˢ H'.image (fun p => p.1 + v * p.2))).card := by
    refine Finset.card_le_card_of_injOn
      (fun q => (q.2.1 - a1 q.1, (q.2.2 - a2 q.1, q.2.1 + v * q.2.2))) ?_ ?_
    · intro q hq
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hq) with ⟨hw, hh⟩
      obtain ⟨ha1, ha2, _⟩ := ha_spec q.1 hw
      rcases Finset.mem_product.mp (hH' hh) with ⟨hh1, hh2⟩
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩)
      · exact Finset.sub_mem_sub hh1 ha1
      · exact Finset.sub_mem_sub hh2 ha2
      · exact Finset.mem_image.mpr ⟨q.2, hh, rfl⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hq₁) with ⟨hw₁, _⟩
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hq₂) with ⟨hw₂, _⟩
      rcases q₁ with ⟨w₁, ⟨h₁1, h₁2⟩⟩
      rcases q₂ with ⟨w₂, ⟨h₂1, h₂2⟩⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨he1, he2, he3⟩
      have hspec1 := (ha_spec w₁ hw₁).2.2
      have hspec2 := (ha_spec w₂ hw₂).2.2
      have hw_eq : w₁ = w₂ := by
        calc
          w₁ = a1 w₁ + v * a2 w₁ := hspec1.symm
          _ = (h₁1 + v * h₁2) - (h₁1 - a1 w₁) - v * (h₁2 - a2 w₁) := by ring
          _ = (h₂1 + v * h₂2) - (h₂1 - a1 w₂) - v * (h₂2 - a2 w₂) := by rw [he1, he2, he3]
          _ = a1 w₂ + v * a2 w₂ := by ring
          _ = w₂ := hspec2
      subst hw_eq
      have hh1_eq : h₁1 = h₂1 := sub_left_inj.mp he1
      have hh2_eq : h₁2 = h₂2 := sub_left_inj.mp he2
      subst hh1_eq; subst hh2_eq
      rfl
  rw [Finset.card_product, Finset.card_product, Finset.card_product] at hnat
  have hreal : ((A + v • A).card : ℝ) * (H'.card : ℝ) ≤
      ((A - A).card : ℝ) * (((B - A).card : ℝ) *
        ((H'.image (fun p => p.1 + v * p.2)).card : ℝ)) := by exact_mod_cast hnat
  linarith only [hreal, mul_assoc ((A - A).card : ℝ) ((B - A).card : ℝ)
    ((H'.image (fun p => p.1 + v * p.2)).card : ℝ)]

/-- Unit-scalar version of `injective_sumset_le_diff_mul_restricted`. -/
theorem injective_sumset_le_diff_mul_restricted_unit {R : Type*} [CommRing R] [DecidableEq R]
    {A B : Finset R} {H' : Finset (R × R)} (hH' : H' ⊆ A ×ˢ B) (u : Rˣ) :
    ((A + u • A).card : ℝ) * (H'.card : ℝ) ≤
      ((A - A).card : ℝ) * ((B - A).card : ℝ) *
        ((H'.image (fun p => p.1 + u.val * p.2)).card : ℝ) := by
  have hsmul : u • A = u.val • A := by
    ext x
    simp [Finset.mem_smul_finset, Units.smul_def]
  rw [hsmul]
  exact injective_sumset_le_diff_mul_restricted hH' u.val

end GraphBSGAndRuzsa

/-! ## Section 2: 2D Frostman Finsets & Non-Concentration Pre-Filtering -/

section Frostman2DAndPreFilter

/-- 2D truncation map `(z₁, z₂) ↦ (truncMap hk z₁, truncMap hk z₂)` on `TruncPoly F m × TruncPoly F m`. -/
def truncMap2D {F : Type*} {m k : ℕ} (hk : k ≤ m)
    (z : TruncPoly F m × TruncPoly F m) : TruncPoly F k × TruncPoly F k :=
  (truncMap hk z.1, truncMap hk z.2)

/-- Discretized 2D `(q^{-m}, s₀, C)`-Frostman finset predicate on `TruncPoly F m × TruncPoly F m`. -/
def IsFrostmanFinset2D {F : Type*} [Fintype F] [DecidableEq F] {m : ℕ}
    (s₀ C : ℝ) (A : Finset (TruncPoly F m × TruncPoly F m)) : Prop :=
  A.Nonempty ∧
    ∀ (k : ℕ) (hk : k ≤ m) (y : TruncPoly F k × TruncPoly F k),
      ((A.filter (fun z => truncMap2D hk z = y)).card : ℝ) ≤
        C * (Fintype.card F : ℝ) ^ (-s₀ * (k : ℝ)) * (A.card : ℝ)

lemma isFrostmanFinset2D_C_ge_one {F : Type*} [Fintype F] [DecidableEq F] {m : ℕ}
    {s₀ C : ℝ} {A : Finset (TruncPoly F m × TruncPoly F m)} (hF : IsFrostmanFinset2D s₀ C A) :
    1 ≤ C := by
  let y0 : TruncPoly F 0 × TruncPoly F 0 := (⟨fun i => Fin.elim0 i⟩, ⟨fun i => Fin.elim0 i⟩)
  have h0 := hF.2 0 (Nat.zero_le m) y0
  have hfilt : A.filter (fun z => truncMap2D (Nat.zero_le m) z = y0) = A := by
    ext z
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro _
    exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  rw [hfilt] at h0
  simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one] at h0
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hF.1.card_pos
  have h1 : (1 : ℝ) * (A.card : ℝ) ≤ C * (A.card : ℝ) := by simpa using h0
  exact le_of_mul_le_mul_right h1 hA_pos

/-- Linear projection `π_θ(z₁, z₂) = z₁ + θ * z₂` on `TruncPoly F m × TruncPoly F m`. -/
def projDir {F : Type*} [CommRing F] {m : ℕ}
    (θ : TruncPoly F m) (z : TruncPoly F m × TruncPoly F m) : TruncPoly F m :=
  z.1 + θ * z.2

/-- Exact equivalence between equality under `truncMap hk` and `k ≤ polyVal (x - y)`. -/
lemma truncMap_eq_iff_le_polyVal {F : Type*} [CommRing F] {m k : ℕ} (hk : k ≤ m)
    (x y : TruncPoly F m) :
    truncMap hk x = truncMap hk y ↔ k ≤ polyVal (x - y) := by
  rw [le_polyVal_iff hk]
  constructor
  · intro h j hj
    have hcoeff := congrArg (fun p : TruncPoly F k => p.coeff ⟨j.1, hj⟩) h
    simp only [truncMap_coeff] at hcoeff
    change x.coeff j - y.coeff j = 0
    exact sub_eq_zero.mpr hcoeff
  · intro h
    ext i
    simp only [truncMap_coeff]
    have h0 := h ⟨i.1, lt_of_lt_of_le i.2 hk⟩ i.2
    exact sub_eq_zero.mp h0

/-- **Transverse Strip Intersection Lemma**:
If `polyVal (θ₁ - θ₂) ≤ j` (with `j ≤ k ≤ m`) and `z, z'` agree mod `t^k` under both `projDir θ₁`
and `projDir θ₂`, then `z` and `z'` agree mod `t^{k - j}` in BOTH coordinates. -/
theorem proj_strip_inter_in_ball {F : Type*} [Field F] {m k j : ℕ}
    (hj : j ≤ k) (hk : k ≤ m)
    {θ₁ θ₂ : TruncPoly F m} (hsep : polyVal (θ₁ - θ₂) ≤ j)
    {z z' : TruncPoly F m × TruncPoly F m}
    (h1 : truncMap hk (projDir θ₁ z) = truncMap hk (projDir θ₁ z'))
    (h2 : truncMap hk (projDir θ₂ z) = truncMap hk (projDir θ₂ z')) :
    truncMap2D (by omega : k - j ≤ m) z = truncMap2D (by omega : k - j ≤ m) z' := by
  have hv1 : k ≤ polyVal (projDir θ₁ z - projDir θ₁ z') :=
    (truncMap_eq_iff_le_polyVal hk _ _).mp h1
  have hv2 : k ≤ polyVal (projDir θ₂ z - projDir θ₂ z') :=
    (truncMap_eq_iff_le_polyVal hk _ _).mp h2
  have hdiff_id : (θ₁ - θ₂) * (z.2 - z'.2) =
      (projDir θ₁ z - projDir θ₁ z') - (projDir θ₂ z - projDir θ₂ z') := by
    simp only [projDir]
    ring
  have hprod_ge : k ≤ polyVal ((θ₁ - θ₂) * (z.2 - z'.2)) := by
    rw [hdiff_id]
    exact le_trans (le_min hv1 hv2) (min_le_polyVal_sub _ _)
  have hz2_ge : k - j ≤ polyVal (z.2 - z'.2) := by
    by_contra hlt
    have hlt' : polyVal (z.2 - z'.2) < k - j := not_le.mp hlt
    have hsum_lt : polyVal (θ₁ - θ₂) + polyVal (z.2 - z'.2) < m := by omega
    have hmul_eq := polyVal_mul_eq_add hsum_lt
    omega
  have hz1_id : z.1 - z'.1 = (projDir θ₁ z - projDir θ₁ z') - θ₁ * (z.2 - z'.2) := by
    simp only [projDir]
    ring
  have hmul_z2 : k - j ≤ polyVal (θ₁ * (z.2 - z'.2)) := by
    have hle := le_polyVal_mul (x := θ₁) (y := z.2 - z'.2) (Nat.zero_le _) hz2_ge
    have hmin : min m (0 + (k - j)) = k - j := by omega
    rwa [hmin] at hle
  have hz1_ge : k - j ≤ polyVal (z.1 - z'.1) := by
    rw [hz1_id]
    exact le_trans (le_min (le_trans (Nat.sub_le k j) hv1) hmul_z2) (min_le_polyVal_sub _ _)
  exact Prod.ext
    ((truncMap_eq_iff_le_polyVal (by omega : k - j ≤ m) z.1 z'.1).mpr hz1_ge)
    ((truncMap_eq_iff_le_polyVal (by omega : k - j ≤ m) z.2 z'.2).mpr hz2_ge)

/-- **Separated Subset Extraction from Ball Bound**:
If every `truncMap hj`-ball of `X'` has size at most `M_ball`, then `X'` contains a subset `S`
with `|X'| ≤ M_ball * |S|` whose distinct elements have distinct `truncMap hj` images. -/
theorem exists_separated_subset_of_frostman {F : Type*} [Fintype F] [DecidableEq F]
    {m j : ℕ} (hj : j ≤ m) (X' : Finset (TruncPoly F m)) {M_ball : ℝ}
    (hball : ∀ y : TruncPoly F j, ((X'.filter (fun x => truncMap hj x = y)).card : ℝ) ≤ M_ball) :
    ∃ S : Finset (TruncPoly F m),
      S ⊆ X' ∧
      (X'.card : ℝ) ≤ M_ball * (S.card : ℝ) ∧
      ∀ x ∈ S, ∀ x' ∈ S, x ≠ x' → truncMap hj x ≠ truncMap hj x' := by
  classical
  let I : Finset (TruncPoly F j) := X'.image (truncMap hj)
  let rep : {y : TruncPoly F j // y ∈ I} → TruncPoly F m :=
    fun y => Classical.choose (Finset.mem_image.mp y.2)
  have hrep_spec : ∀ y : {y : TruncPoly F j // y ∈ I}, rep y ∈ X' ∧ truncMap hj (rep y) = y.1 :=
    fun y => Classical.choose_spec (Finset.mem_image.mp y.2)
  let S : Finset (TruncPoly F m) := I.attach.image rep
  have hS_sub : S ⊆ X' := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
    exact (hrep_spec y).1
  have hinj_rep : Function.Injective rep := by
    intro y₁ y₂ heq
    apply Subtype.ext
    have h1 := (hrep_spec y₁).2
    have h2 := (hrep_spec y₂).2
    rw [← h1, heq, h2]
  have hS_card : S.card = I.card := by
    rw [Finset.card_image_of_injective _ hinj_rep, Finset.card_attach]
  have hX'_le : (X'.card : ℝ) ≤ M_ball * (S.card : ℝ) := by
    have hfib : X'.card = ∑ y ∈ I, (X'.filter (fun x => truncMap hj x = y)).card :=
      Finset.card_eq_sum_card_fiberwise (f := truncMap hj) (t := I)
        (fun x hx => Finset.mem_image_of_mem _ hx)
    have hfib_real : (X'.card : ℝ) =
        ∑ y ∈ I, ((X'.filter (fun x => truncMap hj x = y)).card : ℝ) := by exact_mod_cast hfib
    rw [hfib_real, hS_card]
    calc
      ∑ y ∈ I, ((X'.filter (fun x => truncMap hj x = y)).card : ℝ)
          ≤ ∑ _y ∈ I, M_ball := Finset.sum_le_sum fun y _ => hball y
      _ = (I.card : ℝ) * M_ball := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = M_ball * (I.card : ℝ) := mul_comm _ _
  refine ⟨S, hS_sub, hX'_le, ?_⟩
  intro x hx x' hx' hne htr
  rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
  rcases Finset.mem_image.mp hx' with ⟨y', _, rfl⟩
  rw [(hrep_spec y).2, (hrep_spec y').2] at htr
  have hy_eq : y = y' := Subtype.ext htr
  subst hy_eq
  exact hne rfl

/-- Elementary Bonferroni / truncated inclusion–exclusion inequality for finite sets:
`∑ x ∈ T, |E x| ≤ |T.biUnion E| + ∑ p ∈ T.offDiag, |E p.1 ∩ E p.2|`. -/
lemma sum_card_le_card_biUnion_add_sum_offDiag_inter {α β : Type*}
    [DecidableEq α] [DecidableEq β] (T : Finset β) (E : β → Finset α) :
    ∑ x ∈ T, (E x).card ≤ (T.biUnion E).card + ∑ p ∈ T.offDiag, (E p.1 ∩ E p.2).card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    rw [Finset.sum_insert hx, Finset.biUnion_insert, Finset.offDiag_insert hx]
    have hunion : (E x).card + (T.biUnion E).card =
        (E x ∪ T.biUnion E).card + (E x ∩ T.biUnion E).card :=
      (Finset.card_union_add_card_inter _ _).symm
    have hinter_le : (E x ∩ T.biUnion E).card ≤ ∑ y ∈ T, (E x ∩ E y).card := by
      have hEq : E x ∩ T.biUnion E = T.biUnion (fun y => E x ∩ E y) := by
        ext a
        simp only [Finset.mem_inter, Finset.mem_biUnion]
        constructor
        · rintro ⟨hax, y, hyT, hay⟩; exact ⟨y, hyT, hax, hay⟩
        · rintro ⟨y, hyT, hax, hay⟩; exact ⟨hax, y, hyT, hay⟩
      rw [hEq]
      exact Finset.card_biUnion_le
    have hoff_ge :
        ∑ p ∈ T.offDiag, (E p.1 ∩ E p.2).card + ∑ y ∈ T, (E x ∩ E y).card ≤
          ∑ p ∈ T.offDiag ∪ {x} ×ˢ T ∪ T ×ˢ {x}, (E p.1 ∩ E p.2).card := by
      have hdisj1 : Disjoint T.offDiag ({x} ×ˢ T) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_product.mp hp2 with ⟨hpx, _⟩
        have hp1' : p.1 ∈ T := (Finset.mem_offDiag.mp hp1).1
        rw [Finset.mem_singleton.mp hpx] at hp1'
        exact hx hp1'
      have hsum_prod : ∑ p ∈ {x} ×ˢ T, (E p.1 ∩ E p.2).card =
          ∑ y ∈ T, (E x ∩ E y).card := by
        rw [Finset.sum_product, Finset.sum_singleton]
      calc
        ∑ p ∈ T.offDiag, (E p.1 ∩ E p.2).card + ∑ y ∈ T, (E x ∩ E y).card
            = ∑ p ∈ T.offDiag, (E p.1 ∩ E p.2).card +
                ∑ p ∈ {x} ×ˢ T, (E p.1 ∩ E p.2).card := by rw [hsum_prod]
        _ = ∑ p ∈ T.offDiag ∪ {x} ×ˢ T, (E p.1 ∩ E p.2).card :=
              (Finset.sum_union hdisj1).symm
        _ ≤ ∑ p ∈ T.offDiag ∪ {x} ×ˢ T ∪ T ×ˢ {x}, (E p.1 ∩ E p.2).card :=
              Finset.sum_le_sum_of_subset Finset.subset_union_left
    omega

/-- Helper for `bad_concentration_directions_small`: given `M` separated bad directions at a
fixed scale `k` with `j = k / 2`, Bonferroni inclusion–exclusion produces a contradiction. -/
private lemma bad_conc_bonferroni_contradiction {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m k₀ k : ℕ} (hk₀ : 2 ≤ k₀) (hk0 : k₀ ≤ k) (hkm : k ≤ m)
    {s₀ t C_A K_bad : ℝ}
    (hs₀ : 0 < s₀) (ht : 0 < t) (hK_bad : 1 ≤ K_bad)
    {A : Finset (TruncPoly F m × TruncPoly F m)} (hA : IsFrostmanFinset2D s₀ C_A A)
    {T : Finset (TruncPoly F m)}
    (hT_card : T.card = Nat.ceil (2 * K_bad * (Fintype.card F : ℝ) ^ ((min s₀ t / 40) * (k : ℝ))))
    (hT_sep : ∀ x ∈ T, ∀ x' ∈ T, x ≠ x' →
      truncMap (by omega : k / 2 ≤ m) x ≠ truncMap (by omega : k / 2 ≤ m) x')
    (hT_conc : ∀ x ∈ T, ∃ y : TruncPoly F k,
      K_bad⁻¹ * (Fintype.card F : ℝ) ^ (-(min s₀ t / 40) * (k : ℝ)) * (A.card : ℝ) ≤
        ((A.filter (fun z => truncMap hkm (projDir x z) = y)).card : ℝ))
    (hcond2 : 9 * K_bad ^ 2 * C_A <
      (Fintype.card F : ℝ) ^ (18 * (min s₀ t / 40) * (k₀ : ℝ))) :
    False := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  set κ_ν : ℝ := min s₀ t / 40
  set j : ℕ := k / 2
  set M : ℕ := Nat.ceil (2 * K_bad * q ^ (κ_ν * (k : ℝ)))
  have hjk : j ≤ k := Nat.div_le_self k 2
  have hjm : j ≤ m := hjk.trans hkm
  have hkj_2 : k ≤ 2 * (k - j) := by omega
  have hκ_pos : 0 < κ_ν := by dsimp only [κ_ν]; positivity
  have hκ_le_s₀ : 40 * κ_ν ≤ s₀ := by
    have : min s₀ t ≤ s₀ := min_le_left s₀ t
    dsimp only [κ_ν]; linarith
  have hq_gt1 : (1 : ℝ) < q := by
    dsimp only [q]
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  have hq_pos : 0 < q := by linarith
  have hCA_ge1 : 1 ≤ C_A := isFrostmanFinset2D_C_ge_one hA
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.1.card_pos
  have hqk_ge1 : (1 : ℝ) ≤ q ^ (κ_ν * (k : ℝ)) :=
    Real.one_le_rpow hq_gt1.le (by positivity)
  have hM_ge : 2 * K_bad * q ^ (κ_ν * (k : ℝ)) ≤ (M : ℝ) := Nat.le_ceil _
  have hM_le : (M : ℝ) ≤ 3 * K_bad * q ^ (κ_ν * (k : ℝ)) := by
    have hlt : (M : ℝ) < 2 * K_bad * q ^ (κ_ν * (k : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ K_bad * q ^ (κ_ν * (k : ℝ)) := by nlinarith
    linarith
  let y_of : TruncPoly F m → TruncPoly F k := fun x =>
    if hx : x ∈ T then Classical.choose (hT_conc x hx) else 0
  let E : TruncPoly F m → Finset (TruncPoly F m × TruncPoly F m) := fun x =>
    A.filter (fun z => truncMap hkm (projDir x z) = y_of x)
  have hE_ge : ∀ x ∈ T, K_bad⁻¹ * q ^ (-κ_ν * (k : ℝ)) * (A.card : ℝ) ≤ ((E x).card : ℝ) := by
    intro x hx
    simp only [E, y_of, hx, ↓reduceDIte]
    exact Classical.choose_spec (hT_conc x hx)
  have hE_inter_le : ∀ p ∈ T.offDiag,
      ((E p.1 ∩ E p.2).card : ℝ) ≤ C_A * q ^ (-s₀ * ((k - j : ℕ) : ℝ)) * (A.card : ℝ) := by
    intro p hp
    rcases Finset.mem_offDiag.mp hp with ⟨hp1, hp2, hpne⟩
    have htr_ne : truncMap hjm p.1 ≠ truncMap hjm p.2 := hT_sep p.1 hp1 p.2 hp2 hpne
    have hval_le : polyVal (p.1 - p.2) ≤ j := by
      have hnot_ge : ¬ j ≤ polyVal (p.1 - p.2) := fun hge =>
        htr_ne ((truncMap_eq_iff_le_polyVal hjm p.1 p.2).mpr hge)
      omega
    by_cases hne : (E p.1 ∩ E p.2).Nonempty
    · obtain ⟨z₀, hz₀⟩ := hne
      have hsub_ball : E p.1 ∩ E p.2 ⊆
          A.filter (fun z => truncMap2D (by omega : k - j ≤ m) z =
            truncMap2D (by omega : k - j ≤ m) z₀) := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hz1, hz2⟩
        rcases Finset.mem_inter.mp hz₀ with ⟨hz₀1, hz₀2⟩
        have hzA : z ∈ A := (Finset.mem_filter.mp hz1).1
        have h1 : truncMap hkm (projDir p.1 z) = truncMap hkm (projDir p.1 z₀) :=
          (Finset.mem_filter.mp hz1).2.trans (Finset.mem_filter.mp hz₀1).2.symm
        have h2 : truncMap hkm (projDir p.2 z) = truncMap hkm (projDir p.2 z₀) :=
          (Finset.mem_filter.mp hz2).2.trans (Finset.mem_filter.mp hz₀2).2.symm
        exact Finset.mem_filter.mpr
          ⟨hzA, proj_strip_inter_in_ball hjk hkm hval_le h1 h2⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub_ball)).trans
        (hA.2 (k - j) (by omega) (truncMap2D (by omega : k - j ≤ m) z₀))
    · have hemp : E p.1 ∩ E p.2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hq_pos.le _)) hA_pos.le
  have hbonf : ∑ x ∈ T, ((E x).card : ℝ) ≤
      ((T.biUnion E).card : ℝ) + ∑ p ∈ T.offDiag, ((E p.1 ∩ E p.2).card : ℝ) := by
    exact_mod_cast sum_card_le_card_biUnion_add_sum_offDiag_inter T E
  have hbiU_le : ((T.biUnion E).card : ℝ) ≤ (A.card : ℝ) := by
    have hsubA : T.biUnion E ⊆ A := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨x, _, hzx⟩
      exact (Finset.mem_filter.mp hzx).1
    exact Nat.cast_le.mpr (Finset.card_le_card hsubA)
  have halpha_nn : 0 ≤ K_bad⁻¹ * q ^ (-κ_ν * (k : ℝ)) * (A.card : ℝ) :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.rpow_nonneg hq_pos.le _)) hA_pos.le
  have hlhs : 2 * (A.card : ℝ) ≤ ∑ x ∈ T, ((E x).card : ℝ) := by
    calc
      2 * (A.card : ℝ)
          = (2 * K_bad * q ^ (κ_ν * (k : ℝ))) *
              (K_bad⁻¹ * q ^ (-κ_ν * (k : ℝ)) * (A.card : ℝ)) := by
            have hKne : K_bad ≠ 0 := by linarith
            have hqinv : q ^ (κ_ν * (k : ℝ)) * q ^ (-κ_ν * (k : ℝ)) = 1 := by
              rw [← Real.rpow_add hq_pos]; simp
            calc
              2 * (A.card : ℝ) = 2 * (K_bad * K_bad⁻¹) *
                  (q ^ (κ_ν * (k : ℝ)) * q ^ (-κ_ν * (k : ℝ))) * (A.card : ℝ) := by
                rw [mul_inv_cancel₀ hKne, hqinv]; ring
              _ = (2 * K_bad * q ^ (κ_ν * (k : ℝ))) *
                    (K_bad⁻¹ * q ^ (-κ_ν * (k : ℝ)) * (A.card : ℝ)) := by ring
      _ ≤ (M : ℝ) * (K_bad⁻¹ * q ^ (-κ_ν * (k : ℝ)) * (A.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hM_ge halpha_nn
      _ = ∑ _x ∈ T, (K_bad⁻¹ * q ^ (-κ_ν * (k : ℝ)) * (A.card : ℝ)) := by
            rw [Finset.sum_const, hT_card, nsmul_eq_mul]
      _ ≤ ∑ x ∈ T, ((E x).card : ℝ) := Finset.sum_le_sum hE_ge
  have hoff_lt : ∑ p ∈ T.offDiag, ((E p.1 ∩ E p.2).card : ℝ) < (A.card : ℝ) := by
    have hoff_card : ((T.offDiag).card : ℝ) ≤ (M : ℝ) ^ 2 := by
      have h1 : T.offDiag.card ≤ (T ×ˢ T).card :=
        Finset.card_le_card fun p hp =>
          Finset.mem_product.mpr ⟨(Finset.mem_offDiag.mp hp).1, (Finset.mem_offDiag.mp hp).2.1⟩
      rw [Finset.card_product, hT_card] at h1
      have h1r : ((T.offDiag).card : ℝ) ≤ (M : ℝ) * (M : ℝ) := by exact_mod_cast h1
      simpa [sq] using h1r
    have hexp2 : 18 * κ_ν * (k₀ : ℝ) ≤ s₀ * ((k - j : ℕ) : ℝ) - 2 * κ_ν * (k : ℝ) := by
      have hk0r : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk0
      have hkjr : (k : ℝ) ≤ 2 * ((k - j : ℕ) : ℝ) := by exact_mod_cast hkj_2
      have h1 : 40 * κ_ν * ((k - j : ℕ) : ℝ) ≤ s₀ * ((k - j : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hκ_le_s₀ (Nat.cast_nonneg _)
      nlinarith
    have hpow2 : 9 * K_bad ^ 2 * C_A < q ^ (s₀ * ((k - j : ℕ) : ℝ) - 2 * κ_ν * (k : ℝ)) :=
      lt_of_lt_of_le hcond2 (Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp2)
    have hball_nn : 0 ≤ C_A * q ^ (-s₀ * ((k - j : ℕ) : ℝ)) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg hq_pos.le _)
    have hprod_lt : (M : ℝ) ^ 2 * (C_A * q ^ (-s₀ * ((k - j : ℕ) : ℝ))) < 1 := by
      have hMsq : (M : ℝ) ^ 2 ≤ 9 * K_bad ^ 2 * q ^ (2 * κ_ν * (k : ℝ)) := by
        have h1 : (M : ℝ) ^ 2 ≤ (3 * K_bad * q ^ (κ_ν * (k : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le 2
        have h2 : (3 * K_bad * q ^ (κ_ν * (k : ℝ))) ^ 2 =
            9 * K_bad ^ 2 * q ^ (2 * κ_ν * (k : ℝ)) := by
          have hqsq : (q ^ (κ_ν * (k : ℝ))) ^ 2 = q ^ (2 * κ_ν * (k : ℝ)) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq_pos.le]
            congr 1; push_cast; ring
          calc
            (3 * K_bad * q ^ (κ_ν * (k : ℝ))) ^ 2
                = 9 * K_bad ^ 2 * (q ^ (κ_ν * (k : ℝ))) ^ 2 := by ring
            _ = 9 * K_bad ^ 2 * q ^ (2 * κ_ν * (k : ℝ)) := by rw [hqsq]
        linarith only [h1, h2]
      have hcombine : (9 * K_bad ^ 2 * q ^ (2 * κ_ν * (k : ℝ))) *
          (C_A * q ^ (-s₀ * ((k - j : ℕ) : ℝ))) < 1 := by
        have hrew : (9 * K_bad ^ 2 * q ^ (2 * κ_ν * (k : ℝ))) *
            (C_A * q ^ (-s₀ * ((k - j : ℕ) : ℝ))) =
            (9 * K_bad ^ 2 * C_A) / q ^ (s₀ * ((k - j : ℕ) : ℝ) - 2 * κ_ν * (k : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hq_pos.le]
          have hqmul : q ^ (2 * κ_ν * (k : ℝ)) * q ^ (-s₀ * ((k - j : ℕ) : ℝ)) =
              q ^ (-(s₀ * ((k - j : ℕ) : ℝ) - 2 * κ_ν * (k : ℝ))) := by
            rw [← Real.rpow_add hq_pos]
            congr 1; ring
          calc
            (9 * K_bad ^ 2 * q ^ (2 * κ_ν * (k : ℝ))) * (C_A * q ^ (-s₀ * ((k - j : ℕ) : ℝ)))
                = (9 * K_bad ^ 2 * C_A) *
                    (q ^ (2 * κ_ν * (k : ℝ)) * q ^ (-s₀ * ((k - j : ℕ) : ℝ))) := by ring
            _ = (9 * K_bad ^ 2 * C_A) *
                  q ^ (-(s₀ * ((k - j : ℕ) : ℝ) - 2 * κ_ν * (k : ℝ))) := by rw [hqmul]
        rw [hrew, div_lt_one (Real.rpow_pos_of_pos hq_pos _)]
        exact hpow2
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hMsq hball_nn) hcombine
    calc
      ∑ p ∈ T.offDiag, ((E p.1 ∩ E p.2).card : ℝ)
          ≤ ∑ _p ∈ T.offDiag, (C_A * q ^ (-s₀ * ((k - j : ℕ) : ℝ)) * (A.card : ℝ)) :=
            Finset.sum_le_sum hE_inter_le
      _ = ((T.offDiag).card : ℝ) * (C_A * q ^ (-s₀ * ((k - j : ℕ) : ℝ)) * (A.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) ^ 2 * (C_A * q ^ (-s₀ * ((k - j : ℕ) : ℝ)) * (A.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hoff_card (mul_nonneg hball_nn hA_pos.le)
      _ = ((M : ℝ) ^ 2 * (C_A * q ^ (-s₀ * ((k - j : ℕ) : ℝ)))) * (A.card : ℝ) := by ring
      _ < 1 * (A.card : ℝ) := mul_lt_mul_of_pos_right hprod_lt hA_pos
      _ = (A.card : ℝ) := one_mul _
  linarith only [hbonf, hbiU_le, hlhs, hoff_lt]

/-- **De-Circularized Step 1 Non-Concentration Pre-Filtering (`bad_concentration_directions_small`)**:
Let `A ⊆ TruncPoly F m × TruncPoly F m` be `(s₀, C_A)`-Frostman and `X ⊆ TruncPoly F m` be
`(t, C_X)`-Frostman with `s₀, t > 0`, `κ_ν := min s₀ t / 40`, `1 ≤ K_bad`, `0 < D_conc`, and
`2 ≤ k₀ ≤ m`. If every direction `x ∈ X_conc ⊆ X` admits a scale `k₀ ≤ k ≤ m` and a heavy fiber
of size at least `K_bad⁻¹ * q^{-κ_ν k} * |A|`, and the explicit threshold inequalities
- `3 * K_bad * C_X * D_conc * m ≤ q^{12 κ_ν k₀}`, and
- `9 * K_bad^2 * C_A < q^{18 κ_ν k₀}`
hold, then `|X_conc| < D_conc⁻¹ * |X|`. -/
theorem bad_concentration_directions_small {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m k₀ : ℕ} (hk₀ : 2 ≤ k₀) (hk₀m : k₀ ≤ m)
    {s₀ t C_A C_X K_bad D_conc : ℝ}
    (hs₀ : 0 < s₀) (ht : 0 < t) (hK_bad : 1 ≤ K_bad) (hD_conc : 0 < D_conc)
    {A : Finset (TruncPoly F m × TruncPoly F m)} (hA : IsFrostmanFinset2D s₀ C_A A)
    {X X_conc : Finset (TruncPoly F m)} (hX : IsFrostmanFinset t C_X X)
    (hsub : X_conc ⊆ X)
    (hconc : ∀ x ∈ X_conc, ∃ (k : ℕ) (hk : k ≤ m), k₀ ≤ k ∧ ∃ y : TruncPoly F k,
      K_bad⁻¹ * (Fintype.card F : ℝ) ^ (-(min s₀ t / 40) * (k : ℝ)) * (A.card : ℝ) ≤
        ((A.filter (fun z => truncMap hk (projDir x z) = y)).card : ℝ))
    (hcond1 : 3 * K_bad * C_X * D_conc * (m : ℝ) ≤
      (Fintype.card F : ℝ) ^ (12 * (min s₀ t / 40) * (k₀ : ℝ)))
    (hcond2 : 9 * K_bad ^ 2 * C_A <
      (Fintype.card F : ℝ) ^ (18 * (min s₀ t / 40) * (k₀ : ℝ))) :
    (X_conc.card : ℝ) < D_conc⁻¹ * (X.card : ℝ) := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  set κ_ν : ℝ := min s₀ t / 40
  have hκ_pos : 0 < κ_ν := by dsimp only [κ_ν]; positivity
  have hκ_le_t : 40 * κ_ν ≤ t := by
    have : min s₀ t ≤ t := min_le_right s₀ t
    dsimp only [κ_ν]; linarith
  have hq_gt1 : (1 : ℝ) < q := by
    dsimp only [q]
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  have hq_pos : 0 < q := by linarith
  have hCX_ge1 : 1 ≤ C_X := isFrostmanFinset_C_ge_one hX
  have hX_pos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hX.1.card_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  by_contra hnot
  have hXconc_ge : D_conc⁻¹ * (X.card : ℝ) ≤ (X_conc.card : ℝ) := not_lt.mp hnot
  -- Step 1: Pigeonhole over k ∈ [k₀, m].
  let Kset : Finset ℕ := Finset.Icc k₀ m
  let slice : ℕ → Finset (TruncPoly F m) := fun k =>
    if hk : k ≤ m then
      X_conc.filter (fun x => ∃ y : TruncPoly F k,
        K_bad⁻¹ * q ^ (-κ_ν * (k : ℝ)) * (A.card : ℝ) ≤
          ((A.filter (fun z => truncMap hk (projDir x z) = y)).card : ℝ))
    else ∅
  have hcover : X_conc ⊆ Kset.biUnion slice := by
    intro x hx
    obtain ⟨k, hk, hk0, y, hy⟩ := hconc x hx
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk0, hk⟩, ?_⟩
    simp only [slice, hk, ↓reduceDIte]
    exact Finset.mem_filter.mpr ⟨hx, y, hy⟩
  have hKset_ne : Kset.Nonempty := ⟨k₀, Finset.mem_Icc.mpr ⟨le_rfl, hk₀m⟩⟩
  obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_max_image Kset (fun r => (slice r).card) hKset_ne
  have hk0 : k₀ ≤ k := (Finset.mem_Icc.mp hk_mem).1
  have hkm : k ≤ m := (Finset.mem_Icc.mp hk_mem).2
  have hKset_card : Kset.card ≤ m := by rw [Nat.card_Icc]; omega
  have hXconc_le_slice : (X_conc.card : ℝ) ≤ (m : ℝ) * ((slice k).card : ℝ) := by
    have hnat : X_conc.card ≤ m * (slice k).card := by
      calc
        X_conc.card ≤ (Kset.biUnion slice).card := Finset.card_le_card hcover
        _ ≤ ∑ r ∈ Kset, (slice r).card := Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ Kset, (slice k).card := Finset.sum_le_sum fun r hr => hk_max r hr
        _ = Kset.card * (slice k).card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ m * (slice k).card := Nat.mul_le_mul_right _ hKset_card
    exact_mod_cast hnat
  set X_k : Finset (TruncPoly F m) := slice k
  have hXk_sub_X : X_k ⊆ X := by
    intro x hx
    dsimp only [X_k, slice] at hx
    simp only [hkm, ↓reduceDIte] at hx
    exact hsub (Finset.mem_filter.mp hx).1
  have hXk_ge : (D_conc * (m : ℝ))⁻¹ * (X.card : ℝ) ≤ (X_k.card : ℝ) := by
    have h1 : D_conc⁻¹ * (X.card : ℝ) ≤ (m : ℝ) * (X_k.card : ℝ) := hXconc_ge.trans hXconc_le_slice
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hm_pos.le)
    have hL : (m : ℝ)⁻¹ * (D_conc⁻¹ * (X.card : ℝ)) = (D_conc * (m : ℝ))⁻¹ * (X.card : ℝ) := by
      rw [mul_inv]; ring
    have hR : (m : ℝ)⁻¹ * ((m : ℝ) * (X_k.card : ℝ)) = (X_k.card : ℝ) := by
      rw [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
    linarith only [hmul, hL, hR]
  -- Step 2: Extract a j-separated subset S ⊆ X_k at j = k / 2.
  set j : ℕ := k / 2
  have hjk : j ≤ k := Nat.div_le_self k 2
  have hjm : j ≤ m := hjk.trans hkm
  have hj_3 : k ≤ 3 * j := by omega
  have hball_Xk : ∀ y : TruncPoly F j,
      ((X_k.filter (fun x => truncMap hjm x = y)).card : ℝ) ≤
        C_X * q ^ (-t * (j : ℝ)) * (X.card : ℝ) := by
    intro y
    have hle : ((X_k.filter (fun x => truncMap hjm x = y)).card : ℝ) ≤
        ((X.filter (fun x => truncMap hjm x = y)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hXk_sub_X))
    exact hle.trans (hX.2 j hjm y)
  obtain ⟨S, hS_sub_Xk, hXk_le_S, hS_sep⟩ :=
    exists_separated_subset_of_frostman hjm X_k hball_Xk
  -- Step 3: Verify M ≤ |S|, pick T ⊆ S of size M, and apply Bonferroni contradiction.
  let M : ℕ := Nat.ceil (2 * K_bad * q ^ (κ_ν * (k : ℝ)))
  have hqk_ge1 : (1 : ℝ) ≤ q ^ (κ_ν * (k : ℝ)) :=
    Real.one_le_rpow hq_gt1.le (by positivity)
  have hM_le : (M : ℝ) ≤ 3 * K_bad * q ^ (κ_ν * (k : ℝ)) := by
    have hlt : (M : ℝ) < 2 * K_bad * q ^ (κ_ν * (k : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ K_bad * q ^ (κ_ν * (k : ℝ)) := by nlinarith
    linarith
  have hball_pos : 0 < C_X * q ^ (-t * (j : ℝ)) * (X.card : ℝ) :=
    mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hq_pos _)) hX_pos
  have hS_ge_M : M ≤ S.card := by
    suffices hreal : (M : ℝ) ≤ (S.card : ℝ) by exact_mod_cast hreal
    have hexp : 12 * κ_ν * (k₀ : ℝ) ≤ t * (j : ℝ) - κ_ν * (k : ℝ) := by
      have hk0r : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk0
      have hjr : (k : ℝ) ≤ 3 * (j : ℝ) := by exact_mod_cast hj_3
      have h1 : 40 * κ_ν * (j : ℝ) ≤ t * (j : ℝ) :=
        mul_le_mul_of_nonneg_right hκ_le_t (Nat.cast_nonneg j)
      nlinarith
    have hpow : 3 * K_bad * C_X * D_conc * (m : ℝ) ≤ q ^ (t * (j : ℝ) - κ_ν * (k : ℝ)) :=
      hcond1.trans (Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp)
    have hpos3 : 0 < 3 * K_bad * C_X := by nlinarith
    have hsub1 : 3 * K_bad * q ^ (κ_ν * (k : ℝ)) * (C_X * q ^ (-t * (j : ℝ))) ≤
        (D_conc * (m : ℝ))⁻¹ := by
      have hlhs_pos : 0 < 3 * K_bad * q ^ (κ_ν * (k : ℝ)) * (C_X * q ^ (-t * (j : ℝ))) :=
        mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hq_pos _))
          (mul_pos (by linarith) (Real.rpow_pos_of_pos hq_pos _))
      rw [le_inv_comm₀ hlhs_pos (mul_pos hD_conc hm_pos)]
      have hrew : (3 * K_bad * q ^ (κ_ν * (k : ℝ)) * (C_X * q ^ (-t * (j : ℝ))))⁻¹ =
          (3 * K_bad * C_X)⁻¹ * q ^ (t * (j : ℝ) - κ_ν * (k : ℝ)) := by
        have hadd : q ^ (κ_ν * (k : ℝ)) * q ^ (-t * (j : ℝ)) =
            (q ^ (t * (j : ℝ) - κ_ν * (k : ℝ)))⁻¹ := by
          rw [← Real.rpow_add hq_pos, ← Real.rpow_neg hq_pos.le]
          congr 1; ring
        calc
          (3 * K_bad * q ^ (κ_ν * (k : ℝ)) * (C_X * q ^ (-t * (j : ℝ))))⁻¹
              = (3 * K_bad * C_X * (q ^ (κ_ν * (k : ℝ)) * q ^ (-t * (j : ℝ))))⁻¹ := by
                congr 1; ring
          _ = (3 * K_bad * C_X)⁻¹ * (q ^ (κ_ν * (k : ℝ)) * q ^ (-t * (j : ℝ)))⁻¹ :=
                mul_inv _ _
          _ = (3 * K_bad * C_X)⁻¹ * q ^ (t * (j : ℝ) - κ_ν * (k : ℝ)) := by
                rw [hadd, inv_inv]
      rw [hrew, ← div_eq_inv_mul, le_div_iff₀ hpos3]
      linarith only [hpow, show D_conc * (m : ℝ) * (3 * K_bad * C_X) =
        3 * K_bad * C_X * D_conc * (m : ℝ) by ring]
    have hM_prod : (M : ℝ) * (C_X * q ^ (-t * (j : ℝ)) * (X.card : ℝ)) ≤
        (D_conc * (m : ℝ))⁻¹ * (X.card : ℝ) := by
      calc
        (M : ℝ) * (C_X * q ^ (-t * (j : ℝ)) * (X.card : ℝ))
            ≤ (3 * K_bad * q ^ (κ_ν * (k : ℝ))) * (C_X * q ^ (-t * (j : ℝ)) * (X.card : ℝ)) :=
              mul_le_mul_of_nonneg_right hM_le hball_pos.le
        _ = (3 * K_bad * q ^ (κ_ν * (k : ℝ)) * (C_X * q ^ (-t * (j : ℝ)))) * (X.card : ℝ) := by
              ring
        _ ≤ (D_conc * (m : ℝ))⁻¹ * (X.card : ℝ) :=
              mul_le_mul_of_nonneg_right hsub1 hX_pos.le
    have hcomb : (M : ℝ) * (C_X * q ^ (-t * (j : ℝ)) * (X.card : ℝ)) ≤
        (S.card : ℝ) * (C_X * q ^ (-t * (j : ℝ)) * (X.card : ℝ)) := by
      have hcomm : C_X * q ^ (-t * (j : ℝ)) * (X.card : ℝ) * (S.card : ℝ) =
          (S.card : ℝ) * (C_X * q ^ (-t * (j : ℝ)) * (X.card : ℝ)) := mul_comm _ _
      linarith only [hM_prod, hXk_ge, hXk_le_S, hcomm]
    exact le_of_mul_le_mul_right hcomb hball_pos
  obtain ⟨T, hT_sub_S, hT_card⟩ := Finset.exists_subset_card_eq hS_ge_M
  refine bad_conc_bonferroni_contradiction hk₀ hk0 hkm hs₀ ht hK_bad hA hT_card
    (fun x hx x' hx' hne => hS_sep x (hT_sub_S hx) x' (hT_sub_S hx') hne) ?_ hcond2
  intro x hx
  have hx_Xk : x ∈ X_k := hS_sub_Xk (hT_sub_S hx)
  dsimp only [X_k, slice] at hx_Xk
  simp only [hkm, ↓reduceDIte] at hx_Xk
  exact (Finset.mem_filter.mp hx_Xk).2

end Frostman2DAndPreFilter

/-! ## Section 3: Fixed-Shell Möbius Bi-Lipschitz, Frostman Inheritance & Cross-Ratio Trees -/

section MobiusShellFrostmanAndTree

/-- **Sharp Bi-Lipschitz Valuation Bound on Fixed Möbius Valuation Pairs**:
If `polyVal (x₂ - x₁) ≤ r_*`, `x, y ∈ sepDomain x₁ x₂ r_*` lie in the SAME valuation pair
`(polyVal (x - x₁), polyVal (x₂ - x)) = (polyVal (y - x₁), polyVal (x₂ - y))`, and
`mobiusUnit x` agrees with `mobiusUnit y` modulo `t^k` (`k ≤ m - r_*`), then
`k - r_* ≤ polyVal (x - y)`. -/
theorem mobiusUnit_sub_val_bounds {F : Type*} [Field F] [Fintype F]
    {m r_star k : ℕ} (hr : r_star < m) (hk : k ≤ m - r_star)
    {x₁ x₂ x y : TruncPoly F m}
    (hsep12 : polyVal (x₂ - x₁) ≤ r_star)
    (hx : x ∈ sepDomain x₁ x₂ r_star) (hy : y ∈ sepDomain x₁ x₂ r_star)
    (hva : polyVal (x - x₁) = polyVal (y - x₁))
    (hvb : polyVal (x₂ - x) = polyVal (x₂ - y))
    (htrunc : truncMap hk (mobiusUnit r_star hr x₁ x₂ x).val =
      truncMap hk (mobiusUnit r_star hr x₁ x₂ y).val) :
    k - r_star ≤ polyVal (x - y) := by
  by_cases hkr : k ≤ r_star
  · have h0 : k - r_star = 0 := by omega
    rw [h0]
    exact Nat.zero_le _
  have hrk : r_star < k := not_le.mp hkr
  set v_a : ℕ := polyVal (x - x₁)
  set v_b : ℕ := polyVal (x₂ - x)
  have hva_le : v_a ≤ r_star := hx.1
  have hvb_le : v_b ≤ r_star := hx.2
  have hvab_lt : v_a + v_b < m := by omega
  set k' : ℕ := min k (m - (v_a + v_b))
  have hk'_pos : 0 < k' := by dsimp only [k']; omega
  have hk'_le_k : k' ≤ k := min_le_left _ _
  have hk'_le_eff : k' ≤ m - r_star := hk'_le_k.trans hk
  have hvabk'_le : v_a + v_b + k' ≤ m := by dsimp only [k']; omega
  have htr_k' : truncMap hk'_le_eff (mobiusUnit r_star hr x₁ x₂ x).val =
      truncMap hk'_le_eff (mobiusUnit r_star hr x₁ x₂ y).val := by
    have h1 := congrArg (truncMap hk'_le_k) htrunc
    simpa [truncMap_comp] using h1
  let a_x : (TruncPoly F (m - r_star))ˣ :=
    polyUnit (by omega : 0 < m - r_star) (x - x₁) (by omega)
  let b_x : (TruncPoly F (m - r_star))ˣ :=
    polyUnit (by omega : 0 < m - r_star) (x₂ - x) (by omega)
  let a_y : (TruncPoly F (m - r_star))ˣ :=
    polyUnit (by omega : 0 < m - r_star) (y - x₁) (by rw [← hva]; omega)
  let b_y : (TruncPoly F (m - r_star))ˣ :=
    polyUnit (by omega : 0 < m - r_star) (x₂ - y) (by rw [← hvb]; omega)
  have hmx : mobiusUnit r_star hr x₁ x₂ x = a_x * b_x⁻¹ := mobiusUnit_of_mem hr hx
  have hmy : mobiusUnit r_star hr x₁ x₂ y = a_y * b_y⁻¹ := mobiusUnit_of_mem hr hy
  have hunit_eq : truncUnitHom hk'_le_eff (a_x * b_x⁻¹) =
      truncUnitHom hk'_le_eff (a_y * b_y⁻¹) := by
    apply Units.ext
    rw [truncUnitHom_val, truncUnitHom_val, ← hmx, ← hmy]
    exact htr_k'
  have hcross_unit : truncUnitHom hk'_le_eff (a_x * b_y) =
      truncUnitHom hk'_le_eff (a_y * b_x) := by
    have hmul := congrArg (fun u => u * (truncUnitHom hk'_le_eff b_x * truncUnitHom hk'_le_eff b_y))
      hunit_eq
    simp only [map_mul, map_inv] at hmul ⊢
    have hL : truncUnitHom hk'_le_eff a_x * (truncUnitHom hk'_le_eff b_x)⁻¹ *
        (truncUnitHom hk'_le_eff b_x * truncUnitHom hk'_le_eff b_y) =
        truncUnitHom hk'_le_eff a_x * truncUnitHom hk'_le_eff b_y := by
      rw [mul_assoc, ← mul_assoc (truncUnitHom hk'_le_eff b_x)⁻¹, inv_mul_cancel, one_mul]
    have hR : truncUnitHom hk'_le_eff a_y * (truncUnitHom hk'_le_eff b_y)⁻¹ *
        (truncUnitHom hk'_le_eff b_x * truncUnitHom hk'_le_eff b_y) =
        truncUnitHom hk'_le_eff a_y * truncUnitHom hk'_le_eff b_x := by
      rw [mul_comm (truncUnitHom hk'_le_eff b_x), mul_assoc,
        ← mul_assoc (truncUnitHom hk'_le_eff b_y)⁻¹, inv_mul_cancel, one_mul]
    rw [hL, hR] at hmul
    exact hmul
  have hcross_val :
      (truncUnitHom hk'_le_eff a_x).val * (truncUnitHom hk'_le_eff b_y).val =
        (truncUnitHom hk'_le_eff a_y).val * (truncUnitHom hk'_le_eff b_x).val := by
    have h := congrArg Units.val hcross_unit
    simpa [map_mul, Units.val_mul] using h
  have hax_eq : (truncUnitHom hk'_le_eff a_x).val =
      shiftDiv (r := v_a) (k := k') (by omega) (x - x₁) := by
    rw [truncUnitHom_val, polyUnit_val, truncMap_shiftDiv]
  have hbx_eq : (truncUnitHom hk'_le_eff b_x).val =
      shiftDiv (r := v_b) (k := k') (by omega) (x₂ - x) := by
    rw [truncUnitHom_val, polyUnit_val, truncMap_shiftDiv]
  have hay_eq : (truncUnitHom hk'_le_eff a_y).val =
      shiftDiv (r := v_a) (k := k') (by omega) (y - x₁) := by
    ext j
    simp [a_y, truncUnitHom_val, polyUnit_val, shiftDiv, hva, v_a]
  have hby_eq : (truncUnitHom hk'_le_eff b_y).val =
      shiftDiv (r := v_b) (k := k') (by omega) (x₂ - y) := by
    ext j
    simp [b_y, truncUnitHom_val, polyUnit_val, shiftDiv, hvb, v_b]
  have hshift_zero :
      shiftDiv (r := v_a + v_b) (k := k') hvabk'_le ((x₂ - x₁) * (x - y)) = 0 := by
    have h1 : shiftDiv (r := v_a + v_b) (k := k') hvabk'_le ((x - x₁) * (x₂ - y)) =
        (truncUnitHom hk'_le_eff a_x).val * (truncUnitHom hk'_le_eff b_y).val := by
      rw [hax_eq, hby_eq]
      exact shiftDiv_mul_shiftDiv hvabk'_le le_rfl (by rw [← hvb])
    have h2 : shiftDiv (r := v_a + v_b) (k := k') hvabk'_le ((y - x₁) * (x₂ - x)) =
        (truncUnitHom hk'_le_eff a_y).val * (truncUnitHom hk'_le_eff b_x).val := by
      rw [hay_eq, hbx_eq]
      exact shiftDiv_mul_shiftDiv hvabk'_le (by rw [← hva]) le_rfl
    have hring : (x₂ - x₁) * (x - y) = (x - x₁) * (x₂ - y) - (y - x₁) * (x₂ - x) := by ring
    rw [hring, shiftDiv_sub, h1, h2, hcross_val, sub_self]
  have hprod_ge : v_a + v_b + k' ≤ polyVal ((x₂ - x₁) * (x - y)) := by
    rw [le_polyVal_iff hvabk'_le]
    intro i hi
    by_cases hlow : i.1 < v_a + v_b
    · have hring : (x₂ - x₁) * (x - y) = (x - x₁) * (x₂ - y) - (y - x₁) * (x₂ - x) := by ring
      have hv1 : min m (v_a + v_b) ≤ polyVal ((x - x₁) * (x₂ - y)) :=
        le_polyVal_mul le_rfl (by rw [← hvb])
      have hv2 : min m (v_a + v_b) ≤ polyVal ((y - x₁) * (x₂ - x)) :=
        le_polyVal_mul (by rw [← hva]) le_rfl
      have hmin : min m (v_a + v_b) = v_a + v_b := by omega
      rw [hmin] at hv1 hv2
      have hv_ge : v_a + v_b ≤ polyVal ((x₂ - x₁) * (x - y)) := by
        rw [hring]
        exact le_trans (le_min hv1 hv2) (min_le_polyVal_sub _ _)
      exact coeff_eq_zero_of_lt_polyVal (lt_of_lt_of_le hlow hv_ge)
    · have hidx : i.1 - (v_a + v_b) < k' := by omega
      have hc := congrArg (fun p : TruncPoly F k' => p.coeff ⟨i.1 - (v_a + v_b), hidx⟩) hshift_zero
      simp only [shiftDiv_coeff, TruncPoly.zero_coeff] at hc
      have hfin : (⟨v_a + v_b + (i.1 - (v_a + v_b)), by omega⟩ : Fin m) = i :=
        Fin.ext (by dsimp only; omega)
      rwa [hfin] at hc
  by_contra hlt
  have hlt' : polyVal (x - y) < k - r_star := not_le.mp hlt
  have hsum_lt_k : polyVal (x₂ - x₁) + polyVal (x - y) < k := by omega
  have hsum_lt_m : polyVal (x₂ - x₁) + polyVal (x - y) < m := by omega
  have hmul_eq := polyVal_mul_eq_add hsum_lt_m
  have hk_le_vabk' : k ≤ v_a + v_b + k' := by dsimp only [k']; omega
  omega

/-- **Fixed-Shell Möbius Frostman Inheritance & Quotient Tree Pullback**:
Let `S ⊆ X` lie in a fixed valuation pair `(v_a, v_b)` inside `sepDomain x₁ x₂ r_*` with
`polyVal (x₂ - x₁) ≤ r_*`, where `X` is `(t, C_X)`-Frostman (`0 ≤ t`), `|X| ≤ D_S * |S|`,
and `x₃ ∈ S`. Setting `u_of x := mobiusUnit x * (mobiusUnit x₃)⁻¹` and `V := S.image u_of`:
1. `V.Nonempty`,
2. `|S| ≤ q^{2 r_*} * |V|`,
3. `pushProjUnit hk (uniformMeasure V) y ≤ C_X * D_S * q^{2 r_* + t r_*} * q^{-t k}` for all
   `k ≤ m - r_*` and `y : (TruncPoly F k)ˣ`,
4. For any `B : Finset (TruncPoly F (m - r_*))ˣ` satisfying `isQuotientTwistedTree d E γ L B`,
   its pullback `S_B := S.filter (fun x => u_of x ∈ B)` satisfies
   `isProjCrossRatioTree d E γ L r_* hr x₁ x₂ S_B` and
   `∑ u ∈ B, uniformMeasure V u ≤ q^{2 r_*} * (|S_B| / |S|)`. -/
theorem mobius_shell_frostman_and_tree {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m r_star : ℕ} (hr : r_star < m)
    {x₁ x₂ : TruncPoly F m} (hsep12 : polyVal (x₂ - x₁) ≤ r_star)
    {t C_X D_S : ℝ} (ht : 0 ≤ t) (hD_S : 0 < D_S)
    {X S : Finset (TruncPoly F m)}
    (hX : IsFrostmanFinset t C_X X) (hS_sub : S ⊆ X)
    (hS_dense : (X.card : ℝ) ≤ D_S * (S.card : ℝ))
    {v_a v_b : ℕ} (hva_le : v_a ≤ r_star) (hvb_le : v_b ≤ r_star)
    (hS_shell : ∀ x ∈ S, polyVal (x - x₁) = v_a ∧ polyVal (x₂ - x) = v_b)
    {x₃ : TruncPoly F m} (hx₃ : x₃ ∈ S) :
    let u_of : TruncPoly F m → (TruncPoly F (m - r_star))ˣ := fun x =>
      mobiusUnit r_star hr x₁ x₂ x * (mobiusUnit r_star hr x₁ x₂ x₃)⁻¹
    let V : Finset (TruncPoly F (m - r_star))ˣ := S.image u_of
    V.Nonempty ∧
    (S.card : ℝ) ≤ (Fintype.card F : ℝ) ^ (2 * r_star) * (V.card : ℝ) ∧
    (∀ (k : ℕ) (hk : k ≤ m - r_star) (y : (TruncPoly F k)ˣ),
      pushProjUnit hk (uniformMeasure V) y ≤
        C_X * D_S * (Fintype.card F : ℝ) ^ (2 * (r_star : ℝ) + t * (r_star : ℝ)) *
          (Fintype.card F : ℝ) ^ (-t * (k : ℝ))) ∧
    (∀ (d : ℕ) (E : Subfield F) (γ : Fˣ) (L : ℕ)
      (B : Finset (TruncPoly F (m - r_star))ˣ),
      isQuotientTwistedTree d E γ L B →
      let S_B : Finset (TruncPoly F m) := S.filter (fun x => u_of x ∈ B)
      isProjCrossRatioTree d E γ L r_star hr x₁ x₂ S_B ∧
      ∑ u ∈ B, uniformMeasure V u ≤
        (Fintype.card F : ℝ) ^ (2 * r_star) * ((S_B.card : ℝ) / (S.card : ℝ))) := by
  intro u_of V
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_gt1 : (1 : ℝ) < q := by
    dsimp only [q]
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  have hq_pos : 0 < q := by linarith
  have hCX_ge1 : 1 ≤ C_X := isFrostmanFinset_C_ge_one hX
  have hS_ne : S.Nonempty := ⟨x₃, hx₃⟩
  have hV_ne : V.Nonempty := hS_ne.image u_of
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hV_pos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hV_ne.card_pos
  have hS_sep : ∀ x ∈ S, x ∈ sepDomain x₁ x₂ r_star := fun x hx =>
    ⟨(hS_shell x hx).1.le.trans hva_le, (hS_shell x hx).2.le.trans hvb_le⟩
  -- Part (a): Fiber bound |S| ≤ q^{2 r_*} |V|.
  have hS_le_V : (S.card : ℝ) ≤ q ^ (2 * r_star) * (V.card : ℝ) := by
    have hnat : S.card ≤ Fintype.card F ^ (2 * r_star) * V.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := u_of) (t := V)
        (fun x hx => Finset.mem_image_of_mem _ hx)]
      calc
        ∑ v ∈ V, (S.filter (fun x => u_of x = v)).card
            ≤ ∑ _v ∈ V, Fintype.card F ^ (2 * r_star) := by
              refine Finset.sum_le_sum fun v _ => ?_
              by_cases hne : (S.filter (fun x => u_of x = v)).Nonempty
              · obtain ⟨x₀, hx₀⟩ := hne
                have hx₀S : x₀ ∈ S := (Finset.mem_filter.mp hx₀).1
                have hx₀v : u_of x₀ = v := (Finset.mem_filter.mp hx₀).2
                have hsub_ball : S.filter (fun x => u_of x = v) ⊆
                    Finset.univ.filter (fun a : TruncPoly F m =>
                      truncMap (Nat.sub_le m (2 * r_star)) a =
                        truncMap (Nat.sub_le m (2 * r_star)) x₀) := by
                  intro x hx
                  have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
                  have hxv : u_of x = v := (Finset.mem_filter.mp hx).2
                  have hmob_eq : mobiusUnit r_star hr x₁ x₂ x = mobiusUnit r_star hr x₁ x₂ x₀ :=
                    mul_right_cancel (hxv.trans hx₀v.symm)
                  have htr : truncMap (le_rfl : m - r_star ≤ m - r_star)
                      (mobiusUnit r_star hr x₁ x₂ x).val =
                      truncMap (le_rfl : m - r_star ≤ m - r_star)
                      (mobiusUnit r_star hr x₁ x₂ x₀).val := by rw [hmob_eq]
                  have hval := mobiusUnit_sub_val_bounds hr le_rfl hsep12
                    (hS_sep x hxS) (hS_sep x₀ hx₀S)
                    ((hS_shell x hxS).1.trans (hS_shell x₀ hx₀S).1.symm)
                    ((hS_shell x hxS).2.trans (hS_shell x₀ hx₀S).2.symm) htr
                  have hval2 : m - 2 * r_star ≤ polyVal (x - x₀) := by omega
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (truncMap_eq_iff_le_polyVal (Nat.sub_le m (2 * r_star)) x x₀).mpr hval2⟩
                calc
                  (S.filter (fun x => u_of x = v)).card
                      ≤ (Finset.univ.filter (fun a : TruncPoly F m =>
                          truncMap (Nat.sub_le m (2 * r_star)) a =
                            truncMap (Nat.sub_le m (2 * r_star)) x₀)).card :=
                        Finset.card_le_card hsub_ball
                  _ = Fintype.card F ^ (m - (m - 2 * r_star)) :=
                        card_truncMap_fiber (Nat.sub_le m (2 * r_star)) _
                  _ ≤ Fintype.card F ^ (2 * r_star) :=
                        Nat.pow_le_pow_right (Fintype.card_pos_iff.mpr ⟨0⟩) (by omega)
              · have hemp : S.filter (fun x => u_of x = v) = ∅ :=
                  Finset.not_nonempty_iff_eq_empty.mp hne
                rw [hemp, Finset.card_empty]
                exact Nat.zero_le _
        _ = V.card * Fintype.card F ^ (2 * r_star) := by rw [Finset.sum_const, smul_eq_mul]
        _ = Fintype.card F ^ (2 * r_star) * V.card := mul_comm _ _
    dsimp only [q]
    exact_mod_cast hnat
  -- Part (b): Frostman non-concentration on V.
  have hV_frost : ∀ (k : ℕ) (hk : k ≤ m - r_star) (y : (TruncPoly F k)ˣ),
      pushProjUnit hk (uniformMeasure V) y ≤
        C_X * D_S * q ^ (2 * (r_star : ℝ) + t * (r_star : ℝ)) * q ^ (-t * (k : ℝ)) := by
    intro k hk y
    rw [pushProjUnit_uniformMeasure]
    set S_y : Finset (TruncPoly F m) := S.filter (fun x => truncUnitHom hk (u_of x) = y)
    have hVy_le_Sy : ((V.filter (fun u => truncUnitHom hk u = y)).card : ℝ) ≤ (S_y.card : ℝ) := by
      have hsub : V.filter (fun u => truncUnitHom hk u = y) ⊆ S_y.image u_of := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huV, huy⟩
        rcases Finset.mem_image.mp huV with ⟨x, hxS, rfl⟩
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, huy⟩, rfl⟩
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    by_cases hSy_ne : S_y.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hSy_ne
      have hx₀S : x₀ ∈ S := (Finset.mem_filter.mp hx₀).1
      have hx₀y : truncUnitHom hk (u_of x₀) = y := (Finset.mem_filter.mp hx₀).2
      have hSy_sub_ball : S_y ⊆
          X.filter (fun a => truncMap (by omega : k - r_star ≤ m) a =
            truncMap (by omega : k - r_star ≤ m) x₀) := by
        intro x hx
        have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
        have hxy : truncUnitHom hk (u_of x) = y := (Finset.mem_filter.mp hx).2
        have htr_u : truncUnitHom hk (u_of x) = truncUnitHom hk (u_of x₀) := hxy.trans hx₀y.symm
        have htr_mob : truncUnitHom hk (mobiusUnit r_star hr x₁ x₂ x) =
            truncUnitHom hk (mobiusUnit r_star hr x₁ x₂ x₀) := by
          dsimp only [u_of] at htr_u
          simp only [map_mul, map_inv] at htr_u
          exact mul_right_cancel htr_u
        have htr_val : truncMap hk (mobiusUnit r_star hr x₁ x₂ x).val =
            truncMap hk (mobiusUnit r_star hr x₁ x₂ x₀).val := by
          have := congrArg Units.val htr_mob
          simpa [truncUnitHom_val] using this
        have hval := mobiusUnit_sub_val_bounds hr hk hsep12
          (hS_sep x hxS) (hS_sep x₀ hx₀S)
          ((hS_shell x hxS).1.trans (hS_shell x₀ hx₀S).1.symm)
          ((hS_shell x hxS).2.trans (hS_shell x₀ hx₀S).2.symm) htr_val
        exact Finset.mem_filter.mpr ⟨hS_sub hxS,
          (truncMap_eq_iff_le_polyVal (by omega : k - r_star ≤ m) x x₀).mpr hval⟩
      have hSy_bound : (S_y.card : ℝ) ≤
          C_X * q ^ (-t * ((k - r_star : ℕ) : ℝ)) * (X.card : ℝ) :=
        (Nat.cast_le.mpr (Finset.card_le_card hSy_sub_ball)).trans
          (hX.2 (k - r_star) (by omega) _)
      have hexp_le : -t * ((k - r_star : ℕ) : ℝ) ≤ t * (r_star : ℝ) + -t * (k : ℝ) := by
        have hsub_ge : (k : ℝ) - (r_star : ℝ) ≤ ((k - r_star : ℕ) : ℝ) := by
          by_cases hkr : r_star ≤ k
          · rw [Nat.cast_sub hkr]
          · have h0 : k - r_star = 0 := by omega
            have hlt : (k : ℝ) < (r_star : ℝ) := Nat.cast_lt.mpr (not_le.mp hkr)
            rw [h0, Nat.cast_zero]; linarith
        nlinarith
      have hq_exp : q ^ (-t * ((k - r_star : ℕ) : ℝ)) ≤
          q ^ (t * (r_star : ℝ)) * q ^ (-t * (k : ℝ)) := by
        rw [← Real.rpow_add hq_pos]
        exact Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp_le
      have hX_over_V : (X.card : ℝ) / (V.card : ℝ) ≤ D_S * q ^ (2 * r_star) := by
        rw [div_le_iff₀ hV_pos]
        calc
          (X.card : ℝ) ≤ D_S * (S.card : ℝ) := hS_dense
          _ ≤ D_S * (q ^ (2 * r_star) * (V.card : ℝ)) := by gcongr
          _ = D_S * q ^ (2 * r_star) * (V.card : ℝ) := by ring
      have hpow_comb : q ^ (2 * r_star) * q ^ (t * (r_star : ℝ)) =
          q ^ (2 * (r_star : ℝ) + t * (r_star : ℝ)) := by
        rw [← Real.rpow_natCast q (2 * r_star), ← Real.rpow_add hq_pos]
        congr 1; push_cast; ring
      calc
        ((V.filter (fun u => truncUnitHom hk u = y)).card : ℝ) / (V.card : ℝ)
            ≤ (S_y.card : ℝ) / (V.card : ℝ) := by gcongr
        _ ≤ (C_X * q ^ (-t * ((k - r_star : ℕ) : ℝ)) * (X.card : ℝ)) / (V.card : ℝ) := by gcongr
        _ = C_X * q ^ (-t * ((k - r_star : ℕ) : ℝ)) * ((X.card : ℝ) / (V.card : ℝ)) := by ring
        _ ≤ C_X * (q ^ (t * (r_star : ℝ)) * q ^ (-t * (k : ℝ))) * (D_S * q ^ (2 * r_star)) := by
              have hC_nn : 0 ≤ C_X := by linarith
              have hq1_nn : 0 ≤ q ^ (-t * ((k - r_star : ℕ) : ℝ)) := Real.rpow_nonneg hq_pos.le _
              have hq2_nn : 0 ≤ q ^ (t * (r_star : ℝ)) * q ^ (-t * (k : ℝ)) := by positivity
              have hXV_nn : 0 ≤ (X.card : ℝ) / (V.card : ℝ) := by positivity
              have h1 : C_X * q ^ (-t * ((k - r_star : ℕ) : ℝ)) ≤
                  C_X * (q ^ (t * (r_star : ℝ)) * q ^ (-t * (k : ℝ))) :=
                mul_le_mul_of_nonneg_left hq_exp hC_nn
              exact mul_le_mul h1 hX_over_V hXV_nn (mul_nonneg hC_nn hq2_nn)
        _ = C_X * D_S * (q ^ (2 * r_star) * q ^ (t * (r_star : ℝ))) * q ^ (-t * (k : ℝ)) := by
              ring
        _ = C_X * D_S * q ^ (2 * (r_star : ℝ) + t * (r_star : ℝ)) * q ^ (-t * (k : ℝ)) := by
              rw [hpow_comb]
    · have hemp : S_y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSy_ne
      rw [hemp, Finset.card_empty, Nat.cast_zero] at hVy_le_Sy
      have hzero : ((V.filter (fun u => truncUnitHom hk u = y)).card : ℝ) / (V.card : ℝ) ≤ 0 := by
        exact div_nonpos_of_nonpos_of_nonneg hVy_le_Sy hV_pos.le
      exact hzero.trans (by positivity)
  -- Part (c): Quotient twisted-tree pullback and mass bound.
  refine ⟨hV_ne, hS_le_V, hV_frost, fun d E γ L B hB => ?_⟩
  intro S_B
  have hSB_sub_S : S_B ⊆ S := Finset.filter_subset _ _
  have htree_SB : isProjCrossRatioTree d E γ L r_star hr x₁ x₂ S_B := by
    refine ⟨fun x hx => hS_sep x (hSB_sub_S hx), fun x hx y hy => ?_, ?_⟩
    · rw [(hS_shell x (hSB_sub_S hx)).1, (hS_shell y (hSB_sub_S hy)).1,
        (hS_shell x (hSB_sub_S hx)).2, (hS_shell y (hSB_sub_S hy)).2]
    · set c : (TruncPoly F (m - r_star))ˣ := mobiusUnit r_star hr x₁ x₂ x₃
      have himg_eq : S_B.image (mobiusUnit r_star hr x₁ x₂) =
          (S_B.image u_of).image (fun u => c * u) := by
        ext w
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨u_of x, ⟨x, hx, rfl⟩, ?_⟩
          dsimp only [u_of, c]
          rw [mul_comm (mobiusUnit r_star hr x₁ x₂ x₃), mul_assoc, inv_mul_cancel, mul_one]
        · rintro ⟨u, ⟨x, hx, rfl⟩, rfl⟩
          refine ⟨x, hx, ?_⟩
          dsimp only [u_of, c]
          rw [mul_comm (mobiusUnit r_star hr x₁ x₂ x₃), mul_assoc, inv_mul_cancel, mul_one]
      have hsub_B : S_B.image u_of ⊆ B := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
        exact (Finset.mem_filter.mp hx).2
      have hQ_sub : isQuotientTwistedTree d E γ L (S_B.image u_of) := by
        refine isTwistedValuationTree_mono ?_ hB
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨⟨u, v⟩, huv, rfl⟩
        rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
        exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hsub_B hu, hsub_B hv⟩, rfl⟩
      rw [himg_eq]
      exact (isQuotientTwistedTree_unit_mul_iff d E γ L c (S_B.image u_of)).mpr hQ_sub
  have hmass_SB : ∑ u ∈ B, uniformMeasure V u ≤ q ^ (2 * r_star) * ((S_B.card : ℝ) / (S.card : ℝ)) := by
    rw [sum_subset_uniformMeasure]
    have hBV_le_SB : ((B ∩ V).card : ℝ) ≤ (S_B.card : ℝ) := by
      have hsub : B ∩ V ⊆ S_B.image u_of := by
        intro u hu
        rcases Finset.mem_inter.mp hu with ⟨huB, huV⟩
        rcases Finset.mem_image.mp huV with ⟨x, hxS, rfl⟩
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, huB⟩, rfl⟩
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    have hinv_le : (V.card : ℝ)⁻¹ ≤ q ^ (2 * r_star) * (S.card : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ hV_pos]
      have hmul : (S.card : ℝ) ≤ q ^ (2 * r_star) * (V.card : ℝ) := hS_le_V
      have hdiv := div_le_div_of_nonneg_right hmul hS_pos.le
      rw [div_self hS_pos.ne'] at hdiv
      have hrew : q ^ (2 * r_star) * (V.card : ℝ) / (S.card : ℝ) =
          q ^ (2 * r_star) / (S.card : ℝ) * (V.card : ℝ) := by ring
      linarith only [hdiv, hrew]
    calc
      ((B ∩ V).card : ℝ) / (V.card : ℝ)
          = ((B ∩ V).card : ℝ) * (V.card : ℝ)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (S_B.card : ℝ) * (q ^ (2 * r_star) * (S.card : ℝ)⁻¹) :=
            mul_le_mul hBV_le_SB hinv_le (by positivity) (Nat.cast_nonneg _)
      _ = q ^ (2 * r_star) * ((S_B.card : ℝ) / (S.card : ℝ)) := by
            rw [div_eq_mul_inv]; ring
  exact ⟨htree_SB, hmass_SB⟩

end MobiusShellFrostmanAndTree

/-! ## Section 4: Coordinate-Change Algebraic Identity in `TruncPoly F (m - r_*)` -/

section CoordinateChangeIdentity

/-- Linear coordinate change `z ↦ (projDir x₁ z, projDir x₂ z)` on `TruncPoly F m × TruncPoly F m`. -/
def coordChange {F : Type*} [CommRing F] {m : ℕ}
    (x₁ x₂ : TruncPoly F m) (z : TruncPoly F m × TruncPoly F m) :
    TruncPoly F m × TruncPoly F m :=
  (projDir x₁ z, projDir x₂ z)

/-- Exact fiber bound for `coordChange x₁ x₂`: if `polyVal (x₂ - x₁) ≤ r_*`, then every fiber
has cardinality at most `|F|^{r_*}`. -/
theorem coordChange_fiber_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m r_star : ℕ} (hr : r_star ≤ m)
    {x₁ x₂ : TruncPoly F m} (hsep : polyVal (x₂ - x₁) ≤ r_star)
    (w : TruncPoly F m × TruncPoly F m) :
    (Finset.univ.filter (fun z : TruncPoly F m × TruncPoly F m =>
      coordChange x₁ x₂ z = w)).card ≤ Fintype.card F ^ r_star := by
  set fib : Finset (TruncPoly F m × TruncPoly F m) :=
    Finset.univ.filter (fun z => coordChange x₁ x₂ z = w)
  by_cases hne : fib.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    have hz₀w : coordChange x₁ x₂ z₀ = w := (Finset.mem_filter.mp hz₀).2
    have hle_ball : fib.card ≤
        (Finset.univ.filter (fun a : TruncPoly F m =>
          truncMap (Nat.sub_le m r_star) a = truncMap (Nat.sub_le m r_star) z₀.2)).card := by
      refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
      · intro z hz
        have hzw : coordChange x₁ x₂ z = w := (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
        have hEq := hzw.trans hz₀w.symm
        have h1 : z.1 + x₁ * z.2 = z₀.1 + x₁ * z₀.2 := (Prod.mk.inj hEq).1
        have h2 : z.1 + x₂ * z.2 = z₀.1 + x₂ * z₀.2 := (Prod.mk.inj hEq).2
        have hmul0 : (x₂ - x₁) * (z.2 - z₀.2) = 0 := by
          calc
            (x₂ - x₁) * (z.2 - z₀.2)
                = ((z.1 + x₂ * z.2) - (z₀.1 + x₂ * z₀.2)) -
                    ((z.1 + x₁ * z.2) - (z₀.1 + x₁ * z₀.2)) := by ring
            _ = 0 := by rw [h1, h2]; ring
        have hz2_val : m - r_star ≤ polyVal (z.2 - z₀.2) := by
          by_contra hlt
          have hlt' : polyVal (z.2 - z₀.2) < m - r_star := not_le.mp hlt
          have hsum_lt : polyVal (x₂ - x₁) + polyVal (z.2 - z₀.2) < m := by omega
          have hmul_val := polyVal_mul_eq_add hsum_lt
          rw [hmul0, polyVal_zero] at hmul_val
          omega
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (truncMap_eq_iff_le_polyVal (Nat.sub_le m r_star) z.2 z₀.2).mpr hz2_val⟩)
      · intro z₁ hz₁ z₂ hz₂ h2eq
        have h1w : coordChange x₁ x₂ z₁ = w := (Finset.mem_filter.mp (Finset.mem_coe.mp hz₁)).2
        have h2w : coordChange x₁ x₂ z₂ = w := (Finset.mem_filter.mp (Finset.mem_coe.mp hz₂)).2
        have hEq := h1w.trans h2w.symm
        have hfirst : z₁.1 + x₁ * z₁.2 = z₂.1 + x₁ * z₂.2 := (Prod.mk.inj hEq).1
        rw [h2eq] at hfirst
        exact Prod.ext (add_right_cancel hfirst) h2eq
    rw [card_truncMap_fiber (Nat.sub_le m r_star)] at hle_ball
    have hsub : m - (m - r_star) = r_star := by omega
    rwa [hsub] at hle_ball
  · have hemp : fib = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

/-- Image cardinality lower bound for `coordChange x₁ x₂`:
`|A_sub| ≤ |F|^{r_*} * |A_sub.image (coordChange x₁ x₂)|`. -/
theorem coordChange_card_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m r_star : ℕ} (hr : r_star ≤ m)
    {x₁ x₂ : TruncPoly F m} (hsep : polyVal (x₂ - x₁) ≤ r_star)
    (A_sub : Finset (TruncPoly F m × TruncPoly F m)) :
    (A_sub.card : ℝ) ≤
      (Fintype.card F : ℝ) ^ r_star * ((A_sub.image (coordChange x₁ x₂)).card : ℝ) := by
  have hnat : A_sub.card ≤ Fintype.card F ^ r_star * (A_sub.image (coordChange x₁ x₂)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := coordChange x₁ x₂)
      (t := A_sub.image (coordChange x₁ x₂)) (fun z hz => Finset.mem_image_of_mem _ hz)]
    calc
      ∑ w ∈ A_sub.image (coordChange x₁ x₂),
          (A_sub.filter (fun z => coordChange x₁ x₂ z = w)).card
          ≤ ∑ _w ∈ A_sub.image (coordChange x₁ x₂), Fintype.card F ^ r_star := by
            refine Finset.sum_le_sum fun w _ => ?_
            exact (Finset.card_le_card
              (Finset.filter_subset_filter _ (Finset.subset_univ A_sub))).trans
              (coordChange_fiber_le hr hsep w)
      _ = (A_sub.image (coordChange x₁ x₂)).card * Fintype.card F ^ r_star := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = Fintype.card F ^ r_star * (A_sub.image (coordChange x₁ x₂)).card := mul_comm _ _
  exact_mod_cast hnat

/-- **Exact Coordinate-Change Projection Identity in `TruncPoly F (m - r_*)`**:
For `θ ∈ sepDomain x₁ x₂ r_*` with `v_b := polyVal (x₂ - θ) ≤ polyVal (θ - x₁) =: v_a`,
setting `Δv := v_a - v_b` and `λ_θ := tPow Δv * (mobiusUnit r_* hr x₁ x₂ θ).val`:
`truncMap (projDir x₁ z) + λ_θ * truncMap (projDir x₂ z) =
  (polyUnit (x₂ - θ))⁻¹.val * shiftDiv v_b ((x₂ - x₁) * projDir θ z)`
for EVERY `z : TruncPoly F m × TruncPoly F m`. -/
theorem coordChange_proj_identity {F : Type*} [Field F] [Fintype F]
    {m r_star : ℕ} (hr : r_star < m)
    {x₁ x₂ θ : TruncPoly F m} (hθ : θ ∈ sepDomain x₁ x₂ r_star)
    (hvb_le : polyVal (x₂ - θ) ≤ polyVal (θ - x₁))
    (z : TruncPoly F m × TruncPoly F m) :
    let Δv : ℕ := polyVal (θ - x₁) - polyVal (x₂ - θ)
    let lam_θ : TruncPoly F (m - r_star) := tPow Δv * (mobiusUnit r_star hr x₁ x₂ θ).val
    truncMap (Nat.sub_le m r_star) (projDir x₁ z) +
      lam_θ * truncMap (Nat.sub_le m r_star) (projDir x₂ z) =
      (polyUnit (by omega : 0 < m - r_star) (x₂ - θ) (by have := hθ.2; omega))⁻¹.val *
        shiftDiv (r := polyVal (x₂ - θ)) (k := m - r_star) (by have := hθ.2; omega)
          ((x₂ - x₁) * projDir θ z) := by
  intro Δv lam_θ
  set v_a : ℕ := polyVal (θ - x₁)
  set v_b : ℕ := polyVal (x₂ - θ)
  set a_u : (TruncPoly F (m - r_star))ˣ :=
    polyUnit (by omega : 0 < m - r_star) (θ - x₁) (by have := hθ.1; omega)
  set b_u : (TruncPoly F (m - r_star))ˣ :=
    polyUnit (by omega : 0 < m - r_star) (x₂ - θ) (by have := hθ.2; omega)
  have hmob : (mobiusUnit r_star hr x₁ x₂ θ).val = a_u.val * b_u⁻¹.val := by
    rw [mobiusUnit_of_mem hr hθ, Units.val_mul]
  have htPow_au : tPow Δv * a_u.val =
      shiftDiv (r := v_b) (k := m - r_star) (by have := hθ.2; omega) (θ - x₁) := by
    ext k
    rw [tPow_mul_coeff, shiftDiv_coeff]
    by_cases hk : Δv ≤ k.1
    · simp only [hk, ↓reduceDIte, a_u, polyUnit_val, shiftDiv_coeff]
      congr 1
      apply Fin.ext
      dsimp only [Δv, v_a, v_b]
      omega
    · simp only [hk, ↓reduceDIte]
      have hlt : v_b + k.1 < polyVal (θ - x₁) := by
        dsimp only [Δv, v_a, v_b] at hk ⊢
        omega
      exact (coeff_eq_zero_of_lt_polyVal hlt).symm
  have hmul_bu : b_u.val * (truncMap (Nat.sub_le m r_star) (projDir x₁ z) +
      lam_θ * truncMap (Nat.sub_le m r_star) (projDir x₂ z)) =
      shiftDiv (r := v_b) (k := m - r_star) (by have := hθ.2; omega)
        ((x₂ - x₁) * projDir θ z) := by
    have hbu_lam : b_u.val * lam_θ = tPow Δv * a_u.val := by
      dsimp only [lam_θ]
      rw [hmob]
      calc
        b_u.val * (tPow Δv * (a_u.val * b_u⁻¹.val))
            = tPow Δv * a_u.val * (b_u.val * b_u⁻¹.val) := by ring
        _ = tPow Δv * a_u.val := by rw [Units.mul_inv, mul_one]
    have hterm1 : b_u.val * truncMap (Nat.sub_le m r_star) (projDir x₁ z) =
        shiftDiv (r := v_b) (k := m - r_star) (by have := hθ.2; omega)
          ((x₂ - θ) * projDir x₁ z) := by
      rw [← shiftDiv_zero_eq_truncMap (Nat.sub_le m r_star) (projDir x₁ z)]
      have hmul := shiftDiv_mul_shiftDiv (r₁ := v_b) (r₂ := 0) (k := m - r_star)
        (by have := hθ.2; omega) (a := x₂ - θ) (b := projDir x₁ z) le_rfl (Nat.zero_le _)
      simpa [b_u, polyUnit_val] using hmul.symm
    have hterm2 : (tPow Δv * a_u.val) * truncMap (Nat.sub_le m r_star) (projDir x₂ z) =
        shiftDiv (r := v_b) (k := m - r_star) (by have := hθ.2; omega)
          ((θ - x₁) * projDir x₂ z) := by
      rw [htPow_au, ← shiftDiv_zero_eq_truncMap (Nat.sub_le m r_star) (projDir x₂ z)]
      have hmul := shiftDiv_mul_shiftDiv (r₁ := v_b) (r₂ := 0) (k := m - r_star)
        (by have := hθ.2; omega) (a := θ - x₁) (b := projDir x₂ z) hvb_le (Nat.zero_le _)
      simpa using hmul.symm
    have hpoly : (x₂ - θ) * projDir x₁ z + (θ - x₁) * projDir x₂ z =
        (x₂ - x₁) * projDir θ z := by
      simp only [projDir]
      ring
    calc
      b_u.val * (truncMap (Nat.sub_le m r_star) (projDir x₁ z) +
          lam_θ * truncMap (Nat.sub_le m r_star) (projDir x₂ z))
          = b_u.val * truncMap (Nat.sub_le m r_star) (projDir x₁ z) +
              (b_u.val * lam_θ) * truncMap (Nat.sub_le m r_star) (projDir x₂ z) := by ring
      _ = b_u.val * truncMap (Nat.sub_le m r_star) (projDir x₁ z) +
            (tPow Δv * a_u.val) * truncMap (Nat.sub_le m r_star) (projDir x₂ z) := by rw [hbu_lam]
      _ = shiftDiv (r := v_b) (k := m - r_star) (by have := hθ.2; omega)
            ((x₂ - θ) * projDir x₁ z) +
          shiftDiv (r := v_b) (k := m - r_star) (by have := hθ.2; omega)
            ((θ - x₁) * projDir x₂ z) := by rw [hterm1, hterm2]
      _ = shiftDiv (r := v_b) (k := m - r_star) (by have := hθ.2; omega)
            ((x₂ - x₁) * projDir θ z) := by rw [← shiftDiv_add, hpoly]
  calc
    truncMap (Nat.sub_le m r_star) (projDir x₁ z) +
        lam_θ * truncMap (Nat.sub_le m r_star) (projDir x₂ z)
        = (b_u⁻¹.val * b_u.val) * (truncMap (Nat.sub_le m r_star) (projDir x₁ z) +
            lam_θ * truncMap (Nat.sub_le m r_star) (projDir x₂ z)) := by
          rw [Units.inv_mul, one_mul]
    _ = b_u⁻¹.val * (b_u.val * (truncMap (Nat.sub_le m r_star) (projDir x₁ z) +
          lam_θ * truncMap (Nat.sub_le m r_star) (projDir x₂ z))) := by ring
    _ = b_u⁻¹.val * shiftDiv (r := v_b) (k := m - r_star) (by have := hθ.2; omega)
          ((x₂ - x₁) * projDir θ z) := by rw [hmul_bu]

/-- **Zero-Loss Image Cardinality Bound from `coordChange_proj_identity`**:
For any `G_sub : Finset (TruncPoly F m × TruncPoly F m)`,
`|(G_sub.image (z ↦ truncMap (projDir x₁ z) + lam_θ * truncMap (projDir x₂ z)))| ≤ |(G_sub.image (projDir θ))|`. -/
theorem coordChange_proj_image_card_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m r_star : ℕ} (hr : r_star < m)
    {x₁ x₂ θ : TruncPoly F m} (hθ : θ ∈ sepDomain x₁ x₂ r_star)
    (hvb_le : polyVal (x₂ - θ) ≤ polyVal (θ - x₁))
    (G_sub : Finset (TruncPoly F m × TruncPoly F m)) :
    let Δv : ℕ := polyVal (θ - x₁) - polyVal (x₂ - θ)
    let lam_θ : TruncPoly F (m - r_star) := tPow Δv * (mobiusUnit r_star hr x₁ x₂ θ).val
    (G_sub.image (fun z =>
      truncMap (Nat.sub_le m r_star) (projDir x₁ z) +
        lam_θ * truncMap (Nat.sub_le m r_star) (projDir x₂ z))).card ≤
      (G_sub.image (projDir θ)).card := by
  intro Δv lam_θ
  let f : TruncPoly F m → TruncPoly F (m - r_star) := fun w =>
    (polyUnit (by omega : 0 < m - r_star) (x₂ - θ) (by have := hθ.2; omega))⁻¹.val *
      shiftDiv (r := polyVal (x₂ - θ)) (k := m - r_star) (by have := hθ.2; omega)
        ((x₂ - x₁) * w)
  have hEq :
      G_sub.image (fun z =>
        truncMap (Nat.sub_le m r_star) (projDir x₁ z) +
          lam_θ * truncMap (Nat.sub_le m r_star) (projDir x₂ z)) =
        (G_sub.image (projDir θ)).image f := by
    rw [Finset.image_image]
    refine Finset.image_congr fun z _ => ?_
    exact coordChange_proj_identity hr hθ hvb_le z
  rw [hEq]
  exact Finset.card_image_le

/-- Bridge between `tPow Δv * u.val` and `BabyProjection.tMul`:
for `Δv < m'` and `u : (TruncPoly F m')ˣ`,
`tPow Δv * u.val = tMul Δv hΔ (truncUnitHom (Nat.sub_le m' Δv) u)`. -/
lemma tPow_mul_unit_eq_tMul {F : Type*} [CommRing F] {m' Δv : ℕ} (hΔ : Δv < m')
    (u : (TruncPoly F m')ˣ) :
    tPow Δv * u.val = tMul Δv hΔ (truncUnitHom (Nat.sub_le m' Δv) u) := by
  ext k
  rw [tPow_mul_coeff, tMul]
  by_cases hk : Δv ≤ k.1
  · simp only [hk, ↓reduceDIte]
    rw [mulShift_coeff_of_le (by omega : Δv + (m' - Δv) = m') _ hk, truncUnitHom_val,
      truncMap_coeff]
  · simp only [hk, ↓reduceDIte]
    exact (mulShift_coeff_of_lt (by omega : Δv + (m' - Δv) = m') _ (not_le.mp hk)).symm

end CoordinateChangeIdentity

end CharpProjections
