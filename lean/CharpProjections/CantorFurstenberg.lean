module

public import CharpProjections.BourgainProjection

/-!
# Unconditional Sub-Half Cantor Projections and Finite-Ring Furstenberg Sets over `𝔽_q[[t]] / (t^m)`

This module wires the unconditional regular-branching projective tree pruning of
`CharpProjections.LocalSimilitudePruning` (`cantor_strong_proj_tree_pruning`) into the
explicit-depth discretized Bourgain projection theorem of `CharpProjections.BourgainProjection`
(`discretized_bourgain_projection_explicit_deltaP`), establishing:

1. `cantorFinset_isFrostman`: exact Hausdorff/Frostman exponent
   `t_D = log |D| / log q ∈ (0, 1]`, exact cardinality `|C_D(m)| = q^{t_D m}`, and
   exact `(q^{-m}, t_D, 1)`-Frostman regularity for every digit Cantor set `C_D(m)` with
   `2 ≤ |D|`.
2. `cantor_digit_set_bourgain_projection_subhalf`: unconditional sub-half discretized Bourgain
   projection theorem with direction set `X = C_D(m)` for every digit set `D ⊆ F` with
   `2 ≤ |D|` not contained in any affine translate of a proper subfield of `F`
   (Theorem 1.6(b) + Theorem 1.5 corollary).
3. `finite_ring_cantor_furstenberg_subhalf`: unconditional sub-half finite-ring `(s, t)`-Cantor
   Furstenberg set lower bound `|E| ≥ q^{(s + t/2 + c_f) m}` via point–line duality and Markov
   pruning (Theorem 1.7 finite-ring core).
-/

@[expose] public section

open scoped BigOperators
open Finset CharpSumProduct

namespace CharpProjections

section CantorFrostmanAndProjections

/-- Exact Frostman regularity of the regular-branching digit Cantor set `cantorFinset D m`:
for any finite field `F` and digit set `D : Finset F` with `2 ≤ D.card`, letting
`t_D := log |D| / log |F|`, we have `0 < t_D ≤ 1`, `|F|^{t_D m} = |C_D(m)|`, and
`IsFrostmanFinset t_D 1 (cantorFinset D m)`. -/
theorem cantorFinset_isFrostman
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (D : Finset F) (hD_card : 2 ≤ D.card) (m : ℕ) :
    let t_D : ℝ := Real.log (D.card : ℝ) / Real.log (Fintype.card F : ℝ)
    0 < t_D ∧ t_D ≤ 1 ∧
    (Fintype.card F : ℝ) ^ (t_D * (m : ℝ)) = ((cantorFinset D m).card : ℝ) ∧
    IsFrostmanFinset t_D 1 (cantorFinset D m) := by
  intro t_D
  set q : ℝ := (Fintype.card F : ℝ)
  have hD_le_q : D.card ≤ Fintype.card F := Finset.card_le_univ D
  have hD_gt1 : (1 : ℝ) < (D.card : ℝ) := by exact_mod_cast (by omega : 1 < D.card)
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := by linarith
  have hq_ge_D : (D.card : ℝ) ≤ q := Nat.cast_le.mpr hD_le_q
  have hq_gt1 : (1 : ℝ) < q := lt_of_lt_of_le hD_gt1 hq_ge_D
  have hq_pos : (0 : ℝ) < q := by linarith
  have hlogD_pos : 0 < Real.log (D.card : ℝ) := Real.log_pos hD_gt1
  have hlogq_pos : 0 < Real.log q := Real.log_pos hq_gt1
  have htD_pos : 0 < t_D := div_pos hlogD_pos hlogq_pos
  have htD_le1 : t_D ≤ 1 := (div_le_one hlogq_pos).mpr (Real.log_le_log hD_pos hq_ge_D)
  have hq_pow_tD : q ^ t_D = (D.card : ℝ) := by
    rw [Real.rpow_def_of_pos hq_pos]
    dsimp only [t_D]
    rw [mul_div_cancel₀ _ hlogq_pos.ne', Real.exp_log hD_pos]
  have hq_pow_mul : ∀ n : ℕ, q ^ (t_D * (n : ℝ)) = (D.card : ℝ) ^ n := by
    intro n
    rw [Real.rpow_mul hq_pos.le, hq_pow_tD, Real.rpow_natCast]
  have hcard_eq : q ^ (t_D * (m : ℝ)) = ((cantorFinset D m).card : ℝ) := by
    rw [hq_pow_mul m, cantorFinset_card]
    push_cast
    rfl
  have hne : (cantorFinset D m).Nonempty :=
    Finset.card_pos.mp (by rw [cantorFinset_card]; exact pow_pos (by omega : 0 < D.card) m)
  refine ⟨htD_pos, htD_le1, hcard_eq, hne, ?_⟩
  intro k hk y
  set S : Finset (TruncPoly F m) := (cantorFinset D m).filter (fun x => truncMap hk x = y)
  have hS_le : S.card ≤ (cantorFinset D (m - k)).card := by
    refine Finset.card_le_card_of_injOn (shiftDiv (r := k) (k := m - k) (by omega)) ?_ ?_
    · intro x hx
      have hxC : x ∈ cantorFinset D m := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩)
      exact (Finset.mem_filter.mp hxC).2 ⟨k + j.1, by omega⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : truncMap hk x₁ = y := (Finset.mem_filter.mp (Finset.mem_coe.mp hx₁)).2
      have h2 : truncMap hk x₂ = y := (Finset.mem_filter.mp (Finset.mem_coe.mp hx₂)).2
      ext i
      by_cases hi : i.1 < k
      · have hc := congrArg (fun p : TruncPoly F k => p.coeff ⟨i.1, hi⟩) (h1.trans h2.symm)
        simpa [truncMap] using hc
      · have hc := congrArg (fun p : TruncPoly F (m - k) => p.coeff ⟨i.1 - k, by omega⟩) heq
        simp only [shiftDiv_coeff] at hc
        have hfin : (⟨k + (i.1 - k), by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
        rwa [hfin] at hc
  rw [cantorFinset_card] at hS_le
  have hS_real : (S.card : ℝ) ≤ (D.card : ℝ) ^ (m - k) := by exact_mod_cast hS_le
  have hpow_eq : (D.card : ℝ) ^ (m - k) =
      1 * q ^ (-t_D * (k : ℝ)) * ((cantorFinset D m).card : ℝ) := by
    rw [one_mul, ← hcard_eq, ← Real.rpow_add hq_pos, ← hq_pow_mul (m - k)]
    congr 1
    rw [Nat.cast_sub hk]
    ring
  linarith only [hS_real, hpow_eq]

private lemma bourgainTreeDepth_pos_and_le_quarter
    (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F]
    {σ t : ℝ} (hσ_pos : 0 < σ) (hσ_lt : σ < 2) (ht_pos : 0 < t) :
    0 < bourgainTreeDepth p F σ t ∧ bourgainTreeDepth p F σ t ≤ 1 / 4 := by
  unfold bourgainTreeDepth
  set t_eff : ℝ := min t (3 / 4)
  set η_top : ℝ := (2 - σ) / 4
  set f : ℕ := Module.finrank (ZMod p) F
  set r₀ : ℕ := Nat.ceil (6 / t_eff)
  set r₁ : ℕ := Nat.ceil (3 / t_eff)
  have ht_eff_pos : 0 < t_eff := lt_min ht_pos (by norm_num)
  have hη_pos : 0 < η_top := by dsimp only [η_top]; linarith
  have hη_le : η_top ≤ 1 / 2 := by dsimp only [η_top]; linarith
  have hf_ge1 : (1 : ℝ) ≤ (f : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank (ZMod p) F)
  have hr₀_nn : (0 : ℝ) ≤ (r₀ : ℝ) := Nat.cast_nonneg _
  have hr₁_nn : (0 : ℝ) ≤ (r₁ : ℝ) := Nat.cast_nonneg _
  have hden_ge : (64 : ℝ) ≤ 32 * (4 * (f : ℝ) * (r₀ : ℝ) + (r₁ : ℝ) + 2 * (f : ℝ)) := by
    nlinarith only [hf_ge1, hr₀_nn, hr₁_nn]
  have hden_pos : (0 : ℝ) < 32 * (4 * (f : ℝ) * (r₀ : ℝ) + (r₁ : ℝ) + 2 * (f : ℝ)) := by linarith
  refine ⟨div_pos hη_pos hden_pos, ?_⟩
  rw [div_le_iff₀ hden_pos]
  linarith only [hη_le, hden_ge]

/-- **Unconditional Sub-Half Discretized Bourgain Projection Theorem for Regular-Branching
Cantor Digit Sets** (Theorem 1.6(b) + Theorem 1.5 Corollary):
For every finite field `F` of characteristic `p`, every digit set `D : Finset F` with
`2 ≤ D.card` and `notInProperAffineSubfield D`, and every `0 < s₀ ≤ σ < 2`, there exist
`c > 0`, `ε₀ > 0`, and `m₀ : ℕ` such that for all `m ≥ m₀` and every 2D
`(s₀, q^{ε₀ m})`-Frostman finset `A` with `|A| ≥ q^{(σ - ε₀) m}`, all directions
`θ ∈ Y ⊆ cantorFinset D m` outside an exceptional fraction `< q^{-ε₀ m}` satisfy
`|π_θ(A')| ≥ q^{(σ/2 + c) m}` for every `A' ⊆ A` with `|A'| ≥ q^{-ε₀ m} |A|`. -/
theorem cantor_digit_set_bourgain_projection_subhalf
    (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F]
    [CharP F p] [Algebra (ZMod p) F]
    (D : Finset F) (hD_card : 2 ≤ D.card) (hD_affine : notInProperAffineSubfield D)
    (s₀ σ : ℝ) (hs₀ : 0 < s₀) (hσ_ge : s₀ ≤ σ) (hσ_lt : σ < 2) :
    ∃ (c ε₀ : ℝ) (m₀ : ℕ), 0 < c ∧ 0 < ε₀ ∧
      ∀ (m : ℕ), m₀ ≤ m →
        ∀ (A : Finset (TruncPoly F m × TruncPoly F m)),
          IsFrostmanFinset2D s₀ ((Fintype.card F : ℝ) ^ (ε₀ * (m : ℝ))) A →
          (Fintype.card F : ℝ) ^ ((σ - ε₀) * (m : ℝ)) ≤ (A.card : ℝ) →
          ∃ Y : Finset (TruncPoly F m),
            Y ⊆ cantorFinset D m ∧
            (1 - (Fintype.card F : ℝ) ^ (-ε₀ * (m : ℝ))) * ((cantorFinset D m).card : ℝ) ≤ (Y.card : ℝ) ∧
            ∀ θ ∈ Y, ∀ (A' : Finset (TruncPoly F m × TruncPoly F m)),
              A' ⊆ A →
              (Fintype.card F : ℝ) ^ (-ε₀ * (m : ℝ)) * (A.card : ℝ) ≤ (A'.card : ℝ) →
              (Fintype.card F : ℝ) ^ ((σ / 2 + c) * (m : ℝ)) ≤
                ((A'.image (projDir θ)).card : ℝ) := by
  set q : ℝ := (Fintype.card F : ℝ)
  set t_D : ℝ := Real.log (D.card : ℝ) / Real.log q
  have hD_le_q : D.card ≤ Fintype.card F := Finset.card_le_univ D
  have hD_ge2 : (2 : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hD_card
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := by linarith
  have hD_sub_pos : (0 : ℝ) < (D.card : ℝ) - 1 := by linarith
  have hq_gt1 : (1 : ℝ) < q := by
    have : (D.card : ℝ) ≤ q := Nat.cast_le.mpr hD_le_q
    linarith
  have hq_pos : (0 : ℝ) < q := by linarith
  have hlogq_pos : 0 < Real.log q := Real.log_pos hq_gt1
  obtain ⟨htD_pos, htD_le1, _, _⟩ := cantorFinset_isFrostman D hD_card 0
  set δ_P : ℝ := bourgainTreeDepth p F σ t_D
  obtain ⟨hδP_pos, hδP_le_qtr⟩ :=
    bourgainTreeDepth_pos_and_le_quarter p F (lt_of_lt_of_le hs₀ hσ_ge) hσ_lt htD_pos
  set ρ : ℝ := ((D.card : ℝ) - 1) / (D.card : ℝ)
  have hρ_pos : 0 < ρ := div_pos hD_sub_pos hD_pos
  have hρ_inv_gt1 : 1 < ρ⁻¹ := by
    rw [show ρ⁻¹ = (D.card : ℝ) / ((D.card : ℝ) - 1) from inv_div _ _, one_lt_div hD_sub_pos]
    linarith
  have hlog_inv_pos : 0 < Real.log (ρ⁻¹) := Real.log_pos hρ_inv_gt1
  set ε_T : ℝ := (δ_P / 16) * (Real.log (ρ⁻¹) / Real.log q)
  have hεT_pos : 0 < ε_T := mul_pos (by positivity) (div_pos hlog_inv_pos hlogq_pos)
  obtain ⟨c, ε₀, c_star, m₁, hc_pos, hε₀_pos, _, hc_star_pos, hc_star_le_δP, _, hbox⟩ :=
    discretized_bourgain_projection_explicit_deltaP p F s₀ σ t_D ε_T
      hs₀ hσ_ge hσ_lt htD_pos htD_le1 hεT_pos
  set m₀ : ℕ := max m₁ (max 16 (Nat.ceil (64 / δ_P)))
  refine ⟨c, ε₀, m₀, hc_pos, hε₀_pos, ?_⟩
  intro m hm A hA_frost hA_card
  have hm_m1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
  have hm_16 : 16 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm_64 : Nat.ceil (64 / δ_P) ≤ m :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have hm_real_16 : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_16
  have hδPm_ge64 : (64 : ℝ) ≤ δ_P * (m : ℝ) := by
    have h1 : 64 / δ_P ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm_64)
    have hmul := mul_le_mul_of_nonneg_left h1 hδP_pos.le
    have hL : δ_P * (64 / δ_P) = 64 := mul_div_cancel₀ 64 hδP_pos.ne'
    linarith only [hmul, hL]
  obtain ⟨_, _, _, hCD_frost_1⟩ := cantorFinset_isFrostman D hD_card m
  have h1_le_q : (1 : ℝ) ≤ q ^ (ε₀ * (m : ℝ)) :=
    Real.one_le_rpow hq_gt1.le (by positivity)
  have hCD_frost : IsFrostmanFinset t_D (q ^ (ε₀ * (m : ℝ))) (cantorFinset D m) := by
    refine ⟨hCD_frost_1.1, fun k hk y => ?_⟩
    have h := hCD_frost_1.2 k hk y
    calc
      (((cantorFinset D m).filter (fun a => truncMap hk a = y)).card : ℝ)
          ≤ 1 * q ^ (-t_D * (k : ℝ)) * ((cantorFinset D m).card : ℝ) := h
      _ ≤ q ^ (ε₀ * (m : ℝ)) * q ^ (-t_D * (k : ℝ)) * ((cantorFinset D m).card : ℝ) := by
            have hnn : 0 ≤ q ^ (-t_D * (k : ℝ)) * ((cantorFinset D m).card : ℝ) := by positivity
            have hmul := mul_le_mul_of_nonneg_right h1_le_q hnn
            linarith only [hmul]
  have htree : ∀ (r_star : ℕ) (hr : r_star < m), (r_star : ℝ) ≤ c_star * (m : ℝ) →
      ∀ (x₁ x₂ : TruncPoly F m), polyVal (x₂ - x₁) ≤ r_star →
      ∀ (d : ℕ) (E : Subfield F) (γ : Fˣ), isAdmissibleTreeParam d E →
      ∀ (S_T : Finset (TruncPoly F m)), S_T ⊆ cantorFinset D m →
        isProjCrossRatioTree d E γ (Nat.ceil (δ_P * (m : ℝ))) r_star hr x₁ x₂ S_T →
        (S_T.card : ℝ) ≤ q ^ (-ε_T * (m : ℝ)) * ((cantorFinset D m).card : ℝ) := by
    intro r_star hr hr_le x₁ x₂ hx12 d E γ hadm S_T hST_sub hST_tree
    set L : ℕ := Nat.ceil (δ_P * (m : ℝ))
    have hL_ge : δ_P * (m : ℝ) ≤ (L : ℝ) := Nat.le_ceil _
    have hL_lt : (L : ℝ) < δ_P * (m : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hr_le_δP : (r_star : ℝ) ≤ (δ_P / 16) * (m : ℝ) :=
      hr_le.trans (mul_le_mul_of_nonneg_right hc_star_le_δP (Nat.cast_nonneg m))
    have hLm : L + 2 * r_star ≤ m := by
      have hreal : ((L + 2 * r_star : ℕ) : ℝ) ≤ (m : ℝ) := by
        push_cast
        nlinarith only [hL_lt, hr_le_δP, hδP_le_qtr, hm_real_16]
      exact_mod_cast hreal
    have hLr : 6 * r_star + 6 ≤ L := by
      have hreal : ((6 * r_star + 6 : ℕ) : ℝ) ≤ (L : ℝ) := by
        push_cast
        linarith only [hL_ge, hr_le_δP, hδPm_ge64]
      exact_mod_cast hreal
    have hprune := cantor_strong_proj_tree_pruning D hD_card hD_affine hadm γ hLm hLr hx12
      hST_sub hST_tree
    dsimp only at hprune
    set r₁ : ℕ := localSimilitudeRadius L r_star
    set W : ℕ := L - r₁ - 2 * r_star
    have hL_le_W_nat : L ≤ 4 * ((W - 1) / 2) + 6 * r_star + 5 := by
      dsimp only [W, r₁, localSimilitudeRadius]
      omega
    have hW_ge : (δ_P / 16) * (m : ℝ) ≤ (((W - 1) / 2 : ℕ) : ℝ) := by
      have hL_le_W_real : (L : ℝ) ≤ 4 * (((W - 1) / 2 : ℕ) : ℝ) + 6 * (r_star : ℝ) + 5 := by
        exact_mod_cast hL_le_W_nat
      linarith only [hL_ge, hL_le_W_real, hr_le_δP, hδPm_ge64]
    have hρ_le_q : ρ ^ ((W - 1) / 2) ≤ q ^ (-ε_T * (m : ℝ)) := by
      have hρ_pow :
          ρ ^ ((W - 1) / 2) = Real.exp (-((((W - 1) / 2 : ℕ) : ℝ)) * Real.log (ρ⁻¹)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hρ_pos, Real.log_inv]
        congr 1
        ring
      have hq_pow :
          q ^ (-ε_T * (m : ℝ)) = Real.exp (-(δ_P / 16 * (m : ℝ)) * Real.log (ρ⁻¹)) := by
        rw [Real.rpow_def_of_pos hq_pos]
        congr 1
        dsimp only [ε_T]
        field_simp [hlogq_pos.ne']
      rw [hρ_pow, hq_pow, Real.exp_le_exp]
      nlinarith only [hW_ge, hlog_inv_pos]
    exact hprune.trans (mul_le_mul_of_nonneg_right hρ_le_q (Nat.cast_nonneg _))
  exact hbox s₀ σ t_D ε_T le_rfl le_rfl le_rfl htD_le1 le_rfl m hm_m1 A (cantorFinset D m)
    hA_frost hA_card hCD_frost htree

/-- **Unconditional Sub-Half Finite-Ring `(s, t)`-Cantor Furstenberg Theorem**
(Theorem 1.7 Finite-Ring Core):
For every finite field `F` of characteristic `p`, every digit set `D : Finset F` with
`2 ≤ D.card` and `notInProperAffineSubfield D` (setting `s := log |D| / log |F|`), and every
`0 < t < 2`, there exist `c_f > 0`, `ε_f > 0`, and `m₀ : ℕ` such that for all `m ≥ m₀` and
`0 < ε ≤ ε_f`, every subset `E ⊆ C_D(m) × R_m` whose intersection with every line `y = a x + b`
from a 2D `(t, q^{ε m})`-Frostman line family `L` (`|L| ≥ q^{(t - ε) m}`) has size at least
`q^{(s - ε) m}` obeys the sub-half Furstenberg lower bound
`|E| ≥ q^{(s + t / 2 + c_f) m}`. -/
theorem finite_ring_cantor_furstenberg_subhalf
    (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F]
    [CharP F p] [Algebra (ZMod p) F]
    (D : Finset F) (hD_card : 2 ≤ D.card) (hD_affine : notInProperAffineSubfield D)
    (t : ℝ) (ht0 : 0 < t) (ht2 : t < 2) :
    let s : ℝ := Real.log (D.card : ℝ) / Real.log (Fintype.card F : ℝ)
    ∃ (c_f ε_f : ℝ) (m₀ : ℕ), 0 < c_f ∧ 0 < ε_f ∧
      ∀ (m : ℕ), m₀ ≤ m → ∀ (ε : ℝ), 0 < ε → ε ≤ ε_f →
        ∀ (E : Finset (TruncPoly F m × TruncPoly F m))
          (L : Finset (TruncPoly F m × TruncPoly F m)),
          (∀ z ∈ E, z.1 ∈ cantorFinset D m) →
          IsFrostmanFinset2D t ((Fintype.card F : ℝ) ^ (ε * (m : ℝ))) L →
          (Fintype.card F : ℝ) ^ ((t - ε) * (m : ℝ)) ≤ (L.card : ℝ) →
          (∀ ℓ ∈ L,
            (Fintype.card F : ℝ) ^ ((s - ε) * (m : ℝ)) ≤
              (((cantorFinset D m).filter (fun x => (x, ℓ.1 * x + ℓ.2) ∈ E)).card : ℝ)) →
          (Fintype.card F : ℝ) ^ ((s + t / 2 + c_f) * (m : ℝ)) ≤ (E.card : ℝ) := by
  intro s
  set q : ℝ := (Fintype.card F : ℝ)
  have hD_le_q : D.card ≤ Fintype.card F := Finset.card_le_univ D
  have hq_gt1 : (1 : ℝ) < q := by
    have hD_gt1 : (1 : ℝ) < (D.card : ℝ) := by exact_mod_cast (by omega : 1 < D.card)
    have hle : (D.card : ℝ) ≤ q := Nat.cast_le.mpr hD_le_q
    linarith
  have hq_pos : (0 : ℝ) < q := by linarith
  have hlogq_pos : 0 < Real.log q := Real.log_pos hq_gt1
  obtain ⟨c, ε₀, m₁, hc_pos, hε₀_pos, hproj⟩ :=
    cantor_digit_set_bourgain_projection_subhalf p F D hD_card hD_affine t t ht0 le_rfl ht2
  set c_f : ℝ := c / 2
  set ε_f : ℝ := min (ε₀ / 4) (c / 8)
  have hcf_pos : 0 < c_f := by dsimp only [c_f]; linarith
  have hεf_pos : 0 < ε_f := lt_min (by positivity) (by positivity)
  have hεf_le_e0 : ε_f ≤ ε₀ / 4 := min_le_left _ _
  have hεf_le_c : ε_f ≤ c / 8 := min_le_right _ _
  set m₂ : ℕ := Nat.ceil (Real.log 4 / (ε_f * Real.log q))
  set m₀ : ℕ := max m₁ (max 1 m₂)
  refine ⟨c_f, ε_f, m₀, hcf_pos, hεf_pos, ?_⟩
  intro m hm ε hε_pos hε_le E L hE_col hL_frost hL_card hL_inc
  have hm_m1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
  have hm_1 : 1 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm_m2 : m₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h4_le_qεf : (4 : ℝ) ≤ q ^ (ε_f * (m : ℝ)) := by
    have h1 : Real.log 4 / (ε_f * Real.log q) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hm_m2)
    have hden : 0 < ε_f * Real.log q := mul_pos hεf_pos hlogq_pos
    have h2 : Real.log 4 ≤ Real.log q * (ε_f * (m : ℝ)) := by
      have hmul := (div_le_iff₀ hden).mp h1
      linarith only [hmul, show (m : ℝ) * (ε_f * Real.log q) = Real.log q * (ε_f * (m : ℝ)) by ring]
    rw [Real.rpow_def_of_pos hq_pos]
    calc
      (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (Real.log q * (ε_f * (m : ℝ))) := Real.exp_le_exp.mpr h2
  have hε_le_e0 : ε ≤ ε₀ := by linarith only [hε_le, hεf_le_e0, hε₀_pos]
  -- Swap coordinates `A := L.image Prod.swap` so `projDir x (b, a) = a * x + b`.
  set C_D : Finset (TruncPoly F m) := cantorFinset D m
  obtain ⟨_, _, hCD_card_eq, _⟩ := cantorFinset_isFrostman D hD_card m
  set A : Finset (TruncPoly F m × TruncPoly F m) := L.image Prod.swap
  have hA_card_eq : A.card = L.card := Finset.card_image_of_injective L Prod.swap_injective
  have hA_ne : A.Nonempty := hL_frost.1.image Prod.swap
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
  have hA_frost : IsFrostmanFinset2D t (q ^ (ε₀ * (m : ℝ))) A := by
    refine ⟨hA_ne, fun k hk y => ?_⟩
    have hfilt_eq :
        A.filter (fun z => truncMap2D hk z = y) =
          (L.filter (fun ℓ => truncMap2D hk ℓ = Prod.swap y)).image Prod.swap := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_image, A]
      constructor
      · rintro ⟨⟨ℓ, hℓL, rfl⟩, htr⟩
        refine ⟨ℓ, ⟨hℓL, ?_⟩, rfl⟩
        rcases ℓ with ⟨a, b⟩
        rcases y with ⟨y₁, y₂⟩
        simp only [Prod.swap_prod_mk, truncMap2D, Prod.mk.injEq] at htr ⊢
        exact ⟨htr.2, htr.1⟩
      · rintro ⟨ℓ, ⟨hℓL, htr⟩, rfl⟩
        refine ⟨⟨ℓ, hℓL, rfl⟩, ?_⟩
        rcases ℓ with ⟨a, b⟩
        rcases y with ⟨y₁, y₂⟩
        simp only [Prod.swap_prod_mk, truncMap2D, Prod.mk.injEq] at htr ⊢
        exact ⟨htr.2, htr.1⟩
    rw [hfilt_eq, Finset.card_image_of_injective _ Prod.swap_injective, hA_card_eq]
    have hL_k := hL_frost.2 k hk (Prod.swap y)
    have hq_mono : q ^ (ε * (m : ℝ)) ≤ q ^ (ε₀ * (m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by nlinarith only [hε_le_e0, hm_pos])
    have hnn : 0 ≤ q ^ (-t * (k : ℝ)) * (L.card : ℝ) := by positivity
    calc
      ((L.filter (fun ℓ => truncMap2D hk ℓ = Prod.swap y)).card : ℝ)
          ≤ q ^ (ε * (m : ℝ)) * q ^ (-t * (k : ℝ)) * (L.card : ℝ) := hL_k
      _ ≤ q ^ (ε₀ * (m : ℝ)) * q ^ (-t * (k : ℝ)) * (L.card : ℝ) := by
            have := mul_le_mul_of_nonneg_right hq_mono hnn
            linarith only [this]
  have hA_card_ge : q ^ ((t - ε₀) * (m : ℝ)) ≤ (A.card : ℝ) := by
    rw [hA_card_eq]
    have hmono : q ^ ((t - ε₀) * (m : ℝ)) ≤ q ^ ((t - ε) * (m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by nlinarith only [hε_le_e0, hm_pos])
    exact hmono.trans hL_card
  -- Apply the Cantor Bourgain projection theorem to `A`.
  obtain ⟨Y, hY_sub, hY_card, hY_proj⟩ := hproj m hm_m1 A hA_frost hA_card_ge
  -- Point-line double counting over `x ∈ C_D`.
  let A_x : TruncPoly F m → Finset (TruncPoly F m × TruncPoly F m) := fun x =>
    A.filter (fun z => (x, projDir x z) ∈ E)
  have hAx_card_eq : ∀ x : TruncPoly F m,
      (A_x x).card = (L.filter (fun ℓ => (x, ℓ.1 * x + ℓ.2) ∈ E)).card := by
    intro x
    have hEq : A_x x = (L.filter (fun ℓ => (x, ℓ.1 * x + ℓ.2) ∈ E)).image Prod.swap := by
      ext z
      simp only [A_x, A, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨ℓ, hℓL, rfl⟩, hmem⟩
        refine ⟨ℓ, ⟨hℓL, ?_⟩, rfl⟩
        have hproj_eq : projDir x (Prod.swap ℓ) = ℓ.1 * x + ℓ.2 := by
          simp only [projDir, Prod.fst_swap, Prod.snd_swap]
          ring
        rwa [hproj_eq] at hmem
      · rintro ⟨ℓ, ⟨hℓL, hmem⟩, rfl⟩
        refine ⟨⟨ℓ, hℓL, rfl⟩, ?_⟩
        have hproj_eq : projDir x (Prod.swap ℓ) = ℓ.1 * x + ℓ.2 := by
          simp only [projDir, Prod.fst_swap, Prod.snd_swap]
          ring
        rwa [hproj_eq]
    rw [hEq, Finset.card_image_of_injective _ Prod.swap_injective]
  have hdouble_nat : ∑ x ∈ C_D, (A_x x).card =
      ∑ ℓ ∈ L, (C_D.filter (fun x => (x, ℓ.1 * x + ℓ.2) ∈ E)).card := by
    simp_rw [hAx_card_eq, Finset.card_filter]
    exact Finset.sum_comm
  have hsum_Ax_ge : q ^ (-ε * (m : ℝ)) * (C_D.card : ℝ) * (A.card : ℝ) ≤
      ∑ x ∈ C_D, ((A_x x).card : ℝ) := by
    have hcast : ∑ x ∈ C_D, ((A_x x).card : ℝ) =
        ∑ ℓ ∈ L, ((C_D.filter (fun x => (x, ℓ.1 * x + ℓ.2) ∈ E)).card : ℝ) := by
      exact_mod_cast hdouble_nat
    rw [hcast]
    have hterm : q ^ (-ε * (m : ℝ)) * (C_D.card : ℝ) = q ^ ((s - ε) * (m : ℝ)) := by
      rw [← hCD_card_eq, ← Real.rpow_add hq_pos]
      congr 1
      ring
    calc
      q ^ (-ε * (m : ℝ)) * (C_D.card : ℝ) * (A.card : ℝ)
          = (L.card : ℝ) * q ^ ((s - ε) * (m : ℝ)) := by rw [hA_card_eq, hterm, mul_comm]
      _ = ∑ _ℓ ∈ L, q ^ ((s - ε) * (m : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ℓ ∈ L, ((C_D.filter (fun x => (x, ℓ.1 * x + ℓ.2) ∈ E)).card : ℝ) :=
            Finset.sum_le_sum fun ℓ hℓ => hL_inc ℓ hℓ
  -- Markov pruning on `X_good ⊆ C_D`.
  set X_good : Finset (TruncPoly F m) :=
    C_D.filter (fun x => (1 / 2 : ℝ) * q ^ (-ε * (m : ℝ)) * (A.card : ℝ) ≤ ((A_x x).card : ℝ))
  have hXgood_sub : X_good ⊆ C_D := Finset.filter_subset _ _
  have hXgood_ge : (1 / 2 : ℝ) * q ^ (-ε * (m : ℝ)) * (C_D.card : ℝ) ≤ (X_good.card : ℝ) := by
    have hsplit : ∑ x ∈ C_D, ((A_x x).card : ℝ) =
        ∑ x ∈ X_good, ((A_x x).card : ℝ) + ∑ x ∈ C_D \ X_good, ((A_x x).card : ℝ) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hXgood_sub]
    have hhi : ∑ x ∈ X_good, ((A_x x).card : ℝ) ≤ (X_good.card : ℝ) * (A.card : ℝ) := by
      calc
        ∑ x ∈ X_good, ((A_x x).card : ℝ)
            ≤ ∑ _x ∈ X_good, (A.card : ℝ) :=
              Finset.sum_le_sum fun x _ =>
                Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
        _ = (X_good.card : ℝ) * (A.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hlo : ∑ x ∈ C_D \ X_good, ((A_x x).card : ℝ) ≤
        (1 / 2 : ℝ) * q ^ (-ε * (m : ℝ)) * (C_D.card : ℝ) * (A.card : ℝ) := by
      calc
        ∑ x ∈ C_D \ X_good, ((A_x x).card : ℝ)
            ≤ ∑ _x ∈ C_D \ X_good, ((1 / 2 : ℝ) * q ^ (-ε * (m : ℝ)) * (A.card : ℝ)) := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hxC : x ∈ C_D := (Finset.mem_sdiff.mp hx).1
              have hxn : x ∉ X_good := (Finset.mem_sdiff.mp hx).2
              have hnot : ¬ (1 / 2 : ℝ) * q ^ (-ε * (m : ℝ)) * (A.card : ℝ) ≤ ((A_x x).card : ℝ) :=
                fun hle => hxn (Finset.mem_filter.mpr ⟨hxC, hle⟩)
              exact (lt_of_not_ge hnot).le
        _ = ((C_D \ X_good).card : ℝ) * ((1 / 2 : ℝ) * q ^ (-ε * (m : ℝ)) * (A.card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_D.card : ℝ) * ((1 / 2 : ℝ) * q ^ (-ε * (m : ℝ)) * (A.card : ℝ)) := by
              have hle : ((C_D \ X_good).card : ℝ) ≤ (C_D.card : ℝ) :=
                Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
              exact mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (1 / 2 : ℝ) * q ^ (-ε * (m : ℝ)) * (C_D.card : ℝ) * (A.card : ℝ) := by ring
    have hmul : ((1 / 2 : ℝ) * q ^ (-ε * (m : ℝ)) * (C_D.card : ℝ)) * (A.card : ℝ) ≤
        (X_good.card : ℝ) * (A.card : ℝ) := by
      linarith only [hsum_Ax_ge, hsplit, hhi, hlo]
    exact le_of_mul_le_mul_right hmul hA_pos
  -- Intersect `X_good` with the good projection directions `Y ⊆ C_D`.
  have h4_q_e0 : 4 * q ^ (-ε₀ * (m : ℝ)) ≤ q ^ (-ε * (m : ℝ)) := by
    have hexp : ε_f * (m : ℝ) + (-ε₀ * (m : ℝ)) ≤ -ε * (m : ℝ) := by
      nlinarith only [hε_le, hεf_le_e0, hε₀_pos, hm_pos]
    calc
      4 * q ^ (-ε₀ * (m : ℝ))
          ≤ q ^ (ε_f * (m : ℝ)) * q ^ (-ε₀ * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right h4_le_qεf (Real.rpow_nonneg hq_pos.le _)
      _ = q ^ (ε_f * (m : ℝ) + (-ε₀ * (m : ℝ))) := (Real.rpow_add hq_pos _ _).symm
      _ ≤ q ^ (-ε * (m : ℝ)) := Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp
  have hq_e0_le_half : q ^ (-ε₀ * (m : ℝ)) ≤ (1 / 2 : ℝ) * q ^ (-ε * (m : ℝ)) := by
    have hnn : 0 ≤ q ^ (-ε₀ * (m : ℝ)) := Real.rpow_nonneg hq_pos.le _
    linarith only [h4_q_e0, hnn]
  set X_inter : Finset (TruncPoly F m) := X_good ∩ Y
  have hXinter_ge : (1 / 4 : ℝ) * q ^ (-ε * (m : ℝ)) * (C_D.card : ℝ) ≤ (X_inter.card : ℝ) := by
    have hsub_u : X_good ⊆ X_inter ∪ (C_D \ Y) := by
      intro x hx
      by_cases hxY : x ∈ Y
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxY⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hXgood_sub hx, hxY⟩)
    have hcard_u : X_good.card ≤ X_inter.card + (C_D \ Y).card :=
      (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
    have hcard_u_real : (X_good.card : ℝ) ≤ (X_inter.card : ℝ) + ((C_D \ Y).card : ℝ) := by
      exact_mod_cast hcard_u
    have hsdiff_real : ((C_D \ Y).card : ℝ) = (C_D.card : ℝ) - (Y.card : ℝ) := by
      have hnat : (C_D \ Y).card + Y.card = C_D.card := Finset.card_sdiff_add_card_eq_card hY_sub
      have hreal : ((C_D \ Y).card : ℝ) + (Y.card : ℝ) = (C_D.card : ℝ) := by exact_mod_cast hnat
      linarith
    have hsdiff_le : ((C_D \ Y).card : ℝ) ≤ q ^ (-ε₀ * (m : ℝ)) * (C_D.card : ℝ) := by
      rw [hsdiff_real]
      linarith only [hY_card]
    have hsdiff_qtr : ((C_D \ Y).card : ℝ) ≤ (1 / 4 : ℝ) * q ^ (-ε * (m : ℝ)) * (C_D.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h4_q_e0 (Nat.cast_nonneg C_D.card)
      linarith only [hsdiff_le, hmul]
    linarith only [hXgood_ge, hcard_u_real, hsdiff_qtr]
  -- Each column `x ∈ X_inter` has fiber size `≥ |(A_x x).image (projDir x)| ≥ q^{(t/2 + c) m}`.
  have hcol_ge : ∀ x ∈ X_inter,
      q ^ ((t / 2 + c) * (m : ℝ)) ≤ ((E.filter (fun z => z.1 = x)).card : ℝ) := by
    intro x hx
    have hxG : x ∈ X_good := (Finset.mem_inter.mp hx).1
    have hxY : x ∈ Y := (Finset.mem_inter.mp hx).2
    have hAx_dense : q ^ (-ε₀ * (m : ℝ)) * (A.card : ℝ) ≤ ((A_x x).card : ℝ) := by
      have h1 : (1 / 2 : ℝ) * q ^ (-ε * (m : ℝ)) * (A.card : ℝ) ≤ ((A_x x).card : ℝ) :=
        (Finset.mem_filter.mp hxG).2
      have h2 := mul_le_mul_of_nonneg_right hq_e0_le_half (Nat.cast_nonneg A.card)
      exact h2.trans h1
    have hproj_lb := hY_proj x hxY (A_x x) (Finset.filter_subset _ _) hAx_dense
    have hinj : ((A_x x).image (projDir x)).card ≤ (E.filter (fun z => z.1 = x)).card := by
      refine Finset.card_le_card_of_injOn (fun y => (x, y)) ?_ ?_
      · intro y hy
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨z, hz, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).2, rfl⟩)
      · intro y₁ _ y₂ _ heq
        exact (Prod.mk.inj heq).2
    have hinj_real : (((A_x x).image (projDir x)).card : ℝ) ≤
        ((E.filter (fun z => z.1 = x)).card : ℝ) := Nat.cast_le.mpr hinj
    exact hproj_lb.trans hinj_real
  -- Sum disjoint columns over `X_inter ⊆ C_D`.
  have hE_sum_ge : ∑ x ∈ X_inter, ((E.filter (fun z => z.1 = x)).card : ℝ) ≤ (E.card : ℝ) := by
    have hfib : E.card = ∑ x ∈ C_D, (E.filter (fun z => z.1 = x)).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := C_D) hE_col
    have hsub : X_inter ⊆ C_D := Finset.inter_subset_left.trans hXgood_sub
    have hnat : ∑ x ∈ X_inter, (E.filter (fun z => z.1 = x)).card ≤ E.card := by
      rw [hfib]
      exact Finset.sum_le_sum_of_subset hsub
    exact_mod_cast hnat
  have hE_ge_prod :
      (1 / 4 : ℝ) * q ^ (-ε * (m : ℝ)) * (C_D.card : ℝ) * q ^ ((t / 2 + c) * (m : ℝ)) ≤
        (E.card : ℝ) := by
    calc
      (1 / 4 : ℝ) * q ^ (-ε * (m : ℝ)) * (C_D.card : ℝ) * q ^ ((t / 2 + c) * (m : ℝ))
          ≤ (X_inter.card : ℝ) * q ^ ((t / 2 + c) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hXinter_ge (Real.rpow_nonneg hq_pos.le _)
      _ = ∑ _x ∈ X_inter, q ^ ((t / 2 + c) * (m : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ X_inter, ((E.filter (fun z => z.1 = x)).card : ℝ) :=
            Finset.sum_le_sum hcol_ge
      _ ≤ (E.card : ℝ) := hE_sum_ge
  -- Combine exponents: `(1/4) * q^{-ε m} * q^{s m} * q^{(t/2 + c) m} ≥ q^{(s + t/2 + c/2) m}`.
  have hqtr_ge : q ^ (-ε_f * (m : ℝ)) ≤ (1 / 4 : ℝ) := by
    have hpos4 : (0 : ℝ) < 4 := by norm_num
    have hinv := inv_anti₀ hpos4 h4_le_qεf
    rw [one_div]
    rwa [← Real.rpow_neg hq_pos.le, ← neg_mul] at hinv
  have hexp_final : (s + t / 2 + c_f) * (m : ℝ) ≤
      (-ε_f * (m : ℝ) + -ε * (m : ℝ)) + s * (m : ℝ) + (t / 2 + c) * (m : ℝ) := by
    dsimp only [c_f]
    nlinarith only [hε_le, hεf_le_c, hc_pos, hm_pos]
  calc
    q ^ ((s + t / 2 + c_f) * (m : ℝ))
        ≤ q ^ ((-ε_f * (m : ℝ) + -ε * (m : ℝ)) + s * (m : ℝ) + (t / 2 + c) * (m : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp_final
    _ = q ^ (-ε_f * (m : ℝ)) * q ^ (-ε * (m : ℝ)) * q ^ (s * (m : ℝ)) *
          q ^ ((t / 2 + c) * (m : ℝ)) := by
          rw [Real.rpow_add hq_pos, Real.rpow_add hq_pos, Real.rpow_add hq_pos]
    _ = q ^ (-ε_f * (m : ℝ)) * q ^ (-ε * (m : ℝ)) * (C_D.card : ℝ) *
          q ^ ((t / 2 + c) * (m : ℝ)) := by rw [hCD_card_eq]
    _ ≤ (1 / 4 : ℝ) * q ^ (-ε * (m : ℝ)) * (C_D.card : ℝ) * q ^ ((t / 2 + c) * (m : ℝ)) := by
          have hnn : 0 ≤ q ^ (-ε * (m : ℝ)) * (C_D.card : ℝ) * q ^ ((t / 2 + c) * (m : ℝ)) := by
            positivity
          have hmul := mul_le_mul_of_nonneg_right hqtr_ge hnn
          linarith only [hmul]
    _ ≤ (E.card : ℝ) := hE_ge_prod

end CantorFrostmanAndProjections

end CharpProjections
