module

public import CharpSumProduct.FiniteRingHarmonic
public import CharpSumProduct.TruncPolyRing

/-!
# 2D Finite-Ring Harmonic Analysis, Exact High-Low Incidence, and Falconer–Mattila `L²` Projections

This module formalizes the finite-ring harmonic-analytic cores over
`R_m = CharpSumProduct.TruncPoly F m ≅ 𝔽_q[t]/(t^m)` (`F` a finite field of characteristic `p`,
`q = Fintype.card F`):

1. **2D Additive Character & Unitary 2D DFT on `R_m × R_m`**:
   * `dft2DUnnormRing`, `dft2DRing`, `plancherel_2D_ring`, `parseval_2D_ring`.
   * `dft2D_unnorm`, `dft2D`, `plancherel_2D`, `parseval_2D`.
2. **Exact Finite-Ring High-Low Incidence Theorem**:
   * `weightedIncidence`, `thickenedIncidence`, `lowFreqSet`, `highFreqSet`.
   * `sum_truncPolyResidueChar_filtIdeal` (exact orthogonality on `t^k R_m`).
   * `high_low_low_term_eq` (exact low-frequency identity `q^{-k} * thickenedIncidence`).
   * `slope_solutions_card_le` (exact `q^{k-1}` slope-multiplicity bound on high frequencies).
   * `high_low_high_term_le` (Cauchy–Schwarz + 1D Parseval high-frequency bound).
   * `finite_ring_high_low_incidence_abs` and `finite_ring_high_low_incidence`.
3. **Exact Finite-Ring Falconer–Mattila `L²` Parseval Projection Theorem**:
   * `projPush`, `pushProj`, `pushProj2D`, `l2NormSq2D`, `projImage`.
   * `falconer_proj_parseval` (exact Parseval identity for `projPush`).
   * `finite_ring_falconer_l2_bound` (exact valuation-shell `L²` bound).
   * `IsFrostmanSet1D`, `IsFrostmanSet2D`, `finite_ring_falconer_frostman_l2_bound`,
     `finite_ring_falconer_projection_lower_bound`, and
     `finite_ring_falconer_projection_exceptional_bound`.
-/

@[expose] public section

open scoped BigOperators
open Finset CharpSumProduct CharpSumProduct.FiniteRingHarmonic

namespace CharpProjections

/-! ## Section 1: 2D Unitary DFT, Plancherel, and Parseval -/

section RingDFT2D

variable {R : Type*} [Fintype R] [CommRing R] [DecidableEq R]

/-- Unnormalized 2D discrete Fourier transform on `R × R` with respect to an additive character
`ψ : AddChar R ℂ`. -/
def dft2DUnnormRing (ψ : AddChar R ℂ) (f : R × R → ℂ) (ξ : R × R) : ℂ :=
  ∑ x : R × R, f x * ψ (ξ.1 * x.1 + ξ.2 * x.2)

/-- Unitary 2D discrete Fourier transform on `R × R` normalized by `|R|⁻¹`. -/
noncomputable def dft2DRing (ψ : AddChar R ℂ) (f : R × R → ℂ) (ξ : R × R) : ℂ :=
  ((Fintype.card R : ℂ)⁻¹) * dft2DUnnormRing ψ f ξ

/-- Unnormalized 2D Plancherel identity on any finite commutative ring with a nondegenerate
additive character. -/
theorem plancherel_2D_unnorm_ring {ψ : AddChar R ℂ} (hψ : IsNondegenerateChar ψ)
    (f g : R × R → ℂ) :
    ∑ ξ : R × R, dft2DUnnormRing ψ f ξ * starRingEnd ℂ (dft2DUnnormRing ψ g ξ) =
      ((Fintype.card R : ℂ) ^ 2) * ∑ x : R × R, f x * starRingEnd ℂ (g x) := by
  have hexpand :
      (∑ ξ : R × R, dft2DUnnormRing ψ f ξ * starRingEnd ℂ (dft2DUnnormRing ψ g ξ)) =
        ∑ x : R × R, ∑ y : R × R,
          (f x * starRingEnd ℂ (g y)) *
            ((∑ ξ₁ : R, ψ ((x.1 - y.1) * ξ₁)) * (∑ ξ₂ : R, ψ ((x.2 - y.2) * ξ₂))) := by
    have h1 :
        (∑ ξ : R × R, dft2DUnnormRing ψ f ξ * starRingEnd ℂ (dft2DUnnormRing ψ g ξ)) =
          ∑ ξ : R × R, ∑ x : R × R, ∑ y : R × R,
            (f x * starRingEnd ℂ (g y)) *
              (ψ ((x.1 - y.1) * ξ.1) * ψ ((x.2 - y.2) * ξ.2)) := by
      refine Finset.sum_congr rfl fun ξ _ => ?_
      simp only [dft2DUnnormRing, map_sum, map_mul]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [star_addChar_eq_neg hψ.1]
      have hchar :
          ψ (ξ.1 * x.1 + ξ.2 * x.2) * ψ (-(ξ.1 * y.1 + ξ.2 * y.2)) =
            ψ ((x.1 - y.1) * ξ.1) * ψ ((x.2 - y.2) * ξ.2) := by
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 1
        ring
      calc
        f x * ψ (ξ.1 * x.1 + ξ.2 * x.2) *
            (starRingEnd ℂ (g y) * ψ (-(ξ.1 * y.1 + ξ.2 * y.2)))
            = (f x * starRingEnd ℂ (g y)) *
                (ψ (ξ.1 * x.1 + ξ.2 * x.2) * ψ (-(ξ.1 * y.1 + ξ.2 * y.2))) := by ring
        _ = (f x * starRingEnd ℂ (g y)) *
              (ψ ((x.1 - y.1) * ξ.1) * ψ ((x.2 - y.2) * ξ.2)) := by rw [hchar]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hexpand]
  have horth (x : R × R) :
      (∑ y : R × R,
          (f x * starRingEnd ℂ (g y)) *
            ((∑ ξ₁ : R, ψ ((x.1 - y.1) * ξ₁)) * (∑ ξ₂ : R, ψ ((x.2 - y.2) * ξ₂)))) =
        ((Fintype.card R : ℂ) ^ 2) * (f x * starRingEnd ℂ (g x)) := by
    rw [Fintype.sum_prod_type]
    have hinner (y₁ : R) :
        (∑ y₂ : R,
            (f x * starRingEnd ℂ (g (y₁, y₂))) *
              ((∑ ξ₁ : R, ψ ((x.1 - y₁) * ξ₁)) * (∑ ξ₂ : R, ψ ((x.2 - y₂) * ξ₂)))) =
          (f x * starRingEnd ℂ (g (y₁, x.2))) *
            ((∑ ξ₁ : R, ψ ((x.1 - y₁) * ξ₁)) * (Fintype.card R : ℂ)) := by
      simp only [hψ.2, sub_eq_zero]
      rw [Finset.sum_eq_single x.2]
      · simp
      · intro y₂ _ hne
        have hne' : x.2 ≠ y₂ := fun h => hne h.symm
        simp [hne']
      · intro hnot
        exact absurd (Finset.mem_univ x.2) hnot
    simp_rw [hinner, hψ.2, sub_eq_zero]
    rw [Finset.sum_eq_single x.1]
    · simp only [ite_true]
      have hx : (x.1, x.2) = x := rfl
      rw [hx]
      ring
    · intro y₁ _ hne
      have hne' : x.1 ≠ y₁ := fun h => hne h.symm
      simp [hne']
    · intro hnot
      exact absurd (Finset.mem_univ x.1) hnot
  simp_rw [horth, ← Finset.mul_sum]

/-- **Unitary 2D Plancherel Identity** on any finite commutative ring with a nondegenerate
additive character. -/
theorem plancherel_2D_ring {ψ : AddChar R ℂ} (hψ : IsNondegenerateChar ψ)
    (f g : R × R → ℂ) :
    ∑ ξ : R × R, dft2DRing ψ f ξ * starRingEnd ℂ (dft2DRing ψ g ξ) =
      ∑ x : R × R, f x * starRingEnd ℂ (g x) := by
  have hcard_pos : 0 < Fintype.card R := Fintype.card_pos_iff.mpr ⟨0⟩
  have hcard_ne : (Fintype.card R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  have hrew :
      (∑ ξ : R × R, dft2DRing ψ f ξ * starRingEnd ℂ (dft2DRing ψ g ξ)) =
        (((Fintype.card R : ℂ) ^ 2)⁻¹) *
          ∑ ξ : R × R, dft2DUnnormRing ψ f ξ * starRingEnd ℂ (dft2DUnnormRing ψ g ξ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    simp only [dft2DRing, map_mul, map_inv₀, Complex.conj_natCast]
    ring
  rw [hrew, plancherel_2D_unnorm_ring hψ f g, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 2 hcard_ne), one_mul]

/-- **Unitary 2D Parseval Identity** on any finite commutative ring with a nondegenerate
additive character. -/
theorem parseval_2D_ring {ψ : AddChar R ℂ} (hψ : IsNondegenerateChar ψ)
    (f : R × R → ℂ) :
    ∑ ξ : R × R, ‖dft2DRing ψ f ξ‖ ^ 2 = ∑ x : R × R, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hnorm_sq (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := by
    rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hnorm_sq]
  exact plancherel_2D_ring hψ f f

/-- Unnormalized 2D Parseval identity on any finite commutative ring. -/
theorem parseval_2D_unnorm_ring {ψ : AddChar R ℂ} (hψ : IsNondegenerateChar ψ)
    (f : R × R → ℂ) :
    ∑ ξ : R × R, ‖dft2DUnnormRing ψ f ξ‖ ^ 2 =
      ((Fintype.card R : ℝ) ^ 2) * ∑ x : R × R, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hnorm_sq (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := by
    rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hnorm_sq]
  exact plancherel_2D_unnorm_ring hψ f f

end RingDFT2D

section TruncPolyDFT2D

variable (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F]
  [CharP F p] [Fact p.Prime] [Algebra (ZMod p) F]

/-- Unnormalized 2D discrete Fourier transform on `TruncPoly F m × TruncPoly F m` using the
canonical residue additive character `truncPolyResidueChar F m hm`. -/
noncomputable def dft2D_unnorm (m : ℕ) (hm : 0 < m)
    (f : TruncPoly F m × TruncPoly F m → ℂ) (ξ : TruncPoly F m × TruncPoly F m) : ℂ :=
  ∑ x : TruncPoly F m × TruncPoly F m,
    f x * truncPolyResidueChar F m hm (ξ.1 * x.1 + ξ.2 * x.2)

/-- Unitary 2D discrete Fourier transform on `TruncPoly F m × TruncPoly F m`:
`dft2D f (ξ₁, ξ₂) = q^{-m} * ∑ x, f x * ψ_m (ξ₁ * x.1 + ξ₂ * x.2)`. -/
noncomputable def dft2D (m : ℕ) (hm : 0 < m)
    (f : TruncPoly F m × TruncPoly F m → ℂ) (ξ : TruncPoly F m × TruncPoly F m) : ℂ :=
  ((Fintype.card F : ℂ) ^ (-(m : ℤ))) * dft2D_unnorm F m hm f ξ

omit [DecidableEq F] in
lemma dft2D_unnorm_eq_ring (m : ℕ) (hm : 0 < m)
    (f : TruncPoly F m × TruncPoly F m → ℂ) (ξ : TruncPoly F m × TruncPoly F m) :
    dft2D_unnorm F m hm f ξ = dft2DUnnormRing (truncPolyResidueChar F m hm) f ξ := rfl

omit [DecidableEq F] in
lemma dft2D_eq_ring (m : ℕ) (hm : 0 < m)
    (f : TruncPoly F m × TruncPoly F m → ℂ) (ξ : TruncPoly F m × TruncPoly F m) :
    dft2D F m hm f ξ = dft2DRing (truncPolyResidueChar F m hm) f ξ := by
  simp only [dft2D, dft2DRing, dft2D_unnorm_eq_ring, TruncPoly.card_truncPoly, Nat.cast_pow,
    zpow_neg, zpow_natCast]

/-- **2D Plancherel Identity** on `TruncPoly F m × TruncPoly F m`:
`∑ ξ, dft2D f ξ * star (dft2D g ξ) = ∑ x, f x * star (g x)`. -/
theorem plancherel_2D (m : ℕ) (hm : 0 < m)
    (f g : TruncPoly F m × TruncPoly F m → ℂ) :
    ∑ ξ : TruncPoly F m × TruncPoly F m,
        dft2D F m hm f ξ * starRingEnd ℂ (dft2D F m hm g ξ) =
      ∑ x : TruncPoly F m × TruncPoly F m, f x * starRingEnd ℂ (g x) := by
  simp_rw [dft2D_eq_ring]
  exact plancherel_2D_ring (truncPoly_residueChar_nondegenerate F m hm) f g

/-- **2D Parseval Identity** on `TruncPoly F m × TruncPoly F m`:
`∑ ξ, ‖dft2D f ξ‖² = ∑ x, ‖f x‖²`. -/
theorem parseval_2D (m : ℕ) (hm : 0 < m)
    (f : TruncPoly F m × TruncPoly F m → ℂ) :
    ∑ ξ : TruncPoly F m × TruncPoly F m, ‖dft2D F m hm f ξ‖ ^ 2 =
      ∑ x : TruncPoly F m × TruncPoly F m, ‖f x‖ ^ 2 := by
  simp_rw [dft2D_eq_ring]
  exact parseval_2D_ring (truncPoly_residueChar_nondegenerate F m hm) f

/-- Unnormalized 2D Parseval identity on `TruncPoly F m × TruncPoly F m`. -/
theorem parseval_2D_unnorm (m : ℕ) (hm : 0 < m)
    (f : TruncPoly F m × TruncPoly F m → ℂ) :
    ∑ ξ : TruncPoly F m × TruncPoly F m, ‖dft2D_unnorm F m hm f ξ‖ ^ 2 =
      ((Fintype.card F : ℝ) ^ (2 * m)) *
        ∑ x : TruncPoly F m × TruncPoly F m, ‖f x‖ ^ 2 := by
  have h := parseval_2D_unnorm_ring (truncPoly_residueChar_nondegenerate F m hm) f
  simp only [dft2D_unnorm_eq_ring, TruncPoly.card_truncPoly, Nat.cast_pow] at h ⊢
  rw [← pow_mul, mul_comm m 2] at h
  exact h

end TruncPolyDFT2D

/-! ## Section 2: Filtration Helpers, Exact Orthogonality on `t^k R_m`, and High-Low Incidence -/

section FiltrationOrthogonality

/-- Cardinality of the truncation ideal `t^k R_m = {ξ | ∀ j < k, ξ_j = 0}` is `q^{m - k}`
for `k ≤ m`. -/
lemma card_truncPolyIdeal_filter (F : Type*) [Fintype F] [DecidableEq F] [Zero F]
    {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter fun ξ : TruncPoly F m =>
      ∀ j : Fin m, j.1 < k → ξ.coeff j = 0).card = Fintype.card F ^ (m - k) := by
  let S : Finset (TruncPoly F m) :=
    Finset.univ.filter fun ξ : TruncPoly F m => ∀ j : Fin m, j.1 < k → ξ.coeff j = 0
  have hcard : S.card = Fintype.card {ξ : TruncPoly F m // ξ ∈ S} :=
    (Fintype.card_coe S).symm
  let e : {ξ : TruncPoly F m // ξ ∈ S} ≃ (Fin (m - k) → F) :=
    { toFun := fun ξ j => ξ.1.coeff ⟨k + j.1, by omega⟩
      invFun := fun v =>
        ⟨⟨fun i => if h : k ≤ i.1 then v ⟨i.1 - k, by omega⟩ else 0⟩, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          intro j hj
          have hnot : ¬ (k ≤ j.1) := by omega
          simp [hnot]⟩
      left_inv := fun ⟨ξ, hξ⟩ => by
        apply Subtype.ext
        ext i
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hξ
        by_cases h : k ≤ i.1
        · simp only [h, ↓reduceDIte]
          congr 1
          apply Fin.ext
          dsimp
          omega
        · simp only [h, ↓reduceDIte]
          exact (hξ i (by omega)).symm
      right_inv := fun v => by
        ext j
        have h : k ≤ k + j.1 := Nat.le_add_right k j.1
        simp only [h, ↓reduceDIte]
        congr 1
        apply Fin.ext
        dsimp
        omega }
  rw [hcard, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]

/-- Helper: top coefficient of `a * (c · t^{m - 1 - i})` is `a_i * c`. -/
private lemma mul_single_topCoeff' {F : Type*} [CommRing F] {m : ℕ}
    (hm : 0 < m) (a : TruncPoly F m) (i : Fin m) (c : F) :
    (a * (⟨fun j : Fin m => if j.1 = m - 1 - i.1 then c else 0⟩ : TruncPoly F m)).coeff
        ⟨m - 1, by omega⟩ = a.coeff i * c := by
  rw [TruncPoly.mul_coeff]
  let j₀ : Fin m := ⟨m - 1 - i.1, by omega⟩
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j₀]
    · have hij : i.1 + j₀.1 = m - 1 := by
        have hi := i.isLt
        dsimp [j₀]
        omega
      simp [j₀, hij]
    · intro j _ hjne
      have hjv : j.1 ≠ m - 1 - i.1 := fun h => hjne (Fin.ext h)
      simp [hjv]
    · intro hmem
      exact absurd (Finset.mem_univ j₀) hmem
  · intro u _ hune
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with huj
    · dsimp only at huj
      have hjv : j.1 ≠ m - 1 - i.1 := by
        intro h
        have hi := i.isLt
        exact hune (Fin.ext (by omega))
      simp [hjv]
    · rfl
  · intro hmem
    exact absurd (Finset.mem_univ i) hmem

/-- **Exact Orthogonality on the Truncation Ideal `t^k R_m`**:
summing `ψ_m(ξ * x)` over `ξ ∈ t^k R_m` equals `q^{m - k}` if `truncMap (m - k) x = 0`,
and `0` otherwise. -/
theorem sum_truncPolyResidueChar_filtIdeal
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F]
    [CharP F p] [Fact p.Prime] [Algebra (ZMod p) F]
    {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) (x : TruncPoly F m) :
    (∑ ξ ∈ Finset.univ.filter (fun ξ : TruncPoly F m => ∀ j : Fin m, j.1 < k → ξ.coeff j = 0),
        truncPolyResidueChar F m hm (ξ * x)) =
      if truncMap (Nat.sub_le m k) x = 0 then ((Fintype.card F ^ (m - k) : ℕ) : ℂ) else 0 := by
  set I_k : Finset (TruncPoly F m) :=
    Finset.univ.filter (fun ξ : TruncPoly F m => ∀ j : Fin m, j.1 < k → ξ.coeff j = 0)
  by_cases hx : truncMap (Nat.sub_le m k) x = 0
  · simp only [hx, ↓reduceIte]
    have hone : ∀ ξ ∈ I_k, truncPolyResidueChar F m hm (ξ * x) = 1 := by
      intro ξ hξ
      simp only [I_k, Finset.mem_filter, Finset.mem_univ, true_and] at hξ
      have htop : (ξ * x).coeff ⟨m - 1, by omega⟩ = 0 := by
        rw [TruncPoly.mul_coeff]
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
        split_ifs with huv
        · by_cases huk : u.1 < k
          · rw [hξ u huk, zero_mul]
          · have hv : v.1 < m - k := by omega
            have hxv : x.coeff v = 0 := by
              have h0 := congrArg (fun p : TruncPoly F (m - k) => p.coeff ⟨v.1, hv⟩) hx
              simpa [truncMap] using h0
            rw [hxv, mul_zero]
        · rfl
      simp only [truncPolyResidueChar, AddChar.compAddMonoidHom_apply, AddMonoidHom.comp_apply,
        LinearMap.toAddMonoidHom_coe, topCoeffAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [htop, map_zero, AddChar.map_zero_eq_one]
    rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_truncPolyIdeal_filter F hk
  · simp only [hx, ↓reduceIte]
    have hcoeff : ∃ i : Fin (m - k), x.coeff ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le m k)⟩ ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext j
      exact h j
    rcases hcoeff with ⟨i₀, hi₀⟩
    let i : Fin m := ⟨i₀.1, lt_of_lt_of_le i₀.2 (Nat.sub_le m k)⟩
    have htr_ex : ∃ c : F, Algebra.trace (ZMod p) F (x.coeff i * c) ≠ 0 := by
      have htr := (traceForm_nondegenerate (ZMod p) F).1 (x.coeff i)
      simp_rw [Algebra.traceForm_apply] at htr
      by_contra! hf
      exact hi₀ (htr hf)
    rcases htr_ex with ⟨c, hc⟩
    let ξ₀ : TruncPoly F m := ⟨fun u : Fin m => if u.1 = m - 1 - i.1 then c else 0⟩
    have hξ₀_mem : ξ₀ ∈ I_k := by
      simp only [I_k, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j hj
      have hne : j.1 ≠ m - 1 - i.1 := by
        have hi0lt : i.1 < m - k := i₀.2
        omega
      simp [ξ₀, hne]
    have hchar_ne : truncPolyResidueChar F m hm (ξ₀ * x) ≠ 1 := by
      intro h1
      apply hc
      have htop : (ξ₀ * x).coeff ⟨m - 1, by omega⟩ = x.coeff i * c := by
        rw [mul_comm ξ₀ x]
        exact mul_single_topCoeff' hm x i c
      simp only [truncPolyResidueChar, AddChar.compAddMonoidHom_apply, AddMonoidHom.comp_apply,
        LinearMap.toAddMonoidHom_coe, topCoeffAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h1
      rw [htop] at h1
      exact ZMod.injective_stdAddChar (N := p) (by simpa using h1)
    set S : ℂ := ∑ ξ ∈ I_k, truncPolyResidueChar F m hm (ξ * x)
    have hshift : truncPolyResidueChar F m hm (ξ₀ * x) * S = S := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun ξ => ξ + ξ₀) ?_ ?_ ?_ ?_
      · intro ξ hξ
        simp only [I_k, Finset.mem_filter, Finset.mem_univ, true_and] at hξ hξ₀_mem ⊢
        intro j hj
        simp [hξ j hj, hξ₀_mem j hj]
      · intro ξ₁ _ ξ₂ _ h
        exact add_right_cancel h
      · intro η hη
        refine ⟨η - ξ₀, ?_, sub_add_cancel η ξ₀⟩
        simp only [Finset.mem_coe, I_k, Finset.mem_filter, Finset.mem_univ, true_and] at hη hξ₀_mem ⊢
        intro j hj
        simp [hη j hj, hξ₀_mem j hj]
      · intro ξ _
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
    have hmul0 : (truncPolyResidueChar F m hm (ξ₀ * x) - 1) * S = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hchar_ne)

/-- If `d * b = 0` in `TruncPoly F m` over a domain `F` and `b` has leading nonzero coefficient
at index `r < m` (with all lower coefficients zero), then `d.coeff i = 0` for all `i < m - r`. -/
lemma coeff_eq_zero_of_mul_eq_zero_of_lead {F : Type*} [CommRing F] [NoZeroDivisors F]
    {m r : ℕ} (hr : r < m) {d b : TruncPoly F m}
    (hb0 : ∀ j : Fin m, j.1 < r → b.coeff j = 0)
    (hbr : b.coeff ⟨r, hr⟩ ≠ 0)
    (hdb : d * b = 0) :
    ∀ i : Fin m, i.1 < m - r → d.coeff i = 0 := by
  have haux : ∀ n : ℕ, ∀ hn : n < m - r, d.coeff ⟨n, by omega⟩ = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      have hnr : n + r < m := by omega
      have hcoef : (d * b).coeff ⟨n + r, hnr⟩ = 0 := by rw [hdb]; rfl
      have hterm :
          (d * b).coeff ⟨n + r, hnr⟩ = d.coeff ⟨n, by omega⟩ * b.coeff ⟨r, hr⟩ := by
        rw [TruncPoly.mul_coeff]
        rw [Finset.sum_eq_single (⟨n, by omega⟩ : Fin m)]
        · rw [Finset.sum_eq_single (⟨r, hr⟩ : Fin m)]
          · simp
          · intro v _ hvr
            have hvr' : v.1 ≠ r := fun hv => hvr (Fin.ext hv)
            simp [hvr']
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro u _ hun
          refine Finset.sum_eq_zero fun v _ => ?_
          split_ifs with huv
          · dsimp only at huv
            by_cases hult : u.1 < n
            · have hu0 : d.coeff u = 0 := ih u.1 hult (by omega)
              rw [hu0, zero_mul]
            · have hugt : n < u.1 :=
                lt_of_le_of_ne (not_lt.mp hult) (fun h => hun (Fin.ext h.symm))
              have hvlt : v.1 < r := by omega
              rw [hb0 v hvlt, mul_zero]
          · rfl
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hmul0 : d.coeff ⟨n, by omega⟩ * b.coeff ⟨r, hr⟩ = 0 := hterm.symm.trans hcoef
      exact (mul_eq_zero.mp hmul0).resolve_right hbr
  intro i hi
  exact haux i.1 hi

end FiltrationOrthogonality

section HighLowIncidence

/-- Weighted point-line incidence count `∑_{p ∈ P} ∑_{t ∈ T} 1_{p.2 = t.1 * p.1 + t.2} * w p`. -/
def weightedIncidence {F : Type*} [CommRing F] [DecidableEq F] {m : ℕ}
    (P : Finset (TruncPoly F m × TruncPoly F m))
    (w : TruncPoly F m × TruncPoly F m → ℝ)
    (T : Finset (TruncPoly F m × TruncPoly F m)) : ℝ :=
  ∑ p ∈ P, ∑ t ∈ T, if p.2 = t.1 * p.1 + t.2 then w p else 0

/-- Weighted thickened incidence count at scale `m - k`:
`∑_{p ∈ P} ∑_{t ∈ T} 1_{π_{m-k}(p.2) = π_{m-k}(t.1 * p.1 + t.2)} * w p`. -/
def thickenedIncidence {F : Type*} [CommRing F] [DecidableEq F] {m : ℕ}
    (k : ℕ)
    (P : Finset (TruncPoly F m × TruncPoly F m))
    (w : TruncPoly F m × TruncPoly F m → ℝ)
    (T : Finset (TruncPoly F m × TruncPoly F m)) : ℝ :=
  ∑ p ∈ P, ∑ t ∈ T,
    if truncMap (Nat.sub_le m k) p.2 = truncMap (Nat.sub_le m k) (t.1 * p.1 + t.2) then w p else 0

/-- Low-frequency set `(t^k R_m)^2 ⊆ R_m × R_m`. -/
def lowFreqSet (F : Type*) [Fintype F] [DecidableEq F] [Zero F] (m k : ℕ) :
    Finset (TruncPoly F m × TruncPoly F m) :=
  Finset.univ.filter fun ξ =>
    (∀ j : Fin m, j.1 < k → ξ.1.coeff j = 0) ∧
    (∀ j : Fin m, j.1 < k → ξ.2.coeff j = 0)

/-- High-frequency set `(R_m × R_m) \ (t^k R_m)^2`. -/
def highFreqSet (F : Type*) [Fintype F] [DecidableEq F] [Zero F] (m k : ℕ) :
    Finset (TruncPoly F m × TruncPoly F m) :=
  Finset.univ.filter fun ξ =>
    ¬ ((∀ j : Fin m, j.1 < k → ξ.1.coeff j = 0) ∧
       (∀ j : Fin m, j.1 < k → ξ.2.coeff j = 0))

/-- Weighted point function on `R_m × R_m` associated with `(P, w)`. -/
def pointWeightFn {F : Type*} [DecidableEq F] {m : ℕ}
    (P : Finset (TruncPoly F m × TruncPoly F m))
    (w : TruncPoly F m × TruncPoly F m → ℝ) :
    TruncPoly F m × TruncPoly F m → ℂ :=
  fun p => if p ∈ P then (w p : ℂ) else 0

/-- Line-incidence multiplicity function on `R_m × R_m` associated with `T`. -/
def lineCountFn {F : Type*} [CommRing F] [DecidableEq F] {m : ℕ}
    (T : Finset (TruncPoly F m × TruncPoly F m)) :
    TruncPoly F m × TruncPoly F m → ℂ :=
  fun p => ∑ t ∈ T, if p.2 = t.1 * p.1 + t.2 then (1 : ℂ) else 0

/-- Exact formula for the unitary 2D DFT of the line-multiplicity function `lineCountFn T`:
`dft2D (lineCountFn T) (ξ₁, ξ₂) = ∑_{t ∈ T, ξ₁ + t.1 * ξ₂ = 0} ψ_m(ξ₂ * t.2)`. -/
lemma dft2D_lineCountFn
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F]
    [CharP F p] [Fact p.Prime] [Algebra (ZMod p) F]
    {m : ℕ} (hm : 0 < m)
    (T : Finset (TruncPoly F m × TruncPoly F m))
    (ξ : TruncPoly F m × TruncPoly F m) :
    dft2D F m hm (lineCountFn T) ξ =
      ∑ t ∈ T, if ξ.1 + t.1 * ξ.2 = 0 then truncPolyResidueChar F m hm (ξ.2 * t.2) else 0 := by
  have hq_pos : 0 < Fintype.card F := Fintype.card_pos_iff.mpr ⟨0⟩
  have hq_ne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hψ := truncPoly_residueChar_nondegenerate F m hm
  simp only [dft2D, dft2D_unnorm, lineCountFn]
  have hsum :
      (∑ x : TruncPoly F m × TruncPoly F m,
          (∑ t ∈ T, if x.2 = t.1 * x.1 + t.2 then (1 : ℂ) else 0) *
            truncPolyResidueChar F m hm (ξ.1 * x.1 + ξ.2 * x.2)) =
        ∑ t ∈ T,
          truncPolyResidueChar F m hm (ξ.2 * t.2) *
            ∑ x₁ : TruncPoly F m,
              truncPolyResidueChar F m hm ((ξ.1 + t.1 * ξ.2) * x₁) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_eq_single (t.1 * x₁ + t.2)]
    · simp only [↓reduceIte, one_mul]
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    · intro x₂ _ hne
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hψ.2, TruncPoly.card_truncPoly]
  split_ifs with hcond
  · simp only [Nat.cast_pow, zpow_neg, zpow_natCast]
    rw [← mul_assoc, mul_comm ((Fintype.card F : ℂ) ^ m)⁻¹, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero m hq_ne), mul_one]
  · simp

/-- Exact spatial Plancherel pairing of `pointWeightFn P w` and `lineCountFn T` equals
`weightedIncidence P w T`. -/
lemma spatial_pairing_eq_weightedIncidence
    {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {m : ℕ}
    (P : Finset (TruncPoly F m × TruncPoly F m))
    (w : TruncPoly F m × TruncPoly F m → ℝ)
    (T : Finset (TruncPoly F m × TruncPoly F m)) :
    (∑ x : TruncPoly F m × TruncPoly F m,
        pointWeightFn P w x * starRingEnd ℂ (lineCountFn T x)) =
      (weightedIncidence P w T : ℂ) := by
  have hconj (x : TruncPoly F m × TruncPoly F m) :
      starRingEnd ℂ (lineCountFn T x) = lineCountFn T x := by
    simp only [lineCountFn, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp
  simp_rw [hconj, pointWeightFn, lineCountFn, ite_mul, zero_mul, Finset.sum_ite_mem,
    Finset.univ_inter, weightedIncidence]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

/-- **(a) Exact Low-Frequency Identity**:
the Plancherel contribution of low frequencies `ξ ∈ (t^k R_m)^2` equals
EXACTLY `q^{-k} * thickenedIncidence k P w T`. -/
theorem high_low_low_term_eq
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F]
    [CharP F p] [Fact p.Prime] [Algebra (ZMod p) F]
    {m k : ℕ} (hm : 0 < m) (hk : k ≤ m)
    (P : Finset (TruncPoly F m × TruncPoly F m))
    (w : TruncPoly F m × TruncPoly F m → ℝ)
    (T : Finset (TruncPoly F m × TruncPoly F m)) :
    (∑ ξ ∈ lowFreqSet F m k,
        dft2D F m hm (pointWeightFn P w) ξ *
          starRingEnd ℂ (dft2D F m hm (lineCountFn T) ξ)) =
      ((Fintype.card F : ℂ) ^ (-(k : ℤ))) * (thickenedIncidence k P w T : ℂ) := by
  have hq_pos : 0 < Fintype.card F := Fintype.card_pos_iff.mpr ⟨0⟩
  have hq_ne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hψ := truncPoly_residueChar_nondegenerate F m hm
  set I_k : Finset (TruncPoly F m) :=
    Finset.univ.filter (fun ξ : TruncPoly F m => ∀ j : Fin m, j.1 < k → ξ.coeff j = 0)
  have hlow_prod : lowFreqSet F m k = I_k ×ˢ I_k := by
    ext ⟨ξ₁, ξ₂⟩
    simp [lowFreqSet, I_k]
  have hstep1 :
      (∑ ξ ∈ lowFreqSet F m k,
          dft2D F m hm (pointWeightFn P w) ξ *
            starRingEnd ℂ (dft2D F m hm (lineCountFn T) ξ)) =
        ((Fintype.card F : ℂ) ^ (-(m : ℤ))) *
          ∑ p ∈ P, (w p : ℂ) *
            ∑ t ∈ T,
              ∑ ξ₂ ∈ I_k,
                truncPolyResidueChar F m hm (ξ₂ * (p.2 - (t.1 * p.1 + t.2))) := by
    rw [hlow_prod, Finset.sum_product]
    have hexpand (ξ₁ ξ₂ : TruncPoly F m) :
        dft2D F m hm (pointWeightFn P w) (ξ₁, ξ₂) *
            starRingEnd ℂ (dft2D F m hm (lineCountFn T) (ξ₁, ξ₂)) =
          ((Fintype.card F : ℂ) ^ (-(m : ℤ))) *
            ∑ p ∈ P, ∑ t ∈ T,
              if ξ₁ + t.1 * ξ₂ = 0 then
                (w p : ℂ) * truncPolyResidueChar F m hm (ξ₁ * p.1 + ξ₂ * p.2 - ξ₂ * t.2)
              else 0 := by
      rw [dft2D_lineCountFn F hm T (ξ₁, ξ₂)]
      simp only [dft2D, dft2D_unnorm, pointWeightFn, ite_mul, zero_mul, Finset.sum_ite_mem,
        Finset.univ_inter, map_sum]
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs with hcond
      · rw [star_addChar_eq_neg hψ.1]
        have hchar :
            truncPolyResidueChar F m hm (ξ₁ * p.1 + ξ₂ * p.2) *
                truncPolyResidueChar F m hm (-(ξ₂ * t.2)) =
              truncPolyResidueChar F m hm (ξ₁ * p.1 + ξ₂ * p.2 - ξ₂ * t.2) := by
          rw [← AddChar.map_add_eq_mul]
          congr 1
          ring
        calc
          (w p : ℂ) * truncPolyResidueChar F m hm (ξ₁ * p.1 + ξ₂ * p.2) *
              truncPolyResidueChar F m hm (-(ξ₂ * t.2))
              = (w p : ℂ) *
                  (truncPolyResidueChar F m hm (ξ₁ * p.1 + ξ₂ * p.2) *
                    truncPolyResidueChar F m hm (-(ξ₂ * t.2))) := by ring
          _ = (w p : ℂ) *
                truncPolyResidueChar F m hm (ξ₁ * p.1 + ξ₂ * p.2 - ξ₂ * t.2) := by rw [hchar]
      · simp
    simp_rw [hexpand, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    have hswap :
        (∑ ξ₂ ∈ I_k, ∑ ξ₁ ∈ I_k, ∑ p ∈ P, ∑ t ∈ T,
            if ξ₁ + t.1 * ξ₂ = 0 then
              (w p : ℂ) * truncPolyResidueChar F m hm (ξ₁ * p.1 + ξ₂ * p.2 - ξ₂ * t.2)
            else 0) =
          ∑ p ∈ P, ∑ t ∈ T, ∑ ξ₂ ∈ I_k, ∑ ξ₁ ∈ I_k,
            if ξ₁ + t.1 * ξ₂ = 0 then
              (w p : ℂ) * truncPolyResidueChar F m hm (ξ₁ * p.1 + ξ₂ * p.2 - ξ₂ * t.2)
            else 0 := by
      trans ∑ ξ₂ ∈ I_k, ∑ p ∈ P, ∑ t ∈ T, ∑ ξ₁ ∈ I_k,
          if ξ₁ + t.1 * ξ₂ = 0 then
            (w p : ℂ) * truncPolyResidueChar F m hm (ξ₁ * p.1 + ξ₂ * p.2 - ξ₂ * t.2)
          else 0
      · refine Finset.sum_congr rfl fun ξ₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
    rw [hswap]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ₂ hξ₂ => ?_
    have hneg_mem : -(t.1 * ξ₂) ∈ I_k := by
      simp only [I_k, Finset.mem_filter, Finset.mem_univ, true_and] at hξ₂ ⊢
      have hmem : ξ₂ ∈ truncPolyIdeal F m k := hξ₂
      have hmul : (-t.1) * ξ₂ ∈ truncPolyIdeal F m k :=
        (truncPolyIdeal F m k).mul_mem_left (-t.1) hmem
      have heq : -(t.1 * ξ₂) = (-t.1) * ξ₂ := by ring
      rw [heq]
      exact hmul
    rw [Finset.sum_eq_single (-(t.1 * ξ₂))]
    · have hzero : -(t.1 * ξ₂) + t.1 * ξ₂ = 0 := by ring
      simp only [hzero, ↓reduceIte]
      congr 2
      ring
    · intro ξ₁ _ hne
      have hcond : ξ₁ + t.1 * ξ₂ ≠ 0 := by
        intro h0
        apply hne
        calc
          ξ₁ = ξ₁ + t.1 * ξ₂ - t.1 * ξ₂ := by ring
          _ = 0 - t.1 * ξ₂ := by rw [h0]
          _ = -(t.1 * ξ₂) := by ring
      simp [hcond]
    · intro hnot
      exact absurd hneg_mem hnot
  rw [hstep1]
  have hpow :
      ((Fintype.card F : ℂ) ^ (-(m : ℤ))) * ((Fintype.card F : ℂ) ^ (m - k)) =
        ((Fintype.card F : ℂ) ^ (-(k : ℤ))) := by
    rw [← zpow_natCast, ← zpow_add₀ hq_ne]
    congr 1
    omega
  simp_rw [I_k, sum_truncPolyResidueChar_filtIdeal F hm hk]
  have htrunc_eq (p t : TruncPoly F m × TruncPoly F m) :
      (truncMap (Nat.sub_le m k) (p.2 - (t.1 * p.1 + t.2)) = 0) ↔
        truncMap (Nat.sub_le m k) p.2 = truncMap (Nat.sub_le m k) (t.1 * p.1 + t.2) := by
    constructor
    · intro h0
      ext j
      have hj := congrArg (fun a : TruncPoly F (m - k) => a.coeff j) h0
      simp only [truncMap_coeff, TruncPoly.sub_coeff, TruncPoly.zero_coeff, sub_eq_zero] at hj
      exact hj
    · intro heq
      ext j
      have hj := congrArg (fun a : TruncPoly F (m - k) => a.coeff j) heq
      simp only [truncMap_coeff, TruncPoly.sub_coeff, TruncPoly.zero_coeff, sub_eq_zero]
      exact hj
  simp only [thickenedIncidence]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hcond : truncMap (Nat.sub_le m k) p.2 = truncMap (Nat.sub_le m k) (t.1 * p.1 + t.2)
  · have hcond' : truncMap (Nat.sub_le m k) (p.2 - (t.1 * p.1 + t.2)) = 0 :=
      (htrunc_eq p t).mpr hcond
    simp only [hcond, hcond', ↓reduceIte]
    calc
      (Fintype.card F : ℂ) ^ (-(m : ℤ)) * (w p : ℂ) * ((Fintype.card F : ℂ) ^ (m - k))
          = ((Fintype.card F : ℂ) ^ (-(m : ℤ)) * ((Fintype.card F : ℂ) ^ (m - k))) *
              (w p : ℂ) := by ring
      _ = (Fintype.card F : ℂ) ^ (-(k : ℤ)) * (w p : ℂ) := by rw [hpow]
  · have hcond' : truncMap (Nat.sub_le m k) (p.2 - (t.1 * p.1 + t.2)) ≠ 0 :=
      fun h => hcond ((htrunc_eq p t).mp h)
    simp [hcond, hcond']

/-- **Slope Multiplicity Bound on High Frequencies**:
for `1 ≤ k ≤ m` and every high frequency `ξ ∈ highFreqSet F m k`, the number of slopes
`a ∈ TruncPoly F m` satisfying `ξ.1 + a * ξ.2 = 0` is at most `q^{k - 1}`. -/
theorem slope_solutions_card_le
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m k : ℕ} (hk1 : 1 ≤ k)
    {ξ : TruncPoly F m × TruncPoly F m} (hξ : ξ ∈ highFreqSet F m k) :
    (Finset.univ.filter fun a : TruncPoly F m => ξ.1 + a * ξ.2 = 0).card ≤
      Fintype.card F ^ (k - 1) := by
  classical
  set S : Finset (TruncPoly F m) :=
    Finset.univ.filter fun a : TruncPoly F m => ξ.1 + a * ξ.2 = 0
  by_cases hξ2 : ∀ j : Fin m, j.1 < k → ξ.2.coeff j = 0
  · have hS_empty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp only [highFreqSet, Finset.mem_filter, Finset.mem_univ, true_and] at hξ
      apply hξ
      refine ⟨?_, hξ2⟩
      have hξ1_eq : ξ.1 = (-a) * ξ.2 := by
        calc
          ξ.1 = ξ.1 + a * ξ.2 + (-a) * ξ.2 := by ring
          _ = 0 + (-a) * ξ.2 := by rw [ha]
          _ = (-a) * ξ.2 := by ring
      have hmem : ξ.2 ∈ truncPolyIdeal F m k := hξ2
      have hmul : (-a) * ξ.2 ∈ truncPolyIdeal F m k :=
        (truncPolyIdeal F m k).mul_mem_left (-a) hmem
      rw [hξ1_eq]
      exact hmul
    rw [hS_empty, Finset.card_empty]
    exact Nat.zero_le _
  · push Not at hξ2
    rcases hξ2 with ⟨j₀, hj₀k, hj₀ne⟩
    have hex : ∃ n : ℕ, ∃ hn : n < m, ξ.2.coeff ⟨n, hn⟩ ≠ 0 := ⟨j₀.1, j₀.2, hj₀ne⟩
    let r : ℕ := Nat.find hex
    have hr_spec : ∃ hn : r < m, ξ.2.coeff ⟨r, hn⟩ ≠ 0 := Nat.find_spec hex
    rcases hr_spec with ⟨hr_lt_m, hξ2_r⟩
    have hr_le_j0 : r ≤ j₀.1 := Nat.find_min' hex ⟨j₀.2, hj₀ne⟩
    have hr_lt_k : r < k := lt_of_le_of_lt hr_le_j0 hj₀k
    have hξ2_zero : ∀ j : Fin m, j.1 < r → ξ.2.coeff j = 0 := by
      intro j hj
      by_contra hne
      exact Nat.find_min hex hj ⟨j.2, hne⟩
    by_cases hS_nonempty : S.Nonempty
    · rcases hS_nonempty with ⟨a₀, ha₀⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha₀
      let I_mr : Finset (TruncPoly F m) :=
        Finset.univ.filter fun d : TruncPoly F m => ∀ i : Fin m, i.1 < m - r → d.coeff i = 0
      have hcard_le : S.card ≤ I_mr.card := by
        refine Finset.card_le_card_of_injOn (fun a => a - a₀) ?_ ?_
        · intro a ha
          simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
          simp only [Finset.mem_coe, I_mr, Finset.mem_filter, Finset.mem_univ, true_and]
          have hmul0 : (a - a₀) * ξ.2 = 0 := by
            calc
              (a - a₀) * ξ.2 = (ξ.1 + a * ξ.2) - (ξ.1 + a₀ * ξ.2) := by ring
              _ = 0 - 0 := by rw [ha, ha₀]
              _ = 0 := sub_self 0
          exact coeff_eq_zero_of_mul_eq_zero_of_lead hr_lt_m hξ2_zero hξ2_r hmul0
        · intro a₁ _ a₂ _ h
          exact sub_left_inj.mp h
      have hI_card : I_mr.card = Fintype.card F ^ r := by
        have h := card_truncPolyIdeal_filter F (Nat.sub_le m r)
        have hsub : m - (m - r) = r := by omega
        rwa [hsub] at h
      have hq_pos : 1 ≤ Fintype.card F := Fintype.card_pos_iff.mpr ⟨0⟩
      have hr_le : r ≤ k - 1 := by omega
      calc
        S.card ≤ I_mr.card := hcard_le
        _ = Fintype.card F ^ r := hI_card
        _ ≤ Fintype.card F ^ (k - 1) := Nat.pow_le_pow_right hq_pos hr_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS_nonempty, Finset.card_empty]
      exact Nat.zero_le _

/-- **(b) High-Frequency Bound**:
for `1 ≤ k ≤ m`, the norm of the high-frequency Plancherel sum over `ξ ∉ (t^k R_m)^2` is at most
`q^{(m + k - 1)/2} * √|T| * √(∑_{p ∈ P} w(p)^2)`. -/
theorem high_low_high_term_le
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F]
    [CharP F p] [Fact p.Prime] [Algebra (ZMod p) F]
    {m k : ℕ} (hm : 0 < m) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (P : Finset (TruncPoly F m × TruncPoly F m))
    (w : TruncPoly F m × TruncPoly F m → ℝ)
    (T : Finset (TruncPoly F m × TruncPoly F m)) :
    ‖∑ ξ ∈ highFreqSet F m k,
        dft2D F m hm (pointWeightFn P w) ξ *
          starRingEnd ℂ (dft2D F m hm (lineCountFn T) ξ)‖ ≤
      ((Fintype.card F : ℝ) ^ (((m + k - 1 : ℕ) : ℝ) / 2)) *
        Real.sqrt (T.card : ℝ) * Real.sqrt (∑ p ∈ P, (w p) ^ 2) := by
  have hq_nn : (0 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.cast_nonneg _
  -- Step 1: Triangle inequality + Cauchy-Schwarz over `highFreqSet F m k`
  have hcs_sq :
      ‖∑ ξ ∈ highFreqSet F m k,
          dft2D F m hm (pointWeightFn P w) ξ *
            starRingEnd ℂ (dft2D F m hm (lineCountFn T) ξ)‖ ^ 2 ≤
        (∑ ξ ∈ highFreqSet F m k, ‖dft2D F m hm (pointWeightFn P w) ξ‖ ^ 2) *
          (∑ ξ ∈ highFreqSet F m k, ‖dft2D F m hm (lineCountFn T) ξ‖ ^ 2) := by
    have htri :
        ‖∑ ξ ∈ highFreqSet F m k,
            dft2D F m hm (pointWeightFn P w) ξ *
              starRingEnd ℂ (dft2D F m hm (lineCountFn T) ξ)‖ ≤
          ∑ ξ ∈ highFreqSet F m k,
            ‖dft2D F m hm (pointWeightFn P w) ξ‖ * ‖dft2D F m hm (lineCountFn T) ξ‖ := by
      calc
        ‖∑ ξ ∈ highFreqSet F m k,
            dft2D F m hm (pointWeightFn P w) ξ *
              starRingEnd ℂ (dft2D F m hm (lineCountFn T) ξ)‖
            ≤ ∑ ξ ∈ highFreqSet F m k,
                ‖dft2D F m hm (pointWeightFn P w) ξ *
                  starRingEnd ℂ (dft2D F m hm (lineCountFn T) ξ)‖ := norm_sum_le _ _
        _ = ∑ ξ ∈ highFreqSet F m k,
              ‖dft2D F m hm (pointWeightFn P w) ξ‖ * ‖dft2D F m hm (lineCountFn T) ξ‖ := by
          refine Finset.sum_congr rfl fun ξ _ => ?_
          rw [norm_mul, Complex.norm_conj]
    calc
      ‖∑ ξ ∈ highFreqSet F m k,
          dft2D F m hm (pointWeightFn P w) ξ *
            starRingEnd ℂ (dft2D F m hm (lineCountFn T) ξ)‖ ^ 2
          ≤ (∑ ξ ∈ highFreqSet F m k,
              ‖dft2D F m hm (pointWeightFn P w) ξ‖ * ‖dft2D F m hm (lineCountFn T) ξ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ ξ ∈ highFreqSet F m k, ‖dft2D F m hm (pointWeightFn P w) ξ‖ ^ 2) *
            (∑ ξ ∈ highFreqSet F m k, ‖dft2D F m hm (lineCountFn T) ξ‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  -- Step 2: Bound the `f`-factor by 2D Parseval
  have hf_bound :
      (∑ ξ ∈ highFreqSet F m k, ‖dft2D F m hm (pointWeightFn P w) ξ‖ ^ 2) ≤
        ∑ p ∈ P, (w p) ^ 2 := by
    calc
      (∑ ξ ∈ highFreqSet F m k, ‖dft2D F m hm (pointWeightFn P w) ξ‖ ^ 2)
          ≤ ∑ ξ : TruncPoly F m × TruncPoly F m, ‖dft2D F m hm (pointWeightFn P w) ξ‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = ∑ x : TruncPoly F m × TruncPoly F m, ‖pointWeightFn P w x‖ ^ 2 :=
        parseval_2D F m hm (pointWeightFn P w)
      _ = ∑ p ∈ P, (w p) ^ 2 := by
        simp only [pointWeightFn]
        have hpt (x : TruncPoly F m × TruncPoly F m) :
            ‖if x ∈ P then (w x : ℂ) else 0‖ ^ 2 = if x ∈ P then (w x) ^ 2 else 0 := by
          split_ifs
          · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
          · simp
        simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter]
  -- Step 3: Bound the `g`-factor by slope fiber decomposition + `slope_solutions_card_le` + 1D Parseval
  let hSlope (a : TruncPoly F m) (ξ₂ : TruncPoly F m) : ℂ :=
    ringDFT (truncPolyResidueChar F m hm)
      (fun b : TruncPoly F m => if (a, b) ∈ T then (1 : ℂ) else 0) ξ₂
  have hpointwise (ξ : TruncPoly F m × TruncPoly F m) (hξ : ξ ∈ highFreqSet F m k) :
      ‖dft2D F m hm (lineCountFn T) ξ‖ ^ 2 ≤
        ((Fintype.card F ^ (k - 1) : ℕ) : ℝ) *
          ∑ a ∈ Finset.univ.filter (fun a : TruncPoly F m => ξ.1 + a * ξ.2 = 0),
            ‖hSlope a ξ.2‖ ^ 2 := by
    set Sξ : Finset (TruncPoly F m) :=
      Finset.univ.filter (fun a : TruncPoly F m => ξ.1 + a * ξ.2 = 0)
    have hgroup : dft2D F m hm (lineCountFn T) ξ = ∑ a ∈ Sξ, hSlope a ξ.2 := by
      rw [dft2D_lineCountFn F hm T ξ]
      have hfib' (a : TruncPoly F m) :
          hSlope a ξ.2 =
            ∑ t ∈ T.filter (fun t => t.1 = a), truncPolyResidueChar F m hm (ξ.2 * t.2) := by
        simp only [hSlope, ringDFT]
        have h1 :
            (∑ b : TruncPoly F m,
                (if (a, b) ∈ T then (1 : ℂ) else 0) * truncPolyResidueChar F m hm (ξ.2 * b)) =
              ∑ b ∈ Finset.univ.filter (fun b : TruncPoly F m => (a, b) ∈ T),
                truncPolyResidueChar F m hm (ξ.2 * b) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs <;> simp
        rw [h1]
        refine Finset.sum_nbij (fun b => (a, b)) ?_ ?_ ?_ ?_
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          exact ⟨hb, trivial⟩
        · intro b₁ _ b₂ _ h
          exact (Prod.mk.inj h).2
        · intro t ht
          simp only [Finset.mem_coe, Finset.mem_filter] at ht
          refine ⟨t.2, ?_, Prod.ext ht.2.symm rfl⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          have hpair : (a, t.2) = t := Prod.ext ht.2.symm rfl
          rw [hpair]
          exact ht.1
        · intro b _
          rfl
      simp_rw [hfib']
      have hrew :
          (∑ a ∈ Sξ, ∑ t ∈ T.filter (fun t => t.1 = a),
              truncPolyResidueChar F m hm (ξ.2 * t.2)) =
            ∑ a ∈ Sξ, ∑ t ∈ T,
              if t.1 = a then truncPolyResidueChar F m hm (ξ.2 * t.2) else 0 := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_filter _ _
      rw [hrew, Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hcond : ξ.1 + t.1 * ξ.2 = 0
      · have ht1 : t.1 ∈ Sξ := by simp [Sξ, hcond]
        simp only [hcond, ↓reduceIte]
        symm
        rw [Finset.sum_eq_single t.1]
        · simp
        · intro a _ hne
          have hne' : t.1 ≠ a := fun h => hne h.symm
          simp [hne']
        · intro hnot
          exact absurd ht1 hnot
      · simp only [hcond, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun a ha => ?_
        simp only [Sξ, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        have hne : t.1 ≠ a := by
          intro h
          rw [h] at hcond
          exact hcond ha
        simp [hne]
    rw [hgroup]
    have htri : ‖∑ a ∈ Sξ, hSlope a ξ.2‖ ≤ ∑ a ∈ Sξ, (1 : ℝ) * ‖hSlope a ξ.2‖ := by
      simpa only [one_mul] using norm_sum_le Sξ (fun a => hSlope a ξ.2)
    have hcs_a :
        (∑ a ∈ Sξ, (1 : ℝ) * ‖hSlope a ξ.2‖) ^ 2 ≤
          (Sξ.card : ℝ) * ∑ a ∈ Sξ, ‖hSlope a ξ.2‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Sξ (fun _ => (1 : ℝ)) (fun a => ‖hSlope a ξ.2‖)
      simpa only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h
    have hcard_le : (Sξ.card : ℝ) ≤ ((Fintype.card F ^ (k - 1) : ℕ) : ℝ) := by
      exact_mod_cast slope_solutions_card_le F hk1 hξ
    have hsum_nn : 0 ≤ ∑ a ∈ Sξ, ‖hSlope a ξ.2‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc
      ‖∑ a ∈ Sξ, hSlope a ξ.2‖ ^ 2
          ≤ (∑ a ∈ Sξ, (1 : ℝ) * ‖hSlope a ξ.2‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (Sξ.card : ℝ) * ∑ a ∈ Sξ, ‖hSlope a ξ.2‖ ^ 2 := hcs_a
      _ ≤ ((Fintype.card F ^ (k - 1) : ℕ) : ℝ) * ∑ a ∈ Sξ, ‖hSlope a ξ.2‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcard_le hsum_nn
  have hg_bound :
      (∑ ξ ∈ highFreqSet F m k, ‖dft2D F m hm (lineCountFn T) ξ‖ ^ 2) ≤
        ((Fintype.card F : ℝ) ^ (m + k - 1)) * (T.card : ℝ) := by
    have hstep1 :
        (∑ ξ ∈ highFreqSet F m k, ‖dft2D F m hm (lineCountFn T) ξ‖ ^ 2) ≤
          ((Fintype.card F ^ (k - 1) : ℕ) : ℝ) *
            ∑ ξ : TruncPoly F m × TruncPoly F m,
              ∑ a ∈ Finset.univ.filter (fun a : TruncPoly F m => ξ.1 + a * ξ.2 = 0),
                ‖hSlope a ξ.2‖ ^ 2 := by
      calc
        (∑ ξ ∈ highFreqSet F m k, ‖dft2D F m hm (lineCountFn T) ξ‖ ^ 2)
            ≤ ∑ ξ ∈ highFreqSet F m k,
                ((Fintype.card F ^ (k - 1) : ℕ) : ℝ) *
                  ∑ a ∈ Finset.univ.filter (fun a : TruncPoly F m => ξ.1 + a * ξ.2 = 0),
                    ‖hSlope a ξ.2‖ ^ 2 :=
          Finset.sum_le_sum fun ξ hξ => hpointwise ξ hξ
        _ = ((Fintype.card F ^ (k - 1) : ℕ) : ℝ) *
              ∑ ξ ∈ highFreqSet F m k,
                ∑ a ∈ Finset.univ.filter (fun a : TruncPoly F m => ξ.1 + a * ξ.2 = 0),
                  ‖hSlope a ξ.2‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ ((Fintype.card F ^ (k - 1) : ℕ) : ℝ) *
              ∑ ξ : TruncPoly F m × TruncPoly F m,
                ∑ a ∈ Finset.univ.filter (fun a : TruncPoly F m => ξ.1 + a * ξ.2 = 0),
                  ‖hSlope a ξ.2‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact Finset.sum_le_univ_sum_of_nonneg fun _ =>
            Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hstep2 :
        (∑ ξ : TruncPoly F m × TruncPoly F m,
            ∑ a ∈ Finset.univ.filter (fun a : TruncPoly F m => ξ.1 + a * ξ.2 = 0),
              ‖hSlope a ξ.2‖ ^ 2) =
          ∑ a : TruncPoly F m, ∑ ξ₂ : TruncPoly F m, ‖hSlope a ξ₂‖ ^ 2 := by
      simp_rw [Finset.sum_filter, Fintype.sum_prod_type]
      trans ∑ ξ₂ : TruncPoly F m, ∑ a : TruncPoly F m, ∑ ξ₁ : TruncPoly F m,
          if ξ₁ + a * ξ₂ = 0 then ‖hSlope a ξ₂‖ ^ 2 else 0
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ξ₂ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun ξ₂ _ => ?_
        rw [Finset.sum_eq_single (-(a * ξ₂))]
        · have h0 : -(a * ξ₂) + a * ξ₂ = 0 := by ring
          simp [h0]
        · intro ξ₁ _ hne
          have hcond : ξ₁ + a * ξ₂ ≠ 0 := by
            intro h0
            apply hne
            calc
              ξ₁ = ξ₁ + a * ξ₂ - a * ξ₂ := by ring
              _ = 0 - a * ξ₂ := by rw [h0]
              _ = -(a * ξ₂) := by ring
          simp [hcond]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
    have hstep3 :
        (∑ a : TruncPoly F m, ∑ ξ₂ : TruncPoly F m, ‖hSlope a ξ₂‖ ^ 2) =
          ((Fintype.card F ^ m : ℕ) : ℝ) * (T.card : ℝ) := by
      have hparse (a : TruncPoly F m) :
          (∑ ξ₂ : TruncPoly F m, ‖hSlope a ξ₂‖ ^ 2) =
            ((Fintype.card F ^ m : ℕ) : ℝ) *
              ∑ b : TruncPoly F m, if (a, b) ∈ T then (1 : ℝ) else 0 := by
        rw [parseval_truncPoly F m hm]
        congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> simp
      simp_rw [hparse, ← Finset.mul_sum]
      congr 1
      have hcardT :
          (∑ a : TruncPoly F m, ∑ b : TruncPoly F m, if (a, b) ∈ T then (1 : ℝ) else 0) =
            (T.card : ℝ) := by
        rw [← Fintype.sum_prod_type
          (fun x : TruncPoly F m × TruncPoly F m => if x ∈ T then (1 : ℝ) else 0)]
        simp [Finset.sum_ite_mem]
      exact hcardT
    have hpow :
        ((Fintype.card F ^ (k - 1) : ℕ) : ℝ) * ((Fintype.card F ^ m : ℕ) : ℝ) =
          (Fintype.card F : ℝ) ^ (m + k - 1) := by
      push_cast
      rw [← pow_add]
      congr 1
      omega
    calc
      (∑ ξ ∈ highFreqSet F m k, ‖dft2D F m hm (lineCountFn T) ξ‖ ^ 2)
          ≤ ((Fintype.card F ^ (k - 1) : ℕ) : ℝ) *
              (((Fintype.card F ^ m : ℕ) : ℝ) * (T.card : ℝ)) := by
        rw [← hstep3, ← hstep2]
        exact hstep1
      _ = ((Fintype.card F ^ (k - 1) : ℕ) : ℝ) * ((Fintype.card F ^ m : ℕ) : ℝ) *
            (T.card : ℝ) := by ring
      _ = ((Fintype.card F : ℝ) ^ (m + k - 1)) * (T.card : ℝ) := by rw [hpow]
  -- Step 4: Combine and take square roots
  have hRHS_nn :
      0 ≤ ((Fintype.card F : ℝ) ^ (((m + k - 1 : ℕ) : ℝ) / 2)) *
        Real.sqrt (T.card : ℝ) * Real.sqrt (∑ p ∈ P, (w p) ^ 2) := by
    positivity
  have hRHS_sq :
      (((Fintype.card F : ℝ) ^ (((m + k - 1 : ℕ) : ℝ) / 2)) *
          Real.sqrt (T.card : ℝ) * Real.sqrt (∑ p ∈ P, (w p) ^ 2)) ^ 2 =
        (∑ p ∈ P, (w p) ^ 2) * (((Fintype.card F : ℝ) ^ (m + k - 1)) * (T.card : ℝ)) := by
    have hpow2 :
        ((Fintype.card F : ℝ) ^ (((m + k - 1 : ℕ) : ℝ) / 2)) ^ 2 =
          (Fintype.card F : ℝ) ^ (m + k - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_nn]
      have hexp : (((m + k - 1 : ℕ) : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((m + k - 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hexp, Real.rpow_natCast]
    have hsw : (Real.sqrt (∑ p ∈ P, (w p) ^ 2)) ^ 2 = ∑ p ∈ P, (w p) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hsT : (Real.sqrt (T.card : ℝ)) ^ 2 = (T.card : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg _)
    calc
      (((Fintype.card F : ℝ) ^ (((m + k - 1 : ℕ) : ℝ) / 2)) *
          Real.sqrt (T.card : ℝ) * Real.sqrt (∑ p ∈ P, (w p) ^ 2)) ^ 2
          = ((Fintype.card F : ℝ) ^ (((m + k - 1 : ℕ) : ℝ) / 2)) ^ 2 *
              (Real.sqrt (T.card : ℝ)) ^ 2 * (Real.sqrt (∑ p ∈ P, (w p) ^ 2)) ^ 2 := by ring
      _ = ((Fintype.card F : ℝ) ^ (m + k - 1)) * (T.card : ℝ) * (∑ p ∈ P, (w p) ^ 2) := by
        rw [hpow2, hsT, hsw]
      _ = (∑ p ∈ P, (w p) ^ 2) * (((Fintype.card F : ℝ) ^ (m + k - 1)) * (T.card : ℝ)) := by ring
  have hsq_le :
      ‖∑ ξ ∈ highFreqSet F m k,
          dft2D F m hm (pointWeightFn P w) ξ *
            starRingEnd ℂ (dft2D F m hm (lineCountFn T) ξ)‖ ^ 2 ≤
        (((Fintype.card F : ℝ) ^ (((m + k - 1 : ℕ) : ℝ) / 2)) *
            Real.sqrt (T.card : ℝ) * Real.sqrt (∑ p ∈ P, (w p) ^ 2)) ^ 2 := by
    rw [hRHS_sq]
    have hf_nn : 0 ≤ ∑ ξ ∈ highFreqSet F m k, ‖dft2D F m hm (pointWeightFn P w) ξ‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hg_nn : 0 ≤ ∑ ξ ∈ highFreqSet F m k, ‖dft2D F m hm (lineCountFn T) ξ‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hw_nn : 0 ≤ ∑ p ∈ P, (w p) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact hcs_sq.trans (mul_le_mul hf_bound hg_bound hg_nn hw_nn)
  exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) hRHS_nn hsq_le

/-- **Two-Sided Exact Finite-Ring High-Low Incidence Bound**:
`|weightedIncidence P w T - q^{-k} * thickenedIncidence k P w T| ≤ q^{(m + k - 1)/2} * √|T| * √(∑_{p ∈ P} w(p)^2)`. -/
theorem finite_ring_high_low_incidence_abs
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F]
    [CharP F p] [Fact p.Prime] [Algebra (ZMod p) F]
    {m k : ℕ} (hm : 0 < m) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (P : Finset (TruncPoly F m × TruncPoly F m))
    (w : TruncPoly F m × TruncPoly F m → ℝ)
    (T : Finset (TruncPoly F m × TruncPoly F m)) :
    |weightedIncidence P w T -
        ((Fintype.card F : ℝ) ^ (-(k : ℤ))) * thickenedIncidence k P w T| ≤
      ((Fintype.card F : ℝ) ^ (((m + k - 1 : ℕ) : ℝ) / 2)) *
        Real.sqrt (T.card : ℝ) * Real.sqrt (∑ p ∈ P, (w p) ^ 2) := by
  have hplanch := plancherel_2D F m hm (pointWeightFn P w) (lineCountFn T)
  rw [spatial_pairing_eq_weightedIncidence] at hplanch
  have hsplit :
      (∑ ξ : TruncPoly F m × TruncPoly F m,
          dft2D F m hm (pointWeightFn P w) ξ *
            starRingEnd ℂ (dft2D F m hm (lineCountFn T) ξ)) =
        (∑ ξ ∈ lowFreqSet F m k,
            dft2D F m hm (pointWeightFn P w) ξ *
              starRingEnd ℂ (dft2D F m hm (lineCountFn T) ξ)) +
        (∑ ξ ∈ highFreqSet F m k,
            dft2D F m hm (pointWeightFn P w) ξ *
              starRingEnd ℂ (dft2D F m hm (lineCountFn T) ξ)) := by
    simpa only [lowFreqSet, highFreqSet] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun ξ : TruncPoly F m × TruncPoly F m =>
          (∀ j : Fin m, j.1 < k → ξ.1.coeff j = 0) ∧
          (∀ j : Fin m, j.1 < k → ξ.2.coeff j = 0))
        (fun ξ =>
          dft2D F m hm (pointWeightFn P w) ξ *
            starRingEnd ℂ (dft2D F m hm (lineCountFn T) ξ))).symm
  rw [hsplit, high_low_low_term_eq F hm hkm P w T] at hplanch
  have hdiff :
      ((weightedIncidence P w T -
          ((Fintype.card F : ℝ) ^ (-(k : ℤ))) * thickenedIncidence k P w T : ℝ) : ℂ) =
        ∑ ξ ∈ highFreqSet F m k,
          dft2D F m hm (pointWeightFn P w) ξ *
            starRingEnd ℂ (dft2D F m hm (lineCountFn T) ξ) := by
    push_cast
    linear_combination -hplanch
  have habs :
      |weightedIncidence P w T -
          ((Fintype.card F : ℝ) ^ (-(k : ℤ))) * thickenedIncidence k P w T| =
        ‖∑ ξ ∈ highFreqSet F m k,
            dft2D F m hm (pointWeightFn P w) ξ *
              starRingEnd ℂ (dft2D F m hm (lineCountFn T) ξ)‖ := by
    rw [← hdiff, Complex.norm_real, Real.norm_eq_abs]
  rw [habs]
  exact high_low_high_term_le F hm hk1 hkm P w T

/-- **(c) Combined Exact Finite-Ring High-Low Incidence Theorem**:
for any `1 ≤ k ≤ m`, point set `P ⊆ R_m^2`, weights `w : R_m^2 → ℝ`, and line set `T ⊆ R_m^2`:
`weightedIncidence P w T ≤ q^{(m + k - 1)/2} * √|T| * √(∑_{p ∈ P} w(p)^2) + q^{-k} * thickenedIncidence k P w T`. -/
theorem finite_ring_high_low_incidence
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F]
    [CharP F p] [Fact p.Prime] [Algebra (ZMod p) F]
    {m k : ℕ} (hm : 0 < m) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (P : Finset (TruncPoly F m × TruncPoly F m))
    (w : TruncPoly F m × TruncPoly F m → ℝ)
    (T : Finset (TruncPoly F m × TruncPoly F m)) :
    weightedIncidence P w T ≤
      ((Fintype.card F : ℝ) ^ (((m + k - 1 : ℕ) : ℝ) / 2)) *
        Real.sqrt (T.card : ℝ) * Real.sqrt (∑ p ∈ P, (w p) ^ 2) +
        ((Fintype.card F : ℝ) ^ (-(k : ℤ))) * thickenedIncidence k P w T := by
  have h := (abs_sub_le_iff.mp (finite_ring_high_low_incidence_abs F hm hk1 hkm P w T)).1
  linarith

end HighLowIncidence

/-! ## Section 3: Exact Finite-Ring Falconer–Mattila `L²` Projection Theorem -/

section FalconerProjection

/-- Pushforward of a 2D measure `μ : R_m × R_m → ℝ` under the linear projection
`π_θ(x, y) = x + θ * y`: `(projPush θ μ)(z) = ∑ y, μ(z - θ * y, y)`. -/
def projPush {F : Type*} [CommRing F] [Fintype F] {m : ℕ}
    (θ : TruncPoly F m) (μ : TruncPoly F m × TruncPoly F m → ℝ) (z : TruncPoly F m) : ℝ :=
  ∑ y : TruncPoly F m, μ (z - θ * y, y)

/-- Pushforward of a 1D measure `σ : R_m → ℝ` under truncation `truncMap hk : R_m → R_k`. -/
def pushProj {F : Type*} [Fintype F] [DecidableEq F] {m k : ℕ} (hk : k ≤ m)
    (σ : TruncPoly F m → ℝ) (y : TruncPoly F k) : ℝ :=
  ∑ θ ∈ Finset.univ.filter (fun θ : TruncPoly F m => truncMap hk θ = y), σ θ

/-- Pushforward of a 2D measure `μ : R_m × R_m → ℝ` under `truncMap hk × truncMap hk`. -/
def pushProj2D {F : Type*} [Fintype F] [DecidableEq F] {m k : ℕ} (hk : k ≤ m)
    (μ : TruncPoly F m × TruncPoly F m → ℝ) (u : TruncPoly F k × TruncPoly F k) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : TruncPoly F m × TruncPoly F m =>
      truncMap hk p.1 = u.1 ∧ truncMap hk p.2 = u.2), μ p

/-- Squared `ℓ²` norm of a 2D real-valued function on `TruncPoly F k × TruncPoly F k`. -/
def l2NormSq2D {F : Type*} [Fintype F] {k : ℕ}
    (μ : TruncPoly F k × TruncPoly F k → ℝ) : ℝ :=
  ∑ u : TruncPoly F k × TruncPoly F k, (μ u) ^ 2

/-- Maximum fiber weight of `pushProj hk σ` over `TruncPoly F k`. -/
noncomputable def maxPushProj {F : Type*} [Fintype F] [DecidableEq F] [Zero F]
    {m k : ℕ} (hk : k ≤ m) (σ : TruncPoly F m → ℝ) : ℝ :=
  Finset.univ.sup' ⟨(0 : TruncPoly F k), Finset.mem_univ _⟩ (pushProj hk σ)

lemma pushProj_le_maxPushProj {F : Type*} [Fintype F] [DecidableEq F] [Zero F]
    {m k : ℕ} (hk : k ≤ m) (σ : TruncPoly F m → ℝ) (y : TruncPoly F k) :
    pushProj hk σ y ≤ maxPushProj hk σ :=
  Finset.le_sup' (pushProj hk σ) (Finset.mem_univ y)

lemma maxPushProj_le_iff {F : Type*} [Fintype F] [DecidableEq F] [Zero F]
    {m k : ℕ} (hk : k ≤ m) (σ : TruncPoly F m → ℝ) (M : ℝ) :
    maxPushProj hk σ ≤ M ↔ ∀ y : TruncPoly F k, pushProj hk σ y ≤ M := by
  constructor
  · intro h y
    exact (pushProj_le_maxPushProj hk σ y).trans h
  · intro h
    exact Finset.sup'_le _ _ fun y _ => h y

/-- Projection image `π_θ(G) = {p.1 + θ * p.2 | p ∈ G}` in `TruncPoly F m`. -/
def projImage {F : Type*} [CommRing F] [DecidableEq F] {m : ℕ}
    (θ : TruncPoly F m) (G : Finset (TruncPoly F m × TruncPoly F m)) :
    Finset (TruncPoly F m) :=
  G.image fun p => p.1 + θ * p.2

/-- Shift-down map extracting coefficients `r, r + 1, ..., m - 1` into `TruncPoly F (m - r)`. -/
def shiftDown {F : Type*} {m r : ℕ} (hr : r ≤ m) (ξ : TruncPoly F m) : TruncPoly F (m - r) :=
  ⟨fun j => ξ.coeff ⟨r + j.1, by omega⟩⟩

/-- Shift-up map embedding `TruncPoly F (m - r)` into `t^r R_m ⊆ TruncPoly F m`. -/
def shiftUp {F : Type*} [Zero F] {m r : ℕ} (hr : r ≤ m) (η : TruncPoly F (m - r)) :
    TruncPoly F m :=
  ⟨fun i => if h : r ≤ i.1 then η.coeff ⟨i.1 - r, by omega⟩ else 0⟩

@[simp] lemma shiftDown_coeff {F : Type*} {m r : ℕ} (hr : r ≤ m)
    (ξ : TruncPoly F m) (j : Fin (m - r)) :
    (shiftDown hr ξ).coeff j = ξ.coeff ⟨r + j.1, by omega⟩ := rfl

lemma shiftDown_shiftUp {F : Type*} [Zero F] {m r : ℕ} (hr : r ≤ m)
    (η : TruncPoly F (m - r)) :
    shiftDown hr (shiftUp hr η) = η := by
  ext j
  have h : r ≤ r + j.1 := Nat.le_add_right r j.1
  simp only [shiftDown_coeff, shiftUp, h, ↓reduceDIte]
  congr 1
  apply Fin.ext
  dsimp
  omega

lemma shiftUp_shiftDown {F : Type*} [Zero F] {m r : ℕ} (hr : r ≤ m)
    {ξ : TruncPoly F m} (hξ : ∀ j : Fin m, j.1 < r → ξ.coeff j = 0) :
    shiftUp hr (shiftDown hr ξ) = ξ := by
  ext i
  by_cases h : r ≤ i.1
  · simp only [shiftUp, h, ↓reduceDIte, shiftDown_coeff]
    congr 1
    apply Fin.ext
    dsimp
    omega
  · simp only [shiftUp, h, ↓reduceDIte]
    exact (hξ i (by omega)).symm

/-- For `ξ ∈ t^r R_m`, shifting down `θ * ξ` equals `truncMap (m - r) θ * shiftDown ξ`. -/
lemma shiftDown_mul {F : Type*} [CommRing F] {m r : ℕ} (hr : r ≤ m)
    (θ : TruncPoly F m) {ξ : TruncPoly F m} (hξ : ∀ j : Fin m, j.1 < r → ξ.coeff j = 0) :
    shiftDown hr (θ * ξ) = truncMap (Nat.sub_le m r) θ * shiftDown hr ξ := by
  ext j
  simp only [shiftDown_coeff, TruncPoly.mul_coeff, truncMap_coeff]
  let embU : Fin (m - r) ↪ Fin m :=
    ⟨fun a => ⟨a.1, by omega⟩, fun a₁ a₂ h => Fin.ext (Fin.mk.inj h)⟩
  let embV : Fin (m - r) ↪ Fin m :=
    ⟨fun b => ⟨r + b.1, by omega⟩, fun b₁ b₂ h => Fin.ext (by have := Fin.mk.inj h; omega)⟩
  have hembU (a : Fin (m - r)) : embU a = ⟨a.1, by omega⟩ := rfl
  have hembV (b : Fin (m - r)) : embV b = ⟨r + b.1, by omega⟩ := rfl
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embU))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embV))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [hembU, hembV]
      have heq : a.1 + (r + b.1) = r + j.1 ↔ a.1 + b.1 = j.1 := by omega
      simp only [heq]
    · intro v _ hvnot
      split_ifs with huv
      · by_cases hvr : v.1 < r
        · rw [hξ v hvr, mul_zero]
        · exfalso
          apply hvnot
          rw [Finset.mem_map]
          rw [hembU] at huv
          have hvr_lt : v.1 - r < m - r := by dsimp at huv; omega
          refine ⟨⟨v.1 - r, hvr_lt⟩, Finset.mem_univ _, Fin.ext ?_⟩
          rw [hembV]
          dsimp
          omega
      · rfl
  · intro u _ hunot
    refine Finset.sum_eq_zero fun v _ => ?_
    split_ifs with huv
    · by_cases hvr : v.1 < r
      · rw [hξ v hvr, mul_zero]
      · exfalso
        apply hunot
        rw [Finset.mem_map]
        have hu_lt : u.1 < m - r := by omega
        exact ⟨⟨u.1, hu_lt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · rfl

/-- Top-coefficient descent identity for `ξ ∈ t^r R_m` (`r < m`):
`(ξ * x)_{m - 1} = (shiftDown ξ * truncMap (m - r) x)_{m - r - 1}`. -/
lemma topCoeff_mul_eq_shiftDown_mul_truncMap {F : Type*} [CommRing F]
    {m r : ℕ} (hr : r < m)
    {ξ : TruncPoly F m} (hξ : ∀ j : Fin m, j.1 < r → ξ.coeff j = 0)
    (x : TruncPoly F m) :
    (ξ * x).coeff ⟨m - 1, by omega⟩ =
      (shiftDown hr.le ξ * truncMap (Nat.sub_le m r) x).coeff ⟨m - r - 1, by omega⟩ := by
  simp only [TruncPoly.mul_coeff, shiftDown_coeff, truncMap_coeff]
  let embU : Fin (m - r) ↪ Fin m :=
    ⟨fun a => ⟨r + a.1, by omega⟩, fun a₁ a₂ h => Fin.ext (by have := Fin.mk.inj h; omega)⟩
  let embV : Fin (m - r) ↪ Fin m :=
    ⟨fun b => ⟨b.1, by omega⟩, fun b₁ b₂ h => Fin.ext (Fin.mk.inj h)⟩
  have hembU (a : Fin (m - r)) : embU a = ⟨r + a.1, by omega⟩ := rfl
  have hembV (b : Fin (m - r)) : embV b = ⟨b.1, by omega⟩ := rfl
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embU))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embV))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [hembU, hembV]
      have heq : r + a.1 + b.1 = m - 1 ↔ a.1 + b.1 = m - r - 1 := by omega
      simp only [heq]
    · intro v _ hvnot
      split_ifs with huv
      · exfalso
        apply hvnot
        rw [Finset.mem_map]
        rw [hembU] at huv
        have hv_lt : v.1 < m - r := by dsimp at huv; omega
        exact ⟨⟨v.1, hv_lt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · rfl
  · intro u _ hunot
    refine Finset.sum_eq_zero fun v _ => ?_
    split_ifs with huv
    · by_cases hur : u.1 < r
      · rw [hξ u hur, zero_mul]
      · exfalso
        apply hunot
        rw [Finset.mem_map]
        have hu_lt : u.1 - r < m - r := by omega
        refine ⟨⟨u.1 - r, hu_lt⟩, Finset.mem_univ _, Fin.ext ?_⟩
        rw [hembU]
        dsimp
        omega
    · rfl

/-- Fourier descent identity: for `(ξ₁, ξ₂) ∈ (t^r R_m)^2` (`r < m`), the unnormalized 2D DFT
of `μ` at `(ξ₁, ξ₂)` equals the unnormalized 2D DFT of `pushProj2D (m - r) μ` at
`(shiftDown ξ₁, shiftDown ξ₂)`. -/
lemma dft2D_unnorm_eq_pushProj2D
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F]
    [CharP F p] [Fact p.Prime] [Algebra (ZMod p) F]
    {m r : ℕ} (hm : 0 < m) (hr : r < m)
    (μ : TruncPoly F m × TruncPoly F m → ℝ)
    {ξ₁ ξ₂ : TruncPoly F m}
    (hξ₁ : ∀ j : Fin m, j.1 < r → ξ₁.coeff j = 0)
    (hξ₂ : ∀ j : Fin m, j.1 < r → ξ₂.coeff j = 0) :
    dft2D_unnorm F m hm (fun x => (μ x : ℂ)) (ξ₁, ξ₂) =
      dft2D_unnorm F (m - r) (by omega)
        (fun u => (pushProj2D (Nat.sub_le m r) μ u : ℂ))
        (shiftDown hr.le ξ₁, shiftDown hr.le ξ₂) := by
  have hk_pos : 0 < m - r := by omega
  have hchar (x : TruncPoly F m × TruncPoly F m) :
      truncPolyResidueChar F m hm (ξ₁ * x.1 + ξ₂ * x.2) =
        truncPolyResidueChar F (m - r) hk_pos
          (shiftDown hr.le ξ₁ * truncMap (Nat.sub_le m r) x.1 +
            shiftDown hr.le ξ₂ * truncMap (Nat.sub_le m r) x.2) := by
    simp only [truncPolyResidueChar, AddChar.compAddMonoidHom_apply, AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe, topCoeffAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      TruncPoly.add_coeff]
    rw [topCoeff_mul_eq_shiftDown_mul_truncMap hr hξ₁ x.1,
      topCoeff_mul_eq_shiftDown_mul_truncMap hr hξ₂ x.2]
  simp only [dft2D_unnorm]
  simp_rw [hchar]
  have hfiber :
      (∑ x : TruncPoly F m × TruncPoly F m,
          (μ x : ℂ) * truncPolyResidueChar F (m - r) hk_pos
            (shiftDown hr.le ξ₁ * truncMap (Nat.sub_le m r) x.1 +
              shiftDown hr.le ξ₂ * truncMap (Nat.sub_le m r) x.2)) =
        ∑ u : TruncPoly F (m - r) × TruncPoly F (m - r),
          ∑ x ∈ Finset.univ.filter (fun x : TruncPoly F m × TruncPoly F m =>
              (truncMap (Nat.sub_le m r) x.1, truncMap (Nat.sub_le m r) x.2) = u),
            (μ x : ℂ) * truncPolyResidueChar F (m - r) hk_pos
              (shiftDown hr.le ξ₁ * truncMap (Nat.sub_le m r) x.1 +
                shiftDown hr.le ξ₂ * truncMap (Nat.sub_le m r) x.2) :=
    (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
  rw [hfiber]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [pushProj2D, Complex.ofReal_sum, Finset.sum_mul]
  have hfilt :
      (Finset.univ.filter fun x : TruncPoly F m × TruncPoly F m =>
          (truncMap (Nat.sub_le m r) x.1, truncMap (Nat.sub_le m r) x.2) = u) =
        Finset.univ.filter fun x : TruncPoly F m × TruncPoly F m =>
          truncMap (Nat.sub_le m r) x.1 = u.1 ∧ truncMap (Nat.sub_le m r) x.2 = u.2 := by
    ext x
    simp [Prod.ext_iff]
  rw [hfilt]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  rw [hx.1, hx.2]

/-- Fourier transform of the projection pushforward `projPush θ μ` equals the 2D Fourier transform
restricted to the slice `(ζ, θ * ζ)`. -/
lemma ringDFT_projPush
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F]
    [CharP F p] [Fact p.Prime] [Algebra (ZMod p) F]
    {m : ℕ} (hm : 0 < m)
    (θ : TruncPoly F m) (μ : TruncPoly F m × TruncPoly F m → ℝ) (ζ : TruncPoly F m) :
    ringDFT (truncPolyResidueChar F m hm) (fun z => (projPush θ μ z : ℂ)) ζ =
      dft2D_unnorm F m hm (fun x => (μ x : ℂ)) (ζ, θ * ζ) := by
  simp only [ringDFT, projPush, dft2D_unnorm, Complex.ofReal_sum, Finset.sum_mul]
  trans ∑ y : TruncPoly F m, ∑ z : TruncPoly F m,
      (μ (z - θ * y, y) : ℂ) * truncPolyResidueChar F m hm (ζ * z)
  · exact Finset.sum_comm
  trans ∑ y : TruncPoly F m, ∑ x : TruncPoly F m,
      (μ (x, y) : ℂ) * truncPolyResidueChar F m hm (ζ * x + θ * ζ * y)
  · refine Finset.sum_congr rfl fun y _ => ?_
    refine Fintype.sum_equiv (Equiv.subRight (θ * y)) _ _ fun z => ?_
    simp only [Equiv.subRight_apply]
    congr 2
    ring
  · rw [Finset.sum_comm, ← Fintype.sum_prod_type
      (fun x : TruncPoly F m × TruncPoly F m =>
        (μ x : ℂ) * truncPolyResidueChar F m hm (ζ * x.1 + θ * ζ * x.2))]

/-- **Exact Parseval Identity for Projections on `TruncPoly F m × TruncPoly F m`**:
`∑ θ, σ θ * l2NormSq (projPush θ μ) = q^{-m} * ∑ ζ, ∑ θ, σ θ * ‖dft2D_unnorm μ (ζ, θ * ζ)‖^2`. -/
theorem falconer_proj_parseval
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F]
    [CharP F p] [Fact p.Prime] [Algebra (ZMod p) F]
    {m : ℕ} (hm : 0 < m)
    (σ : TruncPoly F m → ℝ) (μ : TruncPoly F m × TruncPoly F m → ℝ) :
    (∑ θ : TruncPoly F m, σ θ * l2NormSq (projPush θ μ)) =
      ((Fintype.card F : ℝ) ^ (-(m : ℤ))) *
        ∑ ζ : TruncPoly F m, ∑ θ : TruncPoly F m,
          σ θ * ‖dft2D_unnorm F m hm (fun x => (μ x : ℂ)) (ζ, θ * ζ)‖ ^ 2 := by
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  have hqm_ne : ((Fintype.card F : ℝ) ^ m) ≠ 0 := pow_ne_zero m hq_pos.ne'
  have hsingle (θ : TruncPoly F m) :
      l2NormSq (projPush θ μ) =
        ((Fintype.card F : ℝ) ^ (-(m : ℤ))) *
          ∑ ζ : TruncPoly F m,
            ‖dft2D_unnorm F m hm (fun x => (μ x : ℂ)) (ζ, θ * ζ)‖ ^ 2 := by
    have hp := parseval_truncPoly F m hm (fun z => (projPush θ μ z : ℂ))
    simp_rw [ringDFT_projPush F hm θ μ] at hp
    have hl2 :
        (∑ z : TruncPoly F m, ‖(projPush θ μ z : ℂ)‖ ^ 2) = l2NormSq (projPush θ μ) := by
      simp only [l2NormSq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hl2] at hp
    have hcast : ((Fintype.card F ^ m : ℕ) : ℝ) = (Fintype.card F : ℝ) ^ m := by push_cast; rfl
    rw [hcast] at hp
    calc
      l2NormSq (projPush θ μ)
          = ((Fintype.card F : ℝ) ^ m)⁻¹ * ((Fintype.card F : ℝ) ^ m * l2NormSq (projPush θ μ)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hqm_ne, one_mul]
      _ = ((Fintype.card F : ℝ) ^ (-(m : ℤ))) *
            ∑ ζ : TruncPoly F m,
              ‖dft2D_unnorm F m hm (fun x => (μ x : ℂ)) (ζ, θ * ζ)‖ ^ 2 := by
        rw [← hp, zpow_neg, zpow_natCast]
  simp_rw [hsingle]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  ring

/-- Helper: valuation of a nonzero element `ζ : TruncPoly F m` as the index of its first nonzero
coefficient. -/
private noncomputable def truncVal {F : Type*} [Zero F] {m : ℕ}
    (ζ : TruncPoly F m) (hζ : ζ ≠ 0) : ℕ := by
  classical
  have hex : ∃ n : ℕ, ∃ hn : n < m, ζ.coeff ⟨n, hn⟩ ≠ 0 := by
    by_contra h
    push Not at h
    apply hζ
    ext i
    exact h i.1 i.2
  exact Nat.find hex

private lemma truncVal_lt {F : Type*} [Zero F] {m : ℕ}
    {ζ : TruncPoly F m} (hζ : ζ ≠ 0) : truncVal ζ hζ < m := by
  classical
  have hex : ∃ n : ℕ, ∃ hn : n < m, ζ.coeff ⟨n, hn⟩ ≠ 0 := by
    by_contra h
    push Not at h
    apply hζ
    ext i
    exact h i.1 i.2
  exact (Nat.find_spec hex).1

private lemma truncVal_coeff_ne_zero {F : Type*} [Zero F] {m : ℕ}
    {ζ : TruncPoly F m} (hζ : ζ ≠ 0) :
    ζ.coeff ⟨truncVal ζ hζ, truncVal_lt hζ⟩ ≠ 0 := by
  classical
  have hex : ∃ n : ℕ, ∃ hn : n < m, ζ.coeff ⟨n, hn⟩ ≠ 0 := by
    by_contra h
    push Not at h
    apply hζ
    ext i
    exact h i.1 i.2
  exact (Nat.find_spec hex).2

private lemma truncVal_coeff_eq_zero {F : Type*} [Zero F] {m : ℕ}
    {ζ : TruncPoly F m} (hζ : ζ ≠ 0) (j : Fin m) (hj : j.1 < truncVal ζ hζ) :
    ζ.coeff j = 0 := by
  classical
  have hex : ∃ n : ℕ, ∃ hn : n < m, ζ.coeff ⟨n, hn⟩ ≠ 0 := by
    by_contra h
    push Not at h
    apply hζ
    ext i
    exact h i.1 i.2
  by_contra hne
  exact Nat.find_min hex hj ⟨j.2, hne⟩

/-- Single valuation-shell bound for `r < m`:
`∑_{ζ ∈ Shell(r)} ∑_θ σ θ * ‖dft2D_unnorm μ (ζ, θ * ζ)‖^2 ≤ maxPushProj (m - r) σ * q^{2*(m - r)} * l2NormSq2D (pushProj2D (m - r) μ)`. -/
lemma falconer_shell_bound
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F]
    [CharP F p] [Fact p.Prime] [Algebra (ZMod p) F]
    {m r : ℕ} (hm : 0 < m) (hr : r < m)
    (σ : TruncPoly F m → ℝ) (hσ0 : ∀ θ, 0 ≤ σ θ)
    (μ : TruncPoly F m × TruncPoly F m → ℝ) :
    (∑ ζ ∈ Finset.univ.filter (fun ζ : TruncPoly F m =>
        (∀ j : Fin m, j.1 < r → ζ.coeff j = 0) ∧ ζ.coeff ⟨r, hr⟩ ≠ 0),
        ∑ θ : TruncPoly F m,
          σ θ * ‖dft2D_unnorm F m hm (fun x => (μ x : ℂ)) (ζ, θ * ζ)‖ ^ 2) ≤
      maxPushProj (Nat.sub_le m r) σ *
        ((Fintype.card F : ℝ) ^ (2 * (m - r))) *
        l2NormSq2D (pushProj2D (Nat.sub_le m r) μ) := by
  have hk_pos : 0 < m - r := by omega
  set k := m - r
  set Shell : Finset (TruncPoly F m) :=
    Finset.univ.filter (fun ζ : TruncPoly F m =>
      (∀ j : Fin m, j.1 < r → ζ.coeff j = 0) ∧ ζ.coeff ⟨r, hr⟩ ≠ 0)
  set Units_k : Finset (TruncPoly F k) :=
    Finset.univ.filter (fun η : TruncPoly F k => η.coeff ⟨0, hk_pos⟩ ≠ 0)
  set μ_k : TruncPoly F k × TruncPoly F k → ℝ := pushProj2D (Nat.sub_le m r) μ
  set M_k : ℝ := maxPushProj (Nat.sub_le m r) σ
  have hM_nn : 0 ≤ M_k := by
    have h0 : 0 ≤ pushProj (Nat.sub_le m r) σ 0 :=
      Finset.sum_nonneg fun θ _ => hσ0 θ
    exact le_trans h0 (pushProj_le_maxPushProj (Nat.sub_le m r) σ 0)
  -- Step 1: Rewrite the shell sum in terms of `Units_k` and `pushProj`
  have hrew_shell :
      (∑ ζ ∈ Shell, ∑ θ : TruncPoly F m,
          σ θ * ‖dft2D_unnorm F m hm (fun x => (μ x : ℂ)) (ζ, θ * ζ)‖ ^ 2) =
        ∑ η ∈ Units_k, ∑ y : TruncPoly F k,
          pushProj (Nat.sub_le m r) σ y *
            ‖dft2D_unnorm F k hk_pos (fun u => (μ_k u : ℂ)) (η, y * η)‖ ^ 2 := by
    refine Finset.sum_nbij (fun ζ => shiftDown hr.le ζ) ?_ ?_ ?_ ?_
    · intro ζ hζ
      simp only [Shell, Units_k, Finset.mem_filter, Finset.mem_univ, true_and] at hζ ⊢
      simpa only [shiftDown_coeff, add_zero] using hζ.2
    · intro ζ₁ hζ₁ ζ₂ hζ₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Shell, Finset.mem_filter, Finset.mem_univ, true_and] at hζ₁ hζ₂
      rw [← shiftUp_shiftDown hr.le hζ₁.1, ← shiftUp_shiftDown hr.le hζ₂.1, heq]
    · intro η hη
      simp only [Finset.mem_coe, Units_k, Finset.mem_filter, Finset.mem_univ, true_and] at hη
      refine ⟨shiftUp hr.le η, ?_, shiftDown_shiftUp hr.le η⟩
      simp only [Finset.mem_coe, Shell, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun j hj => ?_, ?_⟩
      · have hnot : ¬ (r ≤ j.1) := by omega
        simp [shiftUp, hnot]
      · have hle : r ≤ r := le_rfl
        simp only [shiftUp, hle, ↓reduceDIte]
        simpa [Nat.sub_self] using hη
    · intro ζ hζ
      simp only [Shell, Finset.mem_filter, Finset.mem_univ, true_and] at hζ
      have hθ_rew (θ : TruncPoly F m) :
          dft2D_unnorm F m hm (fun x => (μ x : ℂ)) (ζ, θ * ζ) =
            dft2D_unnorm F k hk_pos (fun u => (μ_k u : ℂ))
              (shiftDown hr.le ζ, truncMap (Nat.sub_le m r) θ * shiftDown hr.le ζ) := by
        have hθζ : ∀ j : Fin m, j.1 < r → (θ * ζ).coeff j = 0 := by
          have hmem : ζ ∈ truncPolyIdeal F m r := hζ.1
          exact (truncPolyIdeal F m r).mul_mem_left θ hmem
        rw [dft2D_unnorm_eq_pushProj2D F hm hr μ hζ.1 hθζ, shiftDown_mul hr.le θ hζ.1]
      simp_rw [hθ_rew]
      have hfib :
          (∑ θ : TruncPoly F m,
              σ θ * ‖dft2D_unnorm F k hk_pos (fun u => (μ_k u : ℂ))
                (shiftDown hr.le ζ, truncMap (Nat.sub_le m r) θ * shiftDown hr.le ζ)‖ ^ 2) =
            ∑ y : TruncPoly F k,
              ∑ θ ∈ Finset.univ.filter (fun θ : TruncPoly F m => truncMap (Nat.sub_le m r) θ = y),
                σ θ * ‖dft2D_unnorm F k hk_pos (fun u => (μ_k u : ℂ))
                  (shiftDown hr.le ζ, truncMap (Nat.sub_le m r) θ * shiftDown hr.le ζ)‖ ^ 2 :=
        (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
      rw [hfib]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [pushProj, Finset.sum_mul]
      refine Finset.sum_congr rfl fun θ hθ => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθ
      rw [hθ]
  -- Step 2: Bound `pushProj σ y ≤ M_k` and reindex `y * η` using bijectivity of multiplication by a unit
  have hunit_sum (η : TruncPoly F k) (hη : η ∈ Units_k) :
      (∑ y : TruncPoly F k,
          ‖dft2D_unnorm F k hk_pos (fun u => (μ_k u : ℂ)) (η, y * η)‖ ^ 2) =
        ∑ ξ₂ : TruncPoly F k,
          ‖dft2D_unnorm F k hk_pos (fun u => (μ_k u : ℂ)) (η, ξ₂)‖ ^ 2 := by
    simp only [Units_k, Finset.mem_filter, Finset.mem_univ, true_and] at hη
    have hinj : Function.Injective (fun y : TruncPoly F k => y * η) := by
      have hleft := TruncPoly.mulLeft_injective_of_coeff_zero_ne_zero hk_pos hη
      intro y₁ y₂ h
      exact hleft (by simpa only [mul_comm] using h)
    have hbij : Function.Bijective (fun y : TruncPoly F k => y * η) :=
      Finite.injective_iff_bijective.mp hinj
    exact Fintype.sum_equiv (Equiv.ofBijective _ hbij) _ _ (fun _ => rfl)
  -- Step 3: Apply 2D Parseval on `R_k × R_k`
  have hparseval_k :
      (∑ ξ : TruncPoly F k × TruncPoly F k,
          ‖dft2D_unnorm F k hk_pos (fun u => (μ_k u : ℂ)) ξ‖ ^ 2) =
        ((Fintype.card F : ℝ) ^ (2 * k)) * l2NormSq2D μ_k := by
    have hp := parseval_2D_unnorm F k hk_pos (fun u => (μ_k u : ℂ))
    have hl2 :
        (∑ u : TruncPoly F k × TruncPoly F k, ‖(μ_k u : ℂ)‖ ^ 2) = l2NormSq2D μ_k := by
      simp only [l2NormSq2D, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rwa [hl2] at hp
  rw [hrew_shell]
  calc
    (∑ η ∈ Units_k, ∑ y : TruncPoly F k,
        pushProj (Nat.sub_le m r) σ y *
          ‖dft2D_unnorm F k hk_pos (fun u => (μ_k u : ℂ)) (η, y * η)‖ ^ 2)
        ≤ ∑ η ∈ Units_k, ∑ y : TruncPoly F k,
            M_k * ‖dft2D_unnorm F k hk_pos (fun u => (μ_k u : ℂ)) (η, y * η)‖ ^ 2 :=
      Finset.sum_le_sum fun η _ => Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_right (pushProj_le_maxPushProj (Nat.sub_le m r) σ y) (sq_nonneg _)
    _ = M_k * ∑ η ∈ Units_k, ∑ y : TruncPoly F k,
          ‖dft2D_unnorm F k hk_pos (fun u => (μ_k u : ℂ)) (η, y * η)‖ ^ 2 := by
      simp_rw [← Finset.mul_sum]
    _ = M_k * ∑ η ∈ Units_k, ∑ ξ₂ : TruncPoly F k,
          ‖dft2D_unnorm F k hk_pos (fun u => (μ_k u : ℂ)) (η, ξ₂)‖ ^ 2 := by
      congr 1
      refine Finset.sum_congr rfl fun η hη => hunit_sum η hη
    _ ≤ M_k * ∑ ξ₁ : TruncPoly F k, ∑ ξ₂ : TruncPoly F k,
          ‖dft2D_unnorm F k hk_pos (fun u => (μ_k u : ℂ)) (ξ₁, ξ₂)‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ hM_nn
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    _ = M_k * (((Fintype.card F : ℝ) ^ (2 * k)) * l2NormSq2D μ_k) := by
      rw [← Fintype.sum_prod_type
        (fun ξ : TruncPoly F k × TruncPoly F k =>
          ‖dft2D_unnorm F k hk_pos (fun u => (μ_k u : ℂ)) ξ‖ ^ 2), hparseval_k]
    _ = M_k * ((Fintype.card F : ℝ) ^ (2 * k)) * l2NormSq2D μ_k := by ring

/-- **Exact Finite-Ring Falconer–Mattila `L²` Valuation-Shell Bound**:
for any nonnegative sub-probability weight `σ : R_m → ℝ` (`∑ θ, σ θ ≤ 1`) and any
`μ : R_m × R_m → ℝ`:
`∑ θ, σ θ * l2NormSq (projPush θ μ) ≤ q^{-m} * (∑ z, μ z)^2 + q^{-m} * ∑ r ∈ range m, maxPushProj (m - r) σ * q^{2*(m - r)} * l2NormSq2D (pushProj2D (m - r) μ)`. -/
theorem finite_ring_falconer_l2_bound
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F]
    [CharP F p] [Fact p.Prime] [Algebra (ZMod p) F]
    {m : ℕ} (hm : 0 < m)
    (σ : TruncPoly F m → ℝ) (hσ0 : ∀ θ, 0 ≤ σ θ) (hσ1 : ∑ θ : TruncPoly F m, σ θ ≤ 1)
    (μ : TruncPoly F m × TruncPoly F m → ℝ) :
    (∑ θ : TruncPoly F m, σ θ * l2NormSq (projPush θ μ)) ≤
      ((Fintype.card F : ℝ) ^ (-(m : ℤ))) * (∑ z : TruncPoly F m × TruncPoly F m, μ z) ^ 2 +
        ((Fintype.card F : ℝ) ^ (-(m : ℤ))) *
          ∑ r ∈ Finset.range m,
            maxPushProj (Nat.sub_le m r) σ *
              ((Fintype.card F : ℝ) ^ (2 * (m - r))) *
              l2NormSq2D (pushProj2D (Nat.sub_le m r) μ) := by
  have hqm_nn : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ (-(m : ℤ)) :=
    zpow_nonneg (Nat.cast_nonneg _) _
  rw [falconer_proj_parseval F hm σ μ]
  -- Split `ζ = 0` from `ζ ≠ 0`
  have hsplit0 :
      (∑ ζ : TruncPoly F m, ∑ θ : TruncPoly F m,
          σ θ * ‖dft2D_unnorm F m hm (fun x => (μ x : ℂ)) (ζ, θ * ζ)‖ ^ 2) =
        (∑ θ : TruncPoly F m,
          σ θ * ‖dft2D_unnorm F m hm (fun x => (μ x : ℂ)) (0, θ * 0)‖ ^ 2) +
        (∑ ζ ∈ Finset.univ.erase (0 : TruncPoly F m), ∑ θ : TruncPoly F m,
          σ θ * ‖dft2D_unnorm F m hm (fun x => (μ x : ℂ)) (ζ, θ * ζ)‖ ^ 2) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : TruncPoly F m))).symm
  -- Evaluate the `ζ = 0` term
  have hzero_term :
      (∑ θ : TruncPoly F m,
          σ θ * ‖dft2D_unnorm F m hm (fun x => (μ x : ℂ)) (0, θ * 0)‖ ^ 2) ≤
        (∑ z : TruncPoly F m × TruncPoly F m, μ z) ^ 2 := by
    have hdft0 (θ : TruncPoly F m) :
        ‖dft2D_unnorm F m hm (fun x => (μ x : ℂ)) (0, θ * 0)‖ ^ 2 =
          (∑ z : TruncPoly F m × TruncPoly F m, μ z) ^ 2 := by
      have hval :
          dft2D_unnorm F m hm (fun x => (μ x : ℂ)) (0, θ * 0) =
            ((∑ z : TruncPoly F m × TruncPoly F m, μ z : ℝ) : ℂ) := by
        simp [dft2D_unnorm, Complex.ofReal_sum]
      rw [hval, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hdft0, ← Finset.sum_mul]
    calc
      (∑ θ : TruncPoly F m, σ θ) * (∑ z : TruncPoly F m × TruncPoly F m, μ z) ^ 2
          ≤ 1 * (∑ z : TruncPoly F m × TruncPoly F m, μ z) ^ 2 :=
        mul_le_mul_of_nonneg_right hσ1 (sq_nonneg _)
      _ = (∑ z : TruncPoly F m × TruncPoly F m, μ z) ^ 2 := one_mul _
  -- Partition `Finset.univ.erase 0` by valuation `r ∈ Finset.range m`
  have hpartition :
      (∑ ζ ∈ Finset.univ.erase (0 : TruncPoly F m), ∑ θ : TruncPoly F m,
          σ θ * ‖dft2D_unnorm F m hm (fun x => (μ x : ℂ)) (ζ, θ * ζ)‖ ^ 2) =
        ∑ r ∈ Finset.range m,
          if hr : r < m then
            ∑ ζ ∈ Finset.univ.filter (fun ζ : TruncPoly F m =>
                (∀ j : Fin m, j.1 < r → ζ.coeff j = 0) ∧ ζ.coeff ⟨r, hr⟩ ≠ 0),
              ∑ θ : TruncPoly F m,
                σ θ * ‖dft2D_unnorm F m hm (fun x => (μ x : ℂ)) (ζ, θ * ζ)‖ ^ 2
          else 0 := by
    classical
    let valFn : TruncPoly F m → ℕ := fun ζ => if h : ζ = 0 then m else truncVal ζ h
    have hmaps : ∀ ζ ∈ Finset.univ.erase (0 : TruncPoly F m), valFn ζ ∈ Finset.range m := by
      intro ζ hζ
      have hne : ζ ≠ 0 := (Finset.mem_erase.mp hζ).1
      simp only [valFn, hne, ↓reduceDIte, Finset.mem_range]
      exact truncVal_lt hne
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun r hr_mem => ?_
    have hr : r < m := Finset.mem_range.mp hr_mem
    simp only [hr, ↓reduceDIte]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ζ
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    constructor
    · rintro ⟨hne, hval⟩
      simp only [valFn, hne, ↓reduceDIte] at hval
      refine ⟨fun j hj => truncVal_coeff_eq_zero hne j (by omega), ?_⟩
      have hne_coeff := truncVal_coeff_ne_zero hne
      have hfin : (⟨truncVal ζ hne, truncVal_lt hne⟩ : Fin m) = ⟨r, hr⟩ := Fin.ext hval
      rwa [hfin] at hne_coeff
    · rintro ⟨hlow, hnonzero⟩
      have hne : ζ ≠ 0 := by
        intro h0
        apply hnonzero
        rw [h0]
        rfl
      refine ⟨hne, ?_⟩
      simp only [valFn, hne, ↓reduceDIte]
      have hlt_le : truncVal ζ hne ≤ r := by
        by_contra hgt
        push Not at hgt
        exact hnonzero (truncVal_coeff_eq_zero hne ⟨r, hr⟩ hgt)
      have hge : r ≤ truncVal ζ hne := by
        by_contra hlt
        push Not at hlt
        exact truncVal_coeff_ne_zero hne (hlow ⟨truncVal ζ hne, truncVal_lt hne⟩ hlt)
      omega
  have hshells_le :
      (∑ ζ ∈ Finset.univ.erase (0 : TruncPoly F m), ∑ θ : TruncPoly F m,
          σ θ * ‖dft2D_unnorm F m hm (fun x => (μ x : ℂ)) (ζ, θ * ζ)‖ ^ 2) ≤
        ∑ r ∈ Finset.range m,
          maxPushProj (Nat.sub_le m r) σ *
            ((Fintype.card F : ℝ) ^ (2 * (m - r))) *
            l2NormSq2D (pushProj2D (Nat.sub_le m r) μ) := by
    rw [hpartition]
    refine Finset.sum_le_sum fun r hr_mem => ?_
    have hr : r < m := Finset.mem_range.mp hr_mem
    simp only [hr, ↓reduceDIte]
    exact falconer_shell_bound F hm hr σ hσ0 μ
  rw [hsplit0, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left hzero_term hqm_nn)
    (mul_le_mul_of_nonneg_left hshells_le hqm_nn)

/-! ### Concrete Finite-Ring Falconer Projection Lower Bound for Frostman Sets -/

/-- A nonempty set `X ⊆ R_m` is a `(q^{-m}, t, C)`-Frostman set if every `q^{-k}`-ball
(fiber of `truncMap hk`, `k ≤ m`) contains at most `C * |X| * q^{-k * t}` points of `X`. -/
def IsFrostmanSet1D {F : Type*} [Fintype F] [DecidableEq F] {m : ℕ}
    (X : Finset (TruncPoly F m)) (t C : ℝ) : Prop :=
  X.Nonempty ∧
    ∀ (k : ℕ) (hk : k ≤ m) (y : TruncPoly F k),
      ((X.filter fun θ => truncMap hk θ = y).card : ℝ) ≤
        C * (X.card : ℝ) * (Fintype.card F : ℝ) ^ (-((k : ℝ) * t))

/-- A nonempty set `G ⊆ R_m × R_m` is a `(q^{-m}, s, C)`-Frostman set if every `q^{-k}`-ball
in `R_m^2` (fiber of `truncMap hk × truncMap hk`, `k ≤ m`) contains at most
`C * |G| * q^{-k * s}` points of `G`. -/
def IsFrostmanSet2D {F : Type*} [Fintype F] [DecidableEq F] {m : ℕ}
    (G : Finset (TruncPoly F m × TruncPoly F m)) (s C : ℝ) : Prop :=
  G.Nonempty ∧
    ∀ (k : ℕ) (hk : k ≤ m) (u : TruncPoly F k × TruncPoly F k),
      ((G.filter fun p => truncMap hk p.1 = u.1 ∧ truncMap hk p.2 = u.2).card : ℝ) ≤
        C * (G.card : ℝ) * (Fintype.card F : ℝ) ^ (-((k : ℝ) * s))

/-- Uniform probability measure on a finite set `X ⊆ R_m`. -/
noncomputable def uniformProb1D {F : Type*} [DecidableEq F] {m : ℕ}
    (X : Finset (TruncPoly F m)) (θ : TruncPoly F m) : ℝ :=
  if θ ∈ X then (X.card : ℝ)⁻¹ else 0

/-- Uniform probability measure on a finite set `G ⊆ R_m × R_m`. -/
noncomputable def uniformProb2D {F : Type*} [DecidableEq F] {m : ℕ}
    (G : Finset (TruncPoly F m × TruncPoly F m)) (p : TruncPoly F m × TruncPoly F m) : ℝ :=
  if p ∈ G then (G.card : ℝ)⁻¹ else 0

lemma uniformProb1D_nonneg {F : Type*} [DecidableEq F] {m : ℕ}
    (X : Finset (TruncPoly F m)) (θ : TruncPoly F m) : 0 ≤ uniformProb1D X θ := by
  simp only [uniformProb1D]
  split_ifs <;> positivity

lemma uniformProb2D_nonneg {F : Type*} [DecidableEq F] {m : ℕ}
    (G : Finset (TruncPoly F m × TruncPoly F m)) (p : TruncPoly F m × TruncPoly F m) :
    0 ≤ uniformProb2D G p := by
  simp only [uniformProb2D]
  split_ifs <;> positivity

lemma uniformProb1D_sum {F : Type*} [Fintype F] [DecidableEq F] {m : ℕ}
    {X : Finset (TruncPoly F m)} (hX : X.Nonempty) :
    ∑ θ : TruncPoly F m, uniformProb1D X θ = 1 := by
  have hpos : (X.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hX.card_pos.ne'
  simp only [uniformProb1D, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ hpos

lemma uniformProb2D_sum {F : Type*} [Fintype F] [DecidableEq F] {m : ℕ}
    {G : Finset (TruncPoly F m × TruncPoly F m)} (hG : G.Nonempty) :
    ∑ p : TruncPoly F m × TruncPoly F m, uniformProb2D G p = 1 := by
  have hpos : (G.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hG.card_pos.ne'
  simp only [uniformProb2D, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ hpos

lemma pushProj_uniformProb1D {F : Type*} [Fintype F] [DecidableEq F] {m k : ℕ}
    (hk : k ≤ m) (X : Finset (TruncPoly F m)) (y : TruncPoly F k) :
    pushProj hk (uniformProb1D X) y =
      ((X.filter fun θ => truncMap hk θ = y).card : ℝ) * (X.card : ℝ)⁻¹ := by
  simp only [pushProj, uniformProb1D]
  have hfilt :
      (∑ θ ∈ Finset.univ.filter (fun θ : TruncPoly F m => truncMap hk θ = y),
          if θ ∈ X then (X.card : ℝ)⁻¹ else 0) =
        ∑ _θ ∈ X.filter (fun θ => truncMap hk θ = y), (X.card : ℝ)⁻¹ := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext θ
    simp [and_comm]
  rw [hfilt, Finset.sum_const, nsmul_eq_mul]

lemma pushProj2D_uniformProb2D {F : Type*} [Fintype F] [DecidableEq F] {m k : ℕ}
    (hk : k ≤ m) (G : Finset (TruncPoly F m × TruncPoly F m))
    (u : TruncPoly F k × TruncPoly F k) :
    pushProj2D hk (uniformProb2D G) u =
      ((G.filter fun p => truncMap hk p.1 = u.1 ∧ truncMap hk p.2 = u.2).card : ℝ) *
        (G.card : ℝ)⁻¹ := by
  simp only [pushProj2D, uniformProb2D]
  have hfilt :
      (∑ p ∈ Finset.univ.filter (fun p : TruncPoly F m × TruncPoly F m =>
            truncMap hk p.1 = u.1 ∧ truncMap hk p.2 = u.2),
          if p ∈ G then (G.card : ℝ)⁻¹ else 0) =
        ∑ _p ∈ G.filter (fun p => truncMap hk p.1 = u.1 ∧ truncMap hk p.2 = u.2),
          (G.card : ℝ)⁻¹ := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp [and_comm]
  rw [hfilt, Finset.sum_const, nsmul_eq_mul]

lemma pushProj2D_sum {F : Type*} [Fintype F] [DecidableEq F] {m k : ℕ}
    (hk : k ≤ m) (μ : TruncPoly F m × TruncPoly F m → ℝ) :
    ∑ u : TruncPoly F k × TruncPoly F k, pushProj2D hk μ u =
      ∑ p : TruncPoly F m × TruncPoly F m, μ p := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (TruncPoly F m × TruncPoly F m)))
    (t := (Finset.univ : Finset (TruncPoly F k × TruncPoly F k)))
    (g := fun p => (truncMap hk p.1, truncMap hk p.2))
    (fun _ _ => Finset.mem_univ _) μ
  rw [← hfib]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [pushProj2D]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp [Prod.ext_iff]

lemma inv_card_projImage_le_l2NormSq {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {m : ℕ} (θ : TruncPoly F m) {G : Finset (TruncPoly F m × TruncPoly F m)} (hG : G.Nonempty) :
    ((projImage θ G).card : ℝ)⁻¹ ≤ l2NormSq (projPush θ (uniformProb2D G)) := by
  set μ := uniformProb2D G
  have hsupp : ∀ z : TruncPoly F m, z ∉ projImage θ G → projPush θ μ z = 0 := by
    intro z hz
    simp only [projPush, μ, uniformProb2D]
    refine Finset.sum_eq_zero fun y _ => ?_
    have hnot : (z - θ * y, y) ∉ G := by
      intro hmem
      apply hz
      simp only [projImage, Finset.mem_image]
      exact ⟨(z - θ * y, y), hmem, by ring⟩
    simp [hnot]
  have hsum_push : ∑ z ∈ projImage θ G, projPush θ μ z = 1 := by
    have h1 : ∑ z ∈ projImage θ G, projPush θ μ z = ∑ z : TruncPoly F m, projPush θ μ z := by
      refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => hsupp z hz
    rw [h1]
    simp only [projPush]
    rw [Finset.sum_comm]
    have hshift (y : TruncPoly F m) :
        ∑ z : TruncPoly F m, μ (z - θ * y, y) = ∑ x : TruncPoly F m, μ (x, y) :=
      Fintype.sum_equiv (Equiv.subRight (θ * y)) _ _ (fun _ => rfl)
    simp_rw [hshift]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type]
    exact uniformProb2D_sum hG
  have hcs :
      (1 : ℝ) ≤ ((projImage θ G).card : ℝ) * l2NormSq (projPush θ μ) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (projImage θ G) (fun _ => (1 : ℝ)) (projPush θ μ)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hsum_push] at h
    have hle :
        ∑ z ∈ projImage θ G, (projPush θ μ z) ^ 2 ≤ l2NormSq (projPush θ μ) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    exact h.trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))
  have hcard_pos : (0 : ℝ) < ((projImage θ G).card : ℝ) := by
    have hne : (projImage θ G).Nonempty := hG.image _
    exact Nat.cast_pos.mpr hne.card_pos
  have hdiv := (inv_mul_le_iff₀ hcard_pos).mpr (by simpa only [mul_one] using hcs)
  simpa only [mul_one] using hdiv

/-- **Finite-Ring Falconer–Mattila `L²` Bound for Frostman Sets**:
if `G ⊆ R_m^2` is a `(q^{-m}, s, C_1)`-Frostman set and `X ⊆ R_m` is a `(q^{-m}, t, C_2)`-Frostman
set, then for uniform measures `μ = uniformProb2D G` and `σ = uniformProb1D X`:
`∑ θ, σ θ * l2NormSq (projPush θ μ) ≤ (1 + C_1 * C_2 * m) * q^{-m * min 1 (s + t - 1)}`. -/
theorem finite_ring_falconer_frostman_l2_bound
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F]
    [CharP F p] [Fact p.Prime] [Algebra (ZMod p) F]
    {m : ℕ} (hm : 0 < m)
    {G : Finset (TruncPoly F m × TruncPoly F m)} {s C₁ : ℝ}
    (hG : IsFrostmanSet2D G s C₁)
    {X : Finset (TruncPoly F m)} {t C₂ : ℝ}
    (hX : IsFrostmanSet1D X t C₂) :
    (∑ θ : TruncPoly F m, uniformProb1D X θ * l2NormSq (projPush θ (uniformProb2D G))) ≤
      (1 + C₁ * C₂ * (m : ℝ)) *
        ((Fintype.card F : ℝ) ^ (-((m : ℝ) * min 1 (s + t - 1)))) := by
  have hq_ge1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := lt_of_lt_of_le zero_lt_one hq_ge1
  have hC₁_nn : 0 ≤ C₁ := by
    have h0 := hG.2 0 (Nat.zero_le m) (0, 0)
    have hG_pos : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr hG.1.card_pos
    have h0_nn : (0 : ℝ) ≤ ((G.filter fun p =>
        truncMap (Nat.zero_le m) p.1 = 0 ∧ truncMap (Nat.zero_le m) p.2 = 0).card : ℝ) :=
      Nat.cast_nonneg _
    simp only [Nat.cast_zero, zero_mul, neg_zero, Real.rpow_zero, mul_one] at h0
    nlinarith
  have hC₂_nn : 0 ≤ C₂ := by
    have h0 := hX.2 0 (Nat.zero_le m) 0
    have hX_pos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hX.1.card_pos
    have h0_nn : (0 : ℝ) ≤ ((X.filter fun θ => truncMap (Nat.zero_le m) θ = 0).card : ℝ) :=
      Nat.cast_nonneg _
    simp only [Nat.cast_zero, zero_mul, neg_zero, Real.rpow_zero, mul_one] at h0
    nlinarith
  have hG_pos : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr hG.1.card_pos
  have hX_pos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hX.1.card_pos
  have hbase := finite_ring_falconer_l2_bound F hm (uniformProb1D X)
    (uniformProb1D_nonneg X) (le_of_eq (uniformProb1D_sum hX.1)) (uniformProb2D G)
  rw [uniformProb2D_sum hG.1, one_pow, mul_one] at hbase
  set α : ℝ := min 1 (s + t - 1)
  have hqm_le :
      ((Fintype.card F : ℝ) ^ (-(m : ℤ))) ≤ (Fintype.card F : ℝ) ^ (-((m : ℝ) * α)) := by
    rw [← Real.rpow_intCast]
    push_cast
    apply Real.rpow_le_rpow_of_exponent_le hq_ge1
    have hα1 : α ≤ 1 := min_le_left _ _
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  -- Bound each shell `r ∈ Finset.range m`
  have hshell_le (r : ℕ) (hr_mem : r ∈ Finset.range m) :
      maxPushProj (Nat.sub_le m r) (uniformProb1D X) *
          ((Fintype.card F : ℝ) ^ (2 * (m - r))) *
          l2NormSq2D (pushProj2D (Nat.sub_le m r) (uniformProb2D G)) ≤
        C₁ * C₂ * ((Fintype.card F : ℝ) ^ ((m : ℝ) * (1 - α))) := by
    set k := m - r
    have hk_le : k ≤ m := Nat.sub_le m r
    have hmax_le :
        maxPushProj hk_le (uniformProb1D X) ≤ C₂ * (Fintype.card F : ℝ) ^ (-((k : ℝ) * t)) := by
      rw [maxPushProj_le_iff]
      intro y
      rw [pushProj_uniformProb1D hk_le X y]
      have hXy := hX.2 k hk_le y
      have hmul := mul_le_mul_of_nonneg_right hXy (inv_nonneg.mpr hX_pos.le)
      calc
        ((X.filter fun θ => truncMap hk_le θ = y).card : ℝ) * (X.card : ℝ)⁻¹
            ≤ C₂ * (X.card : ℝ) * (Fintype.card F : ℝ) ^ (-((k : ℝ) * t)) * (X.card : ℝ)⁻¹ := hmul
        _ = C₂ * (Fintype.card F : ℝ) ^ (-((k : ℝ) * t)) * ((X.card : ℝ) * (X.card : ℝ)⁻¹) := by
          ring
        _ = C₂ * (Fintype.card F : ℝ) ^ (-((k : ℝ) * t)) := by
          rw [mul_inv_cancel₀ hX_pos.ne', mul_one]
    have hl2_le :
        l2NormSq2D (pushProj2D hk_le (uniformProb2D G)) ≤
          C₁ * (Fintype.card F : ℝ) ^ (-((k : ℝ) * s)) := by
      have hpt (u : TruncPoly F k × TruncPoly F k) :
          pushProj2D hk_le (uniformProb2D G) u ≤
            C₁ * (Fintype.card F : ℝ) ^ (-((k : ℝ) * s)) := by
        rw [pushProj2D_uniformProb2D hk_le G u]
        have hGu := hG.2 k hk_le u
        have hmul := mul_le_mul_of_nonneg_right hGu (inv_nonneg.mpr hG_pos.le)
        calc
          ((G.filter fun p => truncMap hk_le p.1 = u.1 ∧ truncMap hk_le p.2 = u.2).card : ℝ) *
              (G.card : ℝ)⁻¹
              ≤ C₁ * (G.card : ℝ) * (Fintype.card F : ℝ) ^ (-((k : ℝ) * s)) * (G.card : ℝ)⁻¹ :=
            hmul
          _ = C₁ * (Fintype.card F : ℝ) ^ (-((k : ℝ) * s)) * ((G.card : ℝ) * (G.card : ℝ)⁻¹) := by
            ring
          _ = C₁ * (Fintype.card F : ℝ) ^ (-((k : ℝ) * s)) := by
            rw [mul_inv_cancel₀ hG_pos.ne', mul_one]
      have hpt_nn (u : TruncPoly F k × TruncPoly F k) :
          0 ≤ pushProj2D hk_le (uniformProb2D G) u :=
        Finset.sum_nonneg fun p _ => uniformProb2D_nonneg G p
      calc
        l2NormSq2D (pushProj2D hk_le (uniformProb2D G))
            = ∑ u : TruncPoly F k × TruncPoly F k,
                pushProj2D hk_le (uniformProb2D G) u * pushProj2D hk_le (uniformProb2D G) u := by
          simp only [l2NormSq2D, sq]
        _ ≤ ∑ u : TruncPoly F k × TruncPoly F k,
              (C₁ * (Fintype.card F : ℝ) ^ (-((k : ℝ) * s))) *
                pushProj2D hk_le (uniformProb2D G) u :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hpt u) (hpt_nn u)
        _ = (C₁ * (Fintype.card F : ℝ) ^ (-((k : ℝ) * s))) *
              ∑ u : TruncPoly F k × TruncPoly F k, pushProj2D hk_le (uniformProb2D G) u :=
          (Finset.mul_sum _ _ _).symm
        _ = C₁ * (Fintype.card F : ℝ) ^ (-((k : ℝ) * s)) := by
          rw [pushProj2D_sum hk_le, uniformProb2D_sum hG.1, mul_one]
    have hmax_nn : 0 ≤ maxPushProj hk_le (uniformProb1D X) :=
      le_trans (Finset.sum_nonneg fun θ _ => uniformProb1D_nonneg X θ)
        (pushProj_le_maxPushProj hk_le (uniformProb1D X) 0)
    have hl2_nn : 0 ≤ l2NormSq2D (pushProj2D hk_le (uniformProb2D G)) :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcomb :
        (C₂ * (Fintype.card F : ℝ) ^ (-((k : ℝ) * t))) *
            ((Fintype.card F : ℝ) ^ (2 * k)) *
            (C₁ * (Fintype.card F : ℝ) ^ (-((k : ℝ) * s))) =
          C₁ * C₂ * ((Fintype.card F : ℝ) ^ ((k : ℝ) * (2 - s - t))) := by
      have hpow :
          (Fintype.card F : ℝ) ^ (-((k : ℝ) * t)) *
              ((Fintype.card F : ℝ) ^ (2 * k)) *
              (Fintype.card F : ℝ) ^ (-((k : ℝ) * s)) =
            (Fintype.card F : ℝ) ^ ((k : ℝ) * (2 - s - t)) := by
        rw [← Real.rpow_natCast (Fintype.card F : ℝ) (2 * k),
          ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
        congr 1
        push_cast
        ring
      calc
        (C₂ * (Fintype.card F : ℝ) ^ (-((k : ℝ) * t))) *
            ((Fintype.card F : ℝ) ^ (2 * k)) *
            (C₁ * (Fintype.card F : ℝ) ^ (-((k : ℝ) * s)))
            = C₁ * C₂ * ((Fintype.card F : ℝ) ^ (-((k : ℝ) * t)) *
                ((Fintype.card F : ℝ) ^ (2 * k)) *
                (Fintype.card F : ℝ) ^ (-((k : ℝ) * s))) := by ring
        _ = C₁ * C₂ * ((Fintype.card F : ℝ) ^ ((k : ℝ) * (2 - s - t))) := by rw [hpow]
    have hexp_le : (k : ℝ) * (2 - s - t) ≤ (m : ℝ) * (1 - α) := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hkm_r : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk_le
      have h1α_nn : 0 ≤ 1 - α := by
        have : α ≤ 1 := min_le_left _ _
        linarith
      have h2st : 2 - s - t ≤ 1 - α := by
        have : α ≤ s + t - 1 := min_le_right _ _
        linarith
      calc
        (k : ℝ) * (2 - s - t) ≤ (k : ℝ) * (1 - α) := mul_le_mul_of_nonneg_left h2st hk_nn
        _ ≤ (m : ℝ) * (1 - α) := mul_le_mul_of_nonneg_right hkm_r h1α_nn
    calc
      maxPushProj hk_le (uniformProb1D X) * ((Fintype.card F : ℝ) ^ (2 * k)) *
            l2NormSq2D (pushProj2D hk_le (uniformProb2D G))
          ≤ (C₂ * (Fintype.card F : ℝ) ^ (-((k : ℝ) * t))) *
              ((Fintype.card F : ℝ) ^ (2 * k)) *
              (C₁ * (Fintype.card F : ℝ) ^ (-((k : ℝ) * s))) := by
        refine mul_le_mul ?_ hl2_le hl2_nn ?_
        · exact mul_le_mul_of_nonneg_right hmax_le (pow_nonneg hq_pos.le _)
        · exact mul_nonneg (mul_nonneg hC₂_nn (Real.rpow_nonneg hq_pos.le _))
            (pow_nonneg hq_pos.le _)
      _ = C₁ * C₂ * ((Fintype.card F : ℝ) ^ ((k : ℝ) * (2 - s - t))) := hcomb
      _ ≤ C₁ * C₂ * ((Fintype.card F : ℝ) ^ ((m : ℝ) * (1 - α))) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp_le)
          (mul_nonneg hC₁_nn hC₂_nn)
  have hshells_total :
      ((Fintype.card F : ℝ) ^ (-(m : ℤ))) *
          (∑ r ∈ Finset.range m,
            maxPushProj (Nat.sub_le m r) (uniformProb1D X) *
              ((Fintype.card F : ℝ) ^ (2 * (m - r))) *
              l2NormSq2D (pushProj2D (Nat.sub_le m r) (uniformProb2D G))) ≤
        C₁ * C₂ * (m : ℝ) * ((Fintype.card F : ℝ) ^ (-((m : ℝ) * α))) := by
    have hsum_le :
        (∑ r ∈ Finset.range m,
            maxPushProj (Nat.sub_le m r) (uniformProb1D X) *
              ((Fintype.card F : ℝ) ^ (2 * (m - r))) *
              l2NormSq2D (pushProj2D (Nat.sub_le m r) (uniformProb2D G))) ≤
          (m : ℝ) * (C₁ * C₂ * ((Fintype.card F : ℝ) ^ ((m : ℝ) * (1 - α)))) := by
      calc
        (∑ r ∈ Finset.range m,
            maxPushProj (Nat.sub_le m r) (uniformProb1D X) *
              ((Fintype.card F : ℝ) ^ (2 * (m - r))) *
              l2NormSq2D (pushProj2D (Nat.sub_le m r) (uniformProb2D G)))
            ≤ ∑ _r ∈ Finset.range m, C₁ * C₂ * ((Fintype.card F : ℝ) ^ ((m : ℝ) * (1 - α))) :=
          Finset.sum_le_sum fun r hr => hshell_le r hr
        _ = (m : ℝ) * (C₁ * C₂ * ((Fintype.card F : ℝ) ^ ((m : ℝ) * (1 - α)))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hpow_comb :
        ((Fintype.card F : ℝ) ^ (-(m : ℤ))) * ((Fintype.card F : ℝ) ^ ((m : ℝ) * (1 - α))) =
          (Fintype.card F : ℝ) ^ (-((m : ℝ) * α)) := by
      rw [← Real.rpow_intCast, ← Real.rpow_add hq_pos]
      congr 1
      push_cast
      ring
    calc
      ((Fintype.card F : ℝ) ^ (-(m : ℤ))) *
          (∑ r ∈ Finset.range m,
            maxPushProj (Nat.sub_le m r) (uniformProb1D X) *
              ((Fintype.card F : ℝ) ^ (2 * (m - r))) *
              l2NormSq2D (pushProj2D (Nat.sub_le m r) (uniformProb2D G)))
          ≤ ((Fintype.card F : ℝ) ^ (-(m : ℤ))) *
              ((m : ℝ) * (C₁ * C₂ * ((Fintype.card F : ℝ) ^ ((m : ℝ) * (1 - α))))) :=
        mul_le_mul_of_nonneg_left hsum_le (zpow_nonneg hq_pos.le _)
      _ = C₁ * C₂ * (m : ℝ) *
            (((Fintype.card F : ℝ) ^ (-(m : ℤ))) *
              ((Fintype.card F : ℝ) ^ ((m : ℝ) * (1 - α)))) := by ring
      _ = C₁ * C₂ * (m : ℝ) * ((Fintype.card F : ℝ) ^ (-((m : ℝ) * α))) := by rw [hpow_comb]
  calc
    (∑ θ : TruncPoly F m, uniformProb1D X θ * l2NormSq (projPush θ (uniformProb2D G)))
        ≤ ((Fintype.card F : ℝ) ^ (-(m : ℤ))) +
            ((Fintype.card F : ℝ) ^ (-(m : ℤ))) *
              ∑ r ∈ Finset.range m,
                maxPushProj (Nat.sub_le m r) (uniformProb1D X) *
                  ((Fintype.card F : ℝ) ^ (2 * (m - r))) *
                  l2NormSq2D (pushProj2D (Nat.sub_le m r) (uniformProb2D G)) := hbase
    _ ≤ ((Fintype.card F : ℝ) ^ (-((m : ℝ) * α))) +
          C₁ * C₂ * (m : ℝ) * ((Fintype.card F : ℝ) ^ (-((m : ℝ) * α))) :=
      add_le_add hqm_le hshells_total
    _ = (1 + C₁ * C₂ * (m : ℝ)) * ((Fintype.card F : ℝ) ^ (-((m : ℝ) * α))) := by ring

/-- **Average Reciprocal Projection Bound** for Frostman sets `G ⊆ R_m^2` and `X ⊆ R_m`:
`(|X|⁻¹) * ∑_{θ ∈ X} |π_θ(G)|⁻¹ ≤ (1 + C₁ * C₂ * m) * q^{-m * min 1 (s + t - 1)}`. -/
theorem finite_ring_falconer_avg_inv_proj_bound
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F]
    [CharP F p] [Fact p.Prime] [Algebra (ZMod p) F]
    {m : ℕ} (hm : 0 < m)
    {G : Finset (TruncPoly F m × TruncPoly F m)} {s C₁ : ℝ}
    (hG : IsFrostmanSet2D G s C₁)
    {X : Finset (TruncPoly F m)} {t C₂ : ℝ}
    (hX : IsFrostmanSet1D X t C₂) :
    ((X.card : ℝ)⁻¹) * ∑ θ ∈ X, ((projImage θ G).card : ℝ)⁻¹ ≤
      (1 + C₁ * C₂ * (m : ℝ)) *
        ((Fintype.card F : ℝ) ^ (-((m : ℝ) * min 1 (s + t - 1)))) := by
  have h1 :
      ((X.card : ℝ)⁻¹) * ∑ θ ∈ X, ((projImage θ G).card : ℝ)⁻¹ ≤
        ∑ θ : TruncPoly F m, uniformProb1D X θ * l2NormSq (projPush θ (uniformProb2D G)) := by
    have hrew :
        (∑ θ : TruncPoly F m, uniformProb1D X θ * l2NormSq (projPush θ (uniformProb2D G))) =
          ((X.card : ℝ)⁻¹) * ∑ θ ∈ X, l2NormSq (projPush θ (uniformProb2D G)) := by
      simp only [uniformProb1D, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.mul_sum]
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    exact Finset.sum_le_sum fun θ _ => inv_card_projImage_le_l2NormSq θ hG.1
  exact h1.trans (finite_ring_falconer_frostman_l2_bound F hm hG hX)

/-- **Concrete Finite-Ring Falconer Projection Lower Bound**:
for any `(q^{-m}, s, C₁)`-Frostman set `G ⊆ R_m^2` and `(q^{-m}, t, C₂)`-Frostman set
`X ⊆ R_m`, there exists `θ ∈ X` whose projection satisfies
`|π_θ(G)| ≥ (1 + C₁ * C₂ * m)⁻¹ * q^{m * min 1 (s + t - 1)}`. -/
theorem finite_ring_falconer_projection_lower_bound
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F]
    [CharP F p] [Fact p.Prime] [Algebra (ZMod p) F]
    {m : ℕ} (hm : 0 < m)
    {G : Finset (TruncPoly F m × TruncPoly F m)} {s C₁ : ℝ}
    (hG : IsFrostmanSet2D G s C₁)
    {X : Finset (TruncPoly F m)} {t C₂ : ℝ}
    (hX : IsFrostmanSet1D X t C₂) :
    ∃ θ ∈ X,
      ((1 + C₁ * C₂ * (m : ℝ))⁻¹) *
          ((Fintype.card F : ℝ) ^ ((m : ℝ) * min 1 (s + t - 1))) ≤
        ((projImage θ G).card : ℝ) := by
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  have hX_pos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hX.1.card_pos
  have hC₁_nn : 0 ≤ C₁ := by
    have h0 := hG.2 0 (Nat.zero_le m) (0, 0)
    have hG_pos : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr hG.1.card_pos
    have h0_nn : (0 : ℝ) ≤ ((G.filter fun p =>
        truncMap (Nat.zero_le m) p.1 = 0 ∧ truncMap (Nat.zero_le m) p.2 = 0).card : ℝ) :=
      Nat.cast_nonneg _
    simp only [Nat.cast_zero, zero_mul, neg_zero, Real.rpow_zero, mul_one] at h0
    nlinarith
  have hC₂_nn : 0 ≤ C₂ := by
    have h0 := hX.2 0 (Nat.zero_le m) 0
    have h0_nn : (0 : ℝ) ≤ ((X.filter fun θ => truncMap (Nat.zero_le m) θ = 0).card : ℝ) :=
      Nat.cast_nonneg _
    simp only [Nat.cast_zero, zero_mul, neg_zero, Real.rpow_zero, mul_one] at h0
    nlinarith
  set K : ℝ := 1 + C₁ * C₂ * (m : ℝ)
  have hK_pos : 0 < K := by
    have : 0 ≤ C₁ * C₂ * (m : ℝ) := mul_nonneg (mul_nonneg hC₁_nn hC₂_nn) (Nat.cast_nonneg m)
    linarith
  set B : ℝ := K * ((Fintype.card F : ℝ) ^ (-((m : ℝ) * min 1 (s + t - 1))))
  have hB_pos : 0 < B := mul_pos hK_pos (Real.rpow_pos_of_pos hq_pos _)
  have havg := finite_ring_falconer_avg_inv_proj_bound F hm hG hX
  have hex : ∃ θ ∈ X, ((projImage θ G).card : ℝ)⁻¹ ≤ B := by
    by_contra h
    push Not at h
    have hgt : (X.card : ℝ) * B < ∑ θ ∈ X, ((projImage θ G).card : ℝ)⁻¹ := by
      calc
        (X.card : ℝ) * B = ∑ _θ ∈ X, B := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ θ ∈ X, ((projImage θ G).card : ℝ)⁻¹ := Finset.sum_lt_sum_of_nonempty hX.1 h
    have hgt' : B < ((X.card : ℝ)⁻¹) * ∑ θ ∈ X, ((projImage θ G).card : ℝ)⁻¹ := by
      have hmul := mul_lt_mul_of_pos_left hgt (inv_pos.mpr hX_pos)
      rwa [← mul_assoc, inv_mul_cancel₀ hX_pos.ne', one_mul] at hmul
    exact not_le_of_gt hgt' havg
  rcases hex with ⟨θ, hθX, hθle⟩
  refine ⟨θ, hθX, ?_⟩
  have hcard_pos : (0 : ℝ) < ((projImage θ G).card : ℝ) :=
    Nat.cast_pos.mpr (hG.1.image _).card_pos
  have hinv_le : B⁻¹ ≤ ((projImage θ G).card : ℝ) := by
    rw [inv_le_comm₀ hB_pos hcard_pos]
    exact hθle
  have hB_inv :
      B⁻¹ = K⁻¹ * ((Fintype.card F : ℝ) ^ ((m : ℝ) * min 1 (s + t - 1))) := by
    simp only [B, mul_inv, Real.rpow_neg hq_pos.le, inv_inv]
  rwa [← hB_inv]

/-- **Quantitative Markov / Exceptional-Set Falconer Bound**:
for any `λ > 0`, the number of exceptional directions `θ ∈ X` whose projection satisfies
`|π_θ(G)| < (λ * (1 + C₁ * C₂ * m))⁻¹ * q^{m * min 1 (s + t - 1)}` is at most `λ⁻¹ * |X|`.
In particular, taking `λ = 2`, at least half of all directions in `X` attain
`|π_θ(G)| ≥ (2 * (1 + C₁ * C₂ * m))⁻¹ * q^{m * min 1 (s + t - 1)}`. -/
theorem finite_ring_falconer_projection_exceptional_bound
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F]
    [CharP F p] [Fact p.Prime] [Algebra (ZMod p) F]
    {m : ℕ} (hm : 0 < m)
    {G : Finset (TruncPoly F m × TruncPoly F m)} {s C₁ : ℝ}
    (hG : IsFrostmanSet2D G s C₁)
    {X : Finset (TruncPoly F m)} {t C₂ : ℝ}
    (hX : IsFrostmanSet1D X t C₂)
    {lam : ℝ} (hlam : 0 < lam) :
    ((X.filter fun θ =>
        ((projImage θ G).card : ℝ) <
          (lam * (1 + C₁ * C₂ * (m : ℝ)))⁻¹ *
            ((Fintype.card F : ℝ) ^ ((m : ℝ) * min 1 (s + t - 1)))).card : ℝ) ≤
      lam⁻¹ * (X.card : ℝ) := by
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  have hX_pos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hX.1.card_pos
  have hC₁_nn : 0 ≤ C₁ := by
    have h0 := hG.2 0 (Nat.zero_le m) (0, 0)
    have hG_pos : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr hG.1.card_pos
    have h0_nn : (0 : ℝ) ≤ ((G.filter fun p =>
        truncMap (Nat.zero_le m) p.1 = 0 ∧ truncMap (Nat.zero_le m) p.2 = 0).card : ℝ) :=
      Nat.cast_nonneg _
    simp only [Nat.cast_zero, zero_mul, neg_zero, Real.rpow_zero, mul_one] at h0
    nlinarith
  have hC₂_nn : 0 ≤ C₂ := by
    have h0 := hX.2 0 (Nat.zero_le m) 0
    have h0_nn : (0 : ℝ) ≤ ((X.filter fun θ => truncMap (Nat.zero_le m) θ = 0).card : ℝ) :=
      Nat.cast_nonneg _
    simp only [Nat.cast_zero, zero_mul, neg_zero, Real.rpow_zero, mul_one] at h0
    nlinarith
  set K : ℝ := 1 + C₁ * C₂ * (m : ℝ)
  have hK_pos : 0 < K := by
    have : 0 ≤ C₁ * C₂ * (m : ℝ) := mul_nonneg (mul_nonneg hC₁_nn hC₂_nn) (Nat.cast_nonneg m)
    linarith
  set B : ℝ := K * ((Fintype.card F : ℝ) ^ (-((m : ℝ) * min 1 (s + t - 1))))
  have hB_pos : 0 < B := mul_pos hK_pos (Real.rpow_pos_of_pos hq_pos _)
  set Bad : Finset (TruncPoly F m) :=
    X.filter fun θ =>
      ((projImage θ G).card : ℝ) <
        (lam * K)⁻¹ * ((Fintype.card F : ℝ) ^ ((m : ℝ) * min 1 (s + t - 1)))
  have hthresh : (lam * K)⁻¹ * ((Fintype.card F : ℝ) ^ ((m : ℝ) * min 1 (s + t - 1))) = (lam * B)⁻¹ := by
    simp only [B, mul_inv, Real.rpow_neg hq_pos.le, inv_inv]
    ring
  have hbad_inv : ∀ θ ∈ Bad, lam * B ≤ ((projImage θ G).card : ℝ)⁻¹ := by
    intro θ hθ
    simp only [Bad, Finset.mem_filter, hthresh] at hθ
    have hcard_pos : (0 : ℝ) < ((projImage θ G).card : ℝ) :=
      Nat.cast_pos.mpr (hG.1.image _).card_pos
    have hlt := hθ.2
    have hle : ((projImage θ G).card : ℝ) ≤ (lam * B)⁻¹ := hlt.le
    rw [le_inv_comm₀ (mul_pos hlam hB_pos) hcard_pos]
    exact hle
  have hsum_bad :
      (Bad.card : ℝ) * (lam * B) ≤ ∑ θ ∈ X, ((projImage θ G).card : ℝ)⁻¹ := by
    calc
      (Bad.card : ℝ) * (lam * B) = ∑ _θ ∈ Bad, (lam * B) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ θ ∈ Bad, ((projImage θ G).card : ℝ)⁻¹ :=
        Finset.sum_le_sum fun θ hθ => hbad_inv θ hθ
      _ ≤ ∑ θ ∈ X, ((projImage θ G).card : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          inv_nonneg.mpr (Nat.cast_nonneg _)
  have havg := finite_ring_falconer_avg_inv_proj_bound F hm hG hX
  have hsum_ub : ∑ θ ∈ X, ((projImage θ G).card : ℝ)⁻¹ ≤ (X.card : ℝ) * B := by
    have hmul := mul_le_mul_of_nonneg_left havg hX_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hX_pos.ne', one_mul] at hmul
  have hcomb : (Bad.card : ℝ) * (lam * B) ≤ (X.card : ℝ) * B := hsum_bad.trans hsum_ub
  have hdivB : (Bad.card : ℝ) * lam ≤ (X.card : ℝ) := by
    have h1 : (Bad.card : ℝ) * lam * B ≤ (X.card : ℝ) * B := by linarith
    exact le_of_mul_le_mul_right h1 hB_pos
  have hmul_inv := mul_le_mul_of_nonneg_right hdivB (inv_nonneg.mpr hlam.le)
  calc
    (Bad.card : ℝ) = (Bad.card : ℝ) * lam * lam⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hlam.ne', mul_one]
    _ ≤ (X.card : ℝ) * lam⁻¹ := hmul_inv
    _ = lam⁻¹ * (X.card : ℝ) := mul_comm _ _

end FalconerProjection

end CharpProjections
