# Discretized Projections, Obstruction Geometry, and Sub-Half Furstenberg Sets over Positive-Characteristic Local Fields

> **AI Attribution and Transparency Notice.** The vast majority of the mathematical proof development, Lean 4 formalization, numerical verification, and manuscript drafting in this repository was autonomously completed by **Gemini 4 Neon** under the direction and problem formulation of `FWB1997`, and audited via deterministic finite-ring numerical controls (`C1`-`C8`), machine-checked Lean 4 proofs (`#print axioms`), and cold-start blind peer reviews.

Companion manuscript (`paper/main.tex`), Lean 4.36.0 formalization (`CharpProjections`), and deterministic finite-ring verification suite for discretized orthogonal projections, algebraic obstruction geometry, and sub-half $(s,t)$-Furstenberg sets over positive-characteristic local fields $K = \mathbb{F}_q((t))$ ($q = p^f$) and their truncated local rings $R_m = \mathcal{O}_K / (t^m) \cong \mathbb{F}_q[t]/(t^m)$.

This repository builds directly on our upstream sub-half sum-product and $L^2$-flattening library [`FWB1997/charp-sumproduct-fourier`](https://github.com/FWB1997/charp-sumproduct-fourier) (*Discretized Sum-Product Beyond the Parseval Threshold, Positive-Characteristic $L^2$-Flattening, and Nonlinear Fourier Decay over $\mathbb{F}_q((t))$*, `hexagon:2612.07258v1`, Zenodo DOI `10.5281/zenodo.25606331`, pinned at commit `66ac5e39`).

---

## Core Results (`paper/main.tex`)

- **Closed Subring Classification and Elementary Baseline (Propositions 1.1-1.2, Remark 1.3).** Every closed subring $R \subseteq \mathcal{O}_K$ (unital or non-unital) is finite ($\dim_{\mathrm{H}} = 0$), open ($\dim_{\mathrm{H}} = 1$, such as $\mathbb{F}_q + t^2\mathcal{O}_K$), or open in $\mathcal{O}_F$ for a unique infinite proper closed subfield $F \subsetneq K$, establishing the universal closed non-open subring Hausdorff-dimension ceiling $\tau_{\mathrm{ring}}(K) = 1/2$ across all $q = p^f$. Combined with ultrametric Kaufman and Falconer-Mattila projection bounds, an exact constant-1 two-dimensional Fourier high-low incidence inequality on $R_m^2$, and verbatim transfer of the semi-well-spaced bound $(3s+t)/2$, this isolates two exact regions where the elementary baseline stalls: the projection non-triviality diamond $\mathcal{D}_{\mathrm{proj}} = \{0 < t \le 1/2,\; 2t \le \sigma_0 \le 2 - 2t\}$ and the Furstenberg sub-half triangle $\mathcal{T}_{\mathrm{Furst}} = \{0 < s < 1/2,\; 2s \le t \le 1\}$.
- **Positive-Characteristic Obstruction Atlas (Theorem 1.4).**
  - *(a) Möbius Subfield Circles and Non-Monomial Subrings:* For $F = \mathbb{F}_q((t^2))$ and $M(u) = u/(1+tu)$, no non-empty open ball of $\Lambda = M(\mathcal{O}_F)$ lies in any affine proper subfield $a + bF'$, and its finite-scale unit set satisfies $\rho_m(M(\mathcal{O}_F^\times)) \notin \mathcal{Q}_{2,f,1}(L)$ for all $m \ge L \ge 8$ via the exact odd-valuation identity $v_t(M(u_1)/M(u_2) - M(u_3)/M(u_4)) = 7$ in every characteristic $p \ge 2$, yet $\Lambda$ breaks Bourgain's projection theorem identically on $G = \{(a, b - ta) : a,b \in \mathcal{O}_F\}$. Over $\mathbb{F}_2((t))$, the separable non-monomial subfield $\mathbb{F}_2((t^2 + t^3))$ provides an independent quadratic obstruction.
  - *(b) Truncated $R_d$-Module Triples and Linear Kneser Ceiling:* Progression triples $(M_a, M_b, M_{a+b-1})$ over $R_d = \mathbb{F}_q[[t^d]]$ violate the Ren-Wang bound $(3s+t)/2$ densely across $\{0 < s < 1,\; s < t < 2-s\}$---including $s = 1 - 1/d > 1/2, t = 1$ (refuting unconditional $2s+\varepsilon$) and $s = 1/d \le 1/2, t = 2k/d$ (hitting $s+t/2$)---and refute unconditional $ABC$ sum-product even when $\max(\beta,\gamma) > 1/2$. Conversely, the inseparable linear Kneser theorem of Bachoc-Serra-Zémor caps all linear subfield-subspace counterexamples over infinite proper closed subfields $F \subsetneq K$ ($[K:F] < \infty$) at $\beta + \gamma \le 1$ and deficit at most $1/(2[K:H]) \le 1/4$.
- **Single-Scale Discretized Bourgain Projection over $R_m^2$ (Theorem 1.5).** Uniformly on compact subsets of $\{0 < s_0 \le \sigma < 2,\; 0 < t \le 1,\; \varepsilon_T > 0\}$, strong avoidance of the pole/zero-truncated projective cross-ratio twisted tree family $\mathcal{P}_{d,e_0,\gamma}(L; r_*; x_1, x_2)$ yields a Bourgain gain $|\pi_\theta(A')| \ge q^{(\sigma/2 + c)m}$ outside an exponentially small exceptional set of directions.
- **Local-Similitude Pruning, Deterministic Sub-$1/2$ Cantor Sets, and Hausdorff Projections (Theorem 1.6).** Exact mod-$t^L$ Taylor linearization of $\widehat{\Phi}_{x_1, x_2}$ at scale $r_1 = \lceil L/2 \rceil + r_*$ reduces projective tree avoidance to affine twisted-tree avoidance. Explicit regular-branching $t$-adic Cantor sets $C_D$ ($t = \log_q |D| \in (0, 1/2]$) satisfy this uniformly and strictly beat both Kaufman and Falconer-Mattila across the entire diamond $\mathcal{D}_{\mathrm{proj}}$.
- **Sub-Half Furstenberg Sets Over Fixed Non-Concentrated Cantor Fibers (Theorem 1.7).** Via point-line duality, steep-line involution rescaling (Lemma 6.1), and a finite $t$-adic tree Frostman lemma (Lemma 6.2), every $(s,t)$-Furstenberg set $E \subseteq K_0 \times \mathcal{O}_K$ ($s \in (0, 1/2)$, $t \in (s, 2-s)$) supported over a fixed locally pruned Ahlfors $s$-regular horizontal fiber $K_0$ (in particular $K_0 = C_D$, with arbitrary line family $\mathcal{L}$ and no Borel assumption required) satisfies $\dim_{\mathrm{H}}(E) \ge \max\{2s,\, 2s+t-1,\, s + t/2 + \eta_*(q, K_0, s)\}$, strictly improving Wolff and Fu-Ren across the entire sub-half triangle $\mathcal{T}_{\mathrm{Furst}}$.

---

## Honest Verification Boundary

`CharpProjections` ($11{,}829$ lines across 7 modules plus the root audit file `CharpProjections.lean`, 51 flagship theorems) enforces strict Lean 4.36.0 hygiene: `autoImplicit = false`, `relaxedAutoImplicit = false`, zero occurrences of `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, `partial`, or `opaque`, and `#print axioms` restricted exclusively to `{propext, Classical.choice, Quot.sound}`.

| Layer / Module | Verified Scope & Main Identifiers | Paper Reference |
| :--- | :--- | :--- |
| **Tier 1: Machine-Verified in Lean 4.36.0** | **Finite-ring algebraic, harmonic, and combinatorial core (`CharpProjections`)** | |
| `lean/CharpProjections/HighLowAndFalconer.lean` | 2D Plancherel/Parseval (`plancherel_2D`, `parseval_2D`), exact constant-1 high-low incidence inequality (`finite_ring_high_low_incidence_abs`, `finite_ring_high_low_incidence`, built from helper lemmas `high_low_low_term_eq`, `high_low_high_term_le`), finite-ring Falconer-Mattila $L^2$ bounds (`falconer_proj_parseval`, `finite_ring_falconer_l2_bound`, `finite_ring_falconer_frostman_l2_bound`, `finite_ring_falconer_projection_lower_bound`, `finite_ring_falconer_projection_exceptional_bound`). | Prop. 1.2(a) (finite-ring Falconer-Mattila), (b), Sec. 2 |
| `lean/CharpProjections/ObstructionAtlas.lean` | Residue-field proper-subfield degree ceiling $[E : \mathbb{F}_p]/[F : \mathbb{F}_p] \le 1/2$ (`universal_proper_subfield_ratio_le_half`), Möbius circle sharp $1/2$ projection and $v_t = 7$ escape (`mobius_subfield_circle_projection_sharp`, `mobius_circle_escapes_Q2`, `mobius_circle_not_quotient_twisted_tree`), non-monomial $\mathbb{F}_2[[t^2+t^3]]$ (`nonmonomial_f2_subring_card_and_projection`), truncated $R_d$-module triples (`truncated_module_triple_abc_and_furstenberg_failure`, `truncated_module_triple_furstenberg_2s_sharp`, `truncated_module_triple_abc_superhalf_example`). | Prop. 1.1 (residue-field degree ceiling), Thm. 1.4(a)(i),(iii),(iv) (finite-ring), (b) ($R_d$-modules), Sec. 3 |
| `lean/CharpProjections/LocalSimilitudePruning.lean` | Exact mod-$t^L$ Möbius linearization at $r_1 = \lceil L/2 \rceil + r_*$ (`mobius_local_similitude_mod_tL`, `mobius_local_similitude_tPow_mod_tL`, `mobius_local_similitude_diff_mod_tL`, `mobius_local_similitude_lead_coeff`), unconditional strong $\mathcal{P}$-avoidance for $C_D$ (`cantor_strong_proj_tree_pruning`, `cantor_digit_set_strong_proj_tree_avoidance`). | Thm. 1.6(a)-(b), Sec. 5 |
| `lean/CharpProjections/BabyProjection.lean` | Standalone non-unit Fiber-Ruzsa baby projection (`nonunit_baby_projection_subhalf`, `nonunit_baby_projection_super_half`, `fiber_ruzsa_nonunit_reduction`) plus shared core predicates/lemmas (`IsFrostmanFinset`, `uniformMeasure`, `proj_all_scale_frostman`, `l2_flattening_to_sumset_expansion`) imported by `ProjectionReduction.lean` and `BourgainProjection.lean`. | Thm. 4.1 & shared core, Sec. 4 |
| `lean/CharpProjections/ProjectionReduction.lean` | Graph BSG (`graph_bsg_dense_sumset`), Ruzsa-Petridis and injective sumset bounds (`ruzsa_petridis_diff_product_bound`, `injective_sumset_le_diff_mul_restricted_unit`), 2D Frostman pre-filtering (`bad_concentration_directions_small`), fixed-shell Möbius bi-Lipschitz/cross-ratio inheritance (`mobius_shell_frostman_and_tree`), and coordinate-change identities. | Sec. 4 |
| `lean/CharpProjections/BourgainProjection.lean` | High-degree shell extraction and heavy-fiber BSG contraction (`bourgain_shell_high_degree_extraction`, `bourgain_bsg_heavy_fiber_and_unit_expansion`); single-scale discretized Bourgain projection on $R_m^2$ with density threshold $q^{-\varepsilon_0 m}$ ($0 < \varepsilon_0 \le c$) and gain $q^{(\sigma/2+c)m}$: explicit $\delta_{\mathcal{P}}$ with $c_* \le \delta_{\mathcal{P}}/16$ (`discretized_bourgain_projection_explicit_deltaP`), plus compact-box and pointwise wrappers exposing $c_* < 1/2$ (`discretized_bourgain_projection_compact_box`, `discretized_bourgain_projection_subhalf`). | Thm. 1.5, Sec. 4 |
| `lean/CharpProjections/CantorFurstenberg.lean` | Exact $t$-adic Cantor Frostman regularity (`cantorFinset_isFrostman`), unconditional sub-$1/2$ discretized Bourgain projection for $C_D$ (`cantor_digit_set_bourgain_projection_subhalf`), and finite-ring Cantor-fiber sub-half Furstenberg lower bound (`finite_ring_cantor_furstenberg_subhalf`, pointwise in $t \in (0, 2)$). | Thm. 1.6(b) + Thm. 1.5, pointwise-$t$ finite-scale core of Thm. 1.7, Secs. 5-6 |
| **Tier 2: Paper-Verified Analytic / Classical** | **Continuous Hausdorff-dimension assembly and external literature in `paper/main.tex`** | |
| Closed subring topology, affine escape & linear Kneser | Complete topological classification of closed unital/non-unital subrings via $u = x^q - x$ and Hensel lifting; affine proper-subfield escape $\lvert M(\mathcal{O}_F) \cap (a+bF')\rvert \le 2$ and continuous Hensel separability / $\mathbb{F}_2[[t^2]]$-intersection of $\mathbb{F}_2((t^2+t^3))$; linear Kneser ceiling over infinite proper closed subfields $F \subsetneq K$ ($[K:F] < \infty$) citing Bachoc-Serra-Zémor (2018). | Prop. 1.1 (full classification), Thm. 1.4(a)(ii),(iv) (continuous), (b) (BSZ ceiling) |
| Continuous baseline & high-low transfer | Continuous ultrametric Kaufman and Falconer-Mattila exceptional-set bounds; continuous elementary Furstenberg bounds and multiscale semi-well-spaced high-low induction following Guth-Solomon-Wang, Chu, and Ren-Shen. | Prop. 1.2(a), (c) |
| Continuous Hausdorff projections & Furstenberg | Continuous Hausdorff-dimension assembly for Theorem 1.6(c) (via Davies's Frostman lemma, Borel measurability, dyadic mass-layer pigeonholing) and Theorem 1.7 (uniform in $t \in (s, 2-s)$ via point-line duality, steep-line rescaling Lemma 6.1, finite-tree Frostman Lemma 6.2, countable stability). | Thm. 1.6(c), Thm. 1.7 (continuous upgrade), Secs. 5-6 |

---

## Deterministic Dual-Litmus Verification (`C1`-`C8`)

`scripts/verify_charp_projections.py` executes 8 deterministic finite-ring controls (8/8 passing, fixed deterministic PRNG seeds for test-weight generation in `C5`-`C6` and zero Monte Carlo sampling):
- **Negative controls (`C1`-`C4`):** Möbius circle sharp projection & $v_t = 7$ escape across $p \in \{2,3,5\}$ (`C1`); non-monomial $\mathbb{F}_2[[t^2+t^3]]$ subring (`C2`); truncated $R_3$-module Furstenberg/$ABC$ counterexamples (`C3`); Bachoc-Serra-Zémor linear Kneser deficit audit (`C4`).
- **Positive and mixed controls (`C5`-`C8`):** Exact 2D DFT high-low decomposition (`C5`, error $\le 1.14 \times 10^{-13}$); Falconer $L^2$ Parseval chain (`C6`, error $\le 1.39 \times 10^{-17}$); sharpness of $r_1 = \lceil L/2 \rceil + r_*$ and exponential $C_D$ pruning vs. $100\%$ Möbius capture (`C7`); head-to-head contrast in $R_4 = \mathbb{F}_5[[t]]/(t^4)$ between $0/25$ expanding directions on $X_{\mathrm{mob}}, X_{\mathrm{sub}}$ ($\dim = 0.50$) and $14/16$ ($87.5\%$) or $12/16$ ($75.0\%$) expanding directions on $C_{\{0,1\}}$ ($\dim = 0.4307 < 1/2$) (`C8`).

---

## Repository Layout

```text
charp-projections-furstenberg/
|-- README.md                                  # Overview, verification boundary, reproducibility
|-- LICENSE                                    # MIT License
|-- .github/workflows/ci.yml                   # Automated CI (Python audit, numerics, Lean 4 build)
|-- paper/
|   |-- main.tex                               # Full LaTeX manuscript (Sections 1-7 + Appendix A)
|   `-- charp_projections_furstenberg.md       # Synchronized Markdown summary of the manuscript
|-- lean/
|   |-- lean-toolchain                         # leanprover/lean4:v4.36.0
|   |-- lakefile.toml                          # Pinned dependencies & strict leanOptions
|   |-- lake-manifest.json                     # Exact immutable dependency lockfile
|   |-- CharpProjections.lean                  # Root export and #print axioms audit target
|   `-- CharpProjections/
|       |-- HighLowAndFalconer.lean            # 2D DFT high-low & finite-ring Falconer-Mattila
|       |-- ObstructionAtlas.lean              # Möbius v_t=7 escape, non-monomial F_2, R_d-modules
|       |-- LocalSimilitudePruning.lean        # Mod-t^L linearization & C_D strong P-avoidance
|       |-- BabyProjection.lean                # Non-unit Fiber-Ruzsa & baby projections
|       |-- ProjectionReduction.lean           # Graph BSG, pre-filtering, Möbius shells, coord change
|       |-- BourgainProjection.lean            # Single-scale Bourgain projection & compact-box uniformity
|       `-- CantorFurstenberg.lean             # Unconditional C_D Bourgain projection & Cantor Furstenberg
`-- scripts/
    |-- verify_charp_projections.py            # 8 deterministic dual-litmus controls (C1-C8)
    `-- verify_lean_audit.py                   # Static + live Lean + #print axioms + LaTeX/MD audit
```

---

## Reproducibility

### 1. Deterministic Finite-Ring Dual-Litmus Controls (`C1`-`C8`)

Requires Python 3.10+ and NumPy (`pip install numpy`; exact arithmetic in $R_m$ plus exact IEEE 754 2D DFT):

```bash
python scripts/verify_charp_projections.py
```

### 2. Lean 4.36.0 Formalization Build

Dependencies are pinned in `lean/lakefile.toml` and `lean/lake-manifest.json` (`mathlib4` at `fc4f59e5`, `teorth/pfr` at `54dc86a9`, and `FWB1997/charp-sumproduct-fourier` at `66ac5e39`):

```bash
cd lean && lake exe cache get && lake build
```

### 3. Full Repository Audit (Static + Live Lean + `#print axioms` + LaTeX/Markdown)

```bash
python scripts/verify_lean_audit.py
```

For fast local verification without triggering a Lean build (banned Lean tokens, LaTeX brace/environment/ref/cite closure, Markdown hygiene, and privacy leak scan):

```bash
python scripts/verify_lean_audit.py --static-only
```

---

## Open Problems

Section 7.3 of `paper/main.tex` isolates four central open problems over positive-characteristic local fields $K = \mathbb{F}_q((t))$:

1. **Characteristic-$p$ $ABC$ Sum-Product Theorem (Open Problem 1):** Determine the weakest non-concentration condition ruling out truncated $R_d$-module triples $(M_{a+b-1}, M_a, M_b)$ and their Möbius transforms under which $|A + cB| \ge q^{\chi m}|A|$ for some $c \in C$ (and test whether $ABC$ holds unconditionally in the super-critical regime $\beta + \gamma > 1$ above the linear Kneser ceiling).
2. **Multi-Scale Subring Drift and General Non-Ahlfors Furstenberg Sets (Open Problem 2):** Remove the Ahlfors-regular horizontal-fiber constraint $E \subseteq K_0 \times \mathcal{O}_K$ in Theorem 1.7 under intrinsic non-concentration allowing local algebraic structure to drift across monomial and non-monomial subrings across scales.
3. **Quantitative and Sharp Gain Exponents (Open Problem 3):** Bypass the polynomial bounded-torsion PFR losses inherited from the $L^2$-flattening engine (currently yielding exponents well below $10^{-7}$) and determine whether $\min\{s+t, (3s+t)/2, s+1\}$ holds over $\mathcal{P}$-avoiding fibers $C_D \times \mathcal{O}_K$.
4. **Higher-Dimensional Grassmannian Projections and Pinned Distances (Open Problem 4):** Extend Theorems 1.5-1.6 to $k$-plane projections $G(d, k)$ and pinned distance sets over $\mathbb{F}_q((t))^d$ ($d \ge 3$).

---

## License and Citation

Released under the MIT License (`LICENSE`). Built on Lean `v4.36.0` (`lean/lean-toolchain`) with CI automation in `.github/workflows/ci.yml`. See [`paper/main.tex`](paper/main.tex) and [`paper/charp_projections_furstenberg.md`](paper/charp_projections_furstenberg.md) for complete proofs, exact constants, and full bibliography.
