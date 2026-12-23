# Discretized Projections, Obstruction Geometry, and Sub-Half Furstenberg Sets over Positive-Characteristic Local Fields

**Author:** `FWB1997` (with Gemini 4 Neon)  
**Date:** December 2026  
**Canonical LaTeX Source:** [`paper/main.tex`](main.tex)

> **AI Attribution and Transparency Statement.** The vast majority of the mathematical proof development, Lean 4 formalization, numerical verification, and manuscript drafting in this repository was autonomously completed by **Gemini 4 Neon** under the direction and problem formulation of `FWB1997`, and audited via deterministic finite-ring dual-litmus numerical controls (`C1`-`C8`), machine-checked Lean 4 proofs (`#print axioms`), and cold-start blind peer reviews. Section 3 below records the exact verification boundary separating machine-checked finite-ring theorems (Tier 1) from paper-verified continuous Hausdorff-dimension assembly and external classical literature (Tier 2).

---

## Abstract and Notation

We investigate discretized orthogonal projections and $(s,t)$-Furstenberg sets over positive-characteristic local fields $K = \mathbb{F}_q((t))$ ($q = p^f$) and their truncated local rings $R_m = \mathcal{O}_K / (t^m) \cong \mathbb{F}_q[t]/(t^m)$, where characteristic-0 Lie-algebraic and $p$-adic sum-product arguments fail and infinite families of proper closed subrings obstruct unconditional expansion.

Let $v_t : K^\times \to \mathbb{Z}$ be the normalized $t$-adic valuation, $|x|_t := q^{-v_t(x)}$, $\mathcal{O}_K = \mathbb{F}_q[[t]]$, $\rho_m : \mathcal{O}_K \to R_m$ the canonical reduction, and $\pi_\theta(x, y) := x + \theta y$ the slanted projection. Fix the canonical self-dual additive character $\psi_K(\sum_{n \ge n_0} c_n t^n) := \exp(\frac{2\pi i}{p}\operatorname{Tr}_{\mathbb{F}_q/\mathbb{F}_p}(c_{-1}))$ and induced character $\psi_m(\sum_{j=0}^{m-1} c_j t^j) := \exp(\frac{2\pi i}{p}\operatorname{Tr}_{\mathbb{F}_q/\mathbb{F}_p}(c_{m-1}))$ on $R_m$. For $1 \le L \le m$ and an admissible triple $(d, e_0, \gamma)$ ($d \ge 1$, $e_0 \mid f$, $df/e_0 \ge 2$, $\gamma \in \mathbb{F}_q^\times$), recall from `FWB1997/charp-sumproduct-fourier` the twisted valuation-periodic tree family $\mathcal{T}_{d,e_0,\gamma}(L)$ and its quotient refinement $\mathcal{Q}_{d,e_0,\gamma}(L) := \{B \subseteq R_m^\times : B/B \in \mathcal{T}_{d,e_0,\gamma}(L)\}$.

For $r_* \ge 0$ with $L + 2r_* \le m$ and separated $x_1, x_2 \in R_m$ with $v_t(x_1 - x_2) \le r_*$, define the **pole/zero-truncated domain** $U_{r_*}(x_1, x_2) := \{x \in R_m : v_t(x - x_1) \le r_* \text{ and } v_t(x - x_2) \le r_*\}$ partitioned into $(r_*+1)^2$ valuation shells $U_{r_*}^{(a,b)}(x_1, x_2)$ ($0 \le a, b \le r_*$). On each shell, writing $x - x_1 = t^a u_1(x)$ and $x - x_2 = t^b u_2(x)$, the **normalized Möbius map** $\widehat{\Phi}_{x_1, x_2}(x) := u_1(x) u_2(x)^{-1} \in R_{m - r_*}^\times$ satisfies $\widehat{\Phi}_{x_1, x_2}(x)\,\widehat{\Phi}_{x_1, x_2}(x')^{-1} \equiv \operatorname{CR}(x_1, x_2; x, x') \pmod{t^{m - 2r_*}}$. The **pole/zero-truncated projective cross-ratio twisted tree family** is

$$\mathcal{P}_{d,e_0,\gamma}(L; r_*; x_1, x_2) := \Bigl\{B \subseteq U_{r_*}^{(a,b)}(x_1, x_2) \text{ for some } 0 \le a, b \le r_* : \rho_{m - 2r_*}\!\bigl(\widehat{\Phi}_{x_1, x_2}(B)\bigr) \in \mathcal{Q}_{d,e_0,\gamma}(L)\Bigr\}.$$

---

## 1. Main Results (Synchronized with Section 1 of `paper/main.tex`)

### Proposition 1.1 (Exact Classification of Closed Subrings of $\mathcal{O}_K$)
Let $K = \mathbb{F}_q((t))$ ($q = p^f$) and let $R \subseteq \mathcal{O}_K$ be any closed subring (unital or non-unital, i.e., a closed additive subgroup of $\mathcal{O}_K$ closed under multiplication). Then exactly one of the following holds:
1. $R$ is finite, in which case $R \subseteq \mathbb{F}_q$ (either $R = \{0\}$ or $R = \mathbb{F}_{p^e}$ for some $e \mid f$) and $\dim_{\mathrm{H}}(R) = 0$;
2. $R$ is open in $\mathcal{O}_K$ (equivalently $t^N \mathcal{O}_K \subseteq R$ for some $N \ge 0$), in which case $\dim_{\mathrm{H}}(R) = 1$;
3. there exists a unique proper closed subfield $F \subsetneq K$ such that $R$ is an open subring of $\mathcal{O}_F := F \cap \mathcal{O}_K$ (equivalently $\varpi_F^N \mathcal{O}_F \subseteq R \subseteq \mathcal{O}_F$ for a uniformizer $\varpi_F$ of $F$ and some $N \ge 0$). In this case $d := [K : F] \ge 2$ is finite and

$$\dim_{\mathrm{H}}(R) = \dim_{\mathrm{H}}(\mathcal{O}_F) = \frac{1}{[K : F]} = \frac{1}{d} \le \frac{1}{2}.$$

In particular, across every finite field $\mathbb{F}_q$ ($q = p^f$, $f \ge 1$), the supremum of Hausdorff dimensions of closed non-open subrings of $\mathcal{O}_K$ equals the universal ceiling $\tau_{\mathrm{ring}}(K) = 1/2$, attained by $\mathbb{F}_q[[t^2]]$ (and, when $2 \mid f$, also by $\mathbb{F}_{q^{1/2}}[[t]]$ and twisted subrings $\mathbb{F}_{q^{1/2}}[[\gamma t]]$).

### Proposition 1.2 (Elementary Characteristic-$p$ Baseline and $R_m^2$ High-Low Method)
Let $K = \mathbb{F}_q((t))$ ($q = p^f$).
- **(a) Ultrametric Kaufman and Falconer-Mattila:** For every Borel set $E \subseteq \mathcal{O}_K^2$ with $\dim_{\mathrm{H}}(E) = \sigma_0 \in (0, 2)$ and every $u \in (0, 1)$,

$$\dim_{\mathrm{H}}\{\theta \in \mathcal{O}_K : \dim_{\mathrm{H}} \pi_\theta(E) < u\} \le u \quad (u < \min(\sigma_0, 1)), \qquad \dim_{\mathrm{H}}\{\theta \in \mathcal{O}_K : \dim_{\mathrm{H}} \pi_\theta(E) < u\} \le \max(0,\, 1 + u - \sigma_0).$$

Consequently, for every Borel $\Lambda \subseteq \mathcal{O}_K$ with $\dim_{\mathrm{H}}(\Lambda) = t \in (0, 1]$, $\sup_{\theta \in \Lambda} \dim_{\mathrm{H}} \pi_\theta(E) \ge \max\{\min(\sigma_0, t),\, \min(1, \sigma_0 + t - 1)\}$.
- **(b) Exact $R_m^2$ High-Low Incidence Inequality:** Let $\delta = q^{-m}$, $1 \le k \le m$, $w : R_m^2 \to [0, \infty)$ be supported on $\mathcal{P} \subseteq R_m^2$, and $\mathcal{T}$ be a collection of distinct lines $\ell_{a,b} = \{(x, ax+b) : x \in R_m\}$ in $R_m^2$. Writing $\ell^{(k)} := \ell + t^{m-k} R_m^2$ and $\mathcal{I}_w(\mathcal{P}, \mathcal{T}) := \sum_{\ell \in \mathcal{T}} \sum_{z \in \ell} w(z)$, the exact Fourier decomposition $\mathcal{I}_w(\mathcal{P}, \mathcal{T}) = L + H$ into frequencies $t^k R_m^2$ and $R_m^2 \setminus t^k R_m^2$ satisfies

$$L = q^{-k}\,\mathcal{I}_w(\mathcal{P}, \mathcal{T}^{q^k\delta}), \qquad |H| \le q^{(m + k - 1)/2}\,|\mathcal{T}|^{1/2}\,\|w\|_2.$$

- **(c) Elementary Furstenberg Bounds and Semi-Well-Spaced Transfer:** Every $(s,t)$-Furstenberg set $E \subseteq K^2$ ($s \in (0, 1]$, $t \in (0, 2]$) satisfies

$$\dim_{\mathrm{H}}(E) \ge \max\bigl\{\min(s + t,\, 2s),\; s + t/2,\; \min(2s + t - 1,\, s + 1)\bigr\},$$

which is sharp for $t \le s$ (giving $s + t$) and $t \ge 2 - s$ (giving $s + 1$), and reproduces the Fu-Ren bound $\min(2s+t-1, s+1)$. Under the strict Guth-Solomon-Wang / Ren-Wang / Ren-Shen semi-well-spaced condition at scale $\delta = q^{-m}$---either $|\mathcal{P} \cap B_r| \le C\delta^{-\varepsilon}\max(1, r^2|\mathcal{P}|)$ or $|\mathcal{T} \cap B_r| \le C\delta^{-\varepsilon}\max(1, r^2|\mathcal{T}|)$ for all $r \in [\delta, 1]$---the high-low induction transfers verbatim to $R_m^2$ via (b), yielding $|\mathcal{P}| \gtrsim_{q,\varepsilon} \delta^{\varepsilon - \min(s+t,\, (3s+t)/2,\, s+1)}$.

### Remark 1.3 (The Exact Non-Triviality Diamond and Sub-Half Triangle)
Bourgain's target $\sigma_0/2 + \eta$ strictly improves Proposition 1.2(a) precisely on the **non-triviality diamond** $\mathcal{D}_{\mathrm{proj}} := \{(t, \sigma_0) : 0 < t \le 1/2,\; 2t \le \sigma_0 \le 2 - 2t\}$ (whenever $t > 1/2$, Kaufman and Falconer already exceed $\sigma_0/2$). Similarly, for $(s,t)$-Furstenberg sets, Proposition 1.2(c) stalls at $s + t/2$ on the **sub-half triangle** $\mathcal{T}_{\mathrm{Furst}} := \{(s, t) : 0 < s < 1/2,\; 2s \le t \le 1\}$ (containing the entire classical $t = 1$ Furstenberg range $s \in (0, 1/2)$).

### Theorem 1.4 (Positive-Characteristic Obstruction Atlas)
Let $K = \mathbb{F}_q((t))$ ($q = p^f$, arbitrary characteristic $p \ge 2$).
- **(a) Möbius Subfield Circles and Non-Monomial Subrings:** Let $F := \mathbb{F}_q((t^2))$ with $\mathcal{O}_F = \mathbb{F}_q[[t^2]]$, define $M(u) := u/(1 + tu)$ on $\mathcal{O}_F$, and set $\Lambda := M(\mathcal{O}_F) \subseteq \mathcal{O}_K$ (Ahlfors $(1/2)$-regular, $\dim_{\mathrm{H}}(\Lambda) = 1/2$) and $G := \{(a, b - ta) : a, b \in \mathcal{O}_F\} \subseteq \mathcal{O}_K^2$ ($\dim_{\mathrm{H}}(G) = 1$). Then:
  - *(i) Bourgain projection failure:* For every $\theta = M(u) \in \Lambda$, $\pi_\theta(G) = (1+tu)^{-1}\mathcal{O}_F$, so $\dim_{\mathrm{H}} \pi_\theta(G) = 1/2 = \dim_{\mathrm{H}}(G)/2$ and $|\pi_{\rho_m(\theta)}(\rho_m(G))| = q^{\lceil m/2\rceil} = |\rho_m(G)|^{1/2}$ identically at every scale $m \ge 1$.
  - *(ii) Affine subring escape:* For every proper closed subfield $F' \subsetneq K$, $a \in K$, and $b \in K^\times$, $M(\mathcal{O}_F) \cap (a + bF')$ contains no non-empty open ball of $M(\mathcal{O}_F)$, and whenever $F' \subseteq F$ one has $|M(\mathcal{O}_F) \cap (a + bF')| \le 2$.
  - *(iii) Quotient-tree escape in every characteristic $p \ge 2$:* The units $u_1 = 1$, $u_2 = 1 + t^2$, $u_3 = 1 + t^4$, $u_4 = (1+t^2)(1+t^4) \in \mathcal{O}_F^\times$ satisfy

$$\frac{M(u_1)}{M(u_2)} - \frac{M(u_3)}{M(u_4)} = \frac{-t^7}{(1 + t^2)(1 + t)(1 + t + t^5)},$$

of exact odd valuation $v_t = 7$ in every characteristic $p \ge 2$; hence $\rho_m(M(\mathcal{O}_F^\times)) \notin \mathcal{Q}_{2,f,1}(L)$ for all $m \ge L \ge 8$.
  - *(iv) Non-monomial subring contrast:* Over $\mathbb{F}_2((t))$, $F_{\mathrm{nm}} := \mathbb{F}_2((t^2 + t^3))$ is a separable quadratic subfield (via Hensel factorization of $X^3 + X^2 + u$) with $|\rho_m(\mathcal{O}_{F_{\mathrm{nm}}})| = 2^{\lceil m/2 \rceil}$, breaking Bourgain projections on $\mathcal{O}_{F_{\mathrm{nm}}}^2$ while intersecting $\mathbb{F}_2[[t^2]]$ in $\mathbb{F}_2[[(t^2+t^3)^2]]$ of dimension $1/4$.
- **(b) Truncated $R_d$-Module Triples and Linear Kneser Ceiling:** For every $d \ge 2$, let $R_d := \mathbb{F}_q[[t^d]]$ and $M_r := \bigoplus_{j=0}^{r-1} t^j R_d \subseteq \mathcal{O}_K$ ($1 \le r \le d$). For every $(a, b)$ with $1 \le a \le d - 1$ and $1 \le b \le d - a$, setting $M_1 := M_a$, $S := M_b$, $M_2 := M_{a+b-1}$, $E := M_1 \times M_2$, and $\mathcal{L} := \{\ell_{u,w} : u \in S,\; w \in M_2\}$ gives an $(s,t)$-Furstenberg set with

$$s = \frac{a}{d}, \qquad t = \frac{a + 2b - 1}{d}, \qquad \dim_{\mathrm{H}}(E) = \frac{2a + b - 1}{d} = \frac{3s + t}{2} - \frac{1}{2d} < \frac{3s + t}{2}.$$

These pairs $(s, t)$ are dense in $\{0 < s < 1,\; s < t < 2 - s\}$: taking $(a,b) = (d-1, 1)$ ($d \ge 3$) yields $s = 1 - 1/d > 1/2$, $t = 1$, $\dim_{\mathrm{H}}(E) = 2s$ (refuting unconditional $2s+\varepsilon$ above $1/2$); taking $(a,b) = (1, k)$ ($1 \le k \le d-1$) yields $s = 1/d \le 1/2$, $t = 2k/d$, $\dim_{\mathrm{H}}(E) = s + t/2$ (zero gain over Wolff); and $(A, B, C) := (M_{a+b-1}, M_a, M_b)$ satisfies $\beta + \gamma = \alpha + 1/d > \alpha$ with $A + cB = A$ for all $c \in C$ (refuting unconditional $ABC$ sum-product even when $\max(\beta, \gamma) = 1 - 1/d > 1/2$). Conversely, for every linear subfield-subspace construction $E = (U \cap \mathcal{O}_K) \times (W \cap \mathcal{O}_K)$, $\mathcal{L} = (V \cap \mathcal{O}_K) \times (W \cap \mathcal{O}_K)$ over $F \subsetneq K$ with $U \cdot V \subseteq W \subsetneq K$, the inseparable linear Kneser theorem of Bachoc-Serra-Zémor with stabilizer $H := \operatorname{Stab}_K(U \cdot V) \subsetneq K$ forces $\beta + \gamma \le 1$ and $(3s+t)/2 - \dim_{\mathrm{H}}(E) \le 1/(2[K:H]) \le 1/4$.

### Theorem 1.5 (Single-Scale Discretized Bourgain Projection over $R_m^2$)
Let $q = p^f$, and let $\mathcal{K} \subset \{(s_0, \sigma, t, \varepsilon_T) \in \mathbb{R}^4 : 0 < s_0 \le \sigma < 2,\; 0 < t \le 1,\; \varepsilon_T > 0\}$ be any compact subset, with $\sigma_{\max} := \sup_{\mathcal{K}} \sigma < 2$ and $t_{\min} := \inf_{\mathcal{K}} t > 0$. (The strict upper bound $\sigma < 2$ corrects the $\sigma \le 2d$ boundary in O'Regan 2026.) Then there exists an explicit scale fraction $\delta_{\mathcal{P}} = \delta_{\mathcal{P}}(p, f, \sigma_{\max}, t_{\min}) \in (0, 1)$---depending solely on $(p, f, \sigma_{\max}, t_{\min})$ and independent of $s_0$ and $\varepsilon_T$---together with uniform constants $c, \varepsilon_0 > 0$, $c_* \in (0, \delta_{\mathcal{P}}/16]$, and $m_0 \in \mathbb{N}$ depending only on $(p, f, \mathcal{K})$ such that for all $(s_0, \sigma, t, \varepsilon_T) \in \mathcal{K}$, all $m \ge m_0$, and all $0 < \varepsilon \le \varepsilon_0$, if $A \subseteq R_m^2$ and $X \subseteq R_m$ satisfy:
- **(i)** $|A| \ge q^{(\sigma - \varepsilon)m}$ and $|A \cap (z + t^k R_m^2)| \le q^{-s_0 k + \varepsilon m}|A|$ for all $1 \le k \le m$ and $z \in R_m^2$ (no upper bound on $|A|$ is required);
- **(ii)** $|X| \ge q^{(t - \varepsilon)m}$ and $|X \cap (a + t^k R_m)| \le q^{-t k + \varepsilon m}|X|$ for all $1 \le k \le m$ and $a \in R_m$;
- **(iii)** *(Strong projective cross-ratio tree avoidance)* with $L := \lceil \delta_{\mathcal{P}} m \rceil$, for every $0 \le r_* \le \lfloor c_* m \rfloor$, every $x_1, x_2 \in R_m$ with $v_t(x_1 - x_2) \le r_*$, every admissible triple $(d, e_0, \gamma)$ ($df/e_0 \ge 2$), and every $B \in \mathcal{P}_{d,e_0,\gamma}(L; r_*; x_1, x_2)$, one has $|X \cap B| \le q^{-\varepsilon_T m}|X|$;

then there exists $X_{\mathrm{bad}} \subseteq X$ with $|X_{\mathrm{bad}}| \le q^{-c m}|X|$ (in fact with $q^{-\varepsilon_0 m}$ in both density thresholds, as formalized in Lean) such that for every $\theta \in X \setminus X_{\mathrm{bad}}$ and every $A' \subseteq A$ with $|A'| \ge q^{-c m}|A|$, one has $|\pi_\theta(A')| \ge q^{(\sigma/2 + c)m}$.

### Theorem 1.6 (Local-Similitude Pruning, Deterministic Sub-$1/2$ Cantor Sets, and Hausdorff Projections)
Let $q = p^f$ and $K = \mathbb{F}_q((t))$.
- **(a) Local-Similitude Pruning Lemma:** Let $1 \le L \le m$, $r_* \ge 0$ with $L + 2r_* \le m$, and set $r_1 := \lceil L/2 \rceil + r_*$. For any $x_1, x_2 \in R_m$ with $v_t(x_1 - x_2) \le r_*$, any $x_0 \in U_{r_*}(x_1, x_2)$ ($\alpha := x_0 - x_1$, $\beta := x_0 - x_2$), and any $h \in t^{r_1} R_m$, the point $x_0 + h$ lies in the same valuation shell as $x_0$ and satisfies

$$\frac{\widehat{\Phi}_{x_1, x_2}(x_0 + h)}{\widehat{\Phi}_{x_1, x_2}(x_0)} = 1 + \frac{x_1 - x_2}{\alpha \beta}\,h + R_2(h) \quad \text{in } R_{m - r_*}, \qquad v_t(R_2(h)) \ge 2r_1 - 2r_* \ge L.$$

When $L \ge 6r_* + 2$, every slice $B \cap (x_0 + t^{r_1} R_m)$ of any $B \in \mathcal{P}_{d,e_0,\gamma}(L; r_*; x_1, x_2)$ lies in a single affine twisted-tree coset at scale $L_1 := L - r_1 - 2r_* \ge 1$ (and when $L \ge 6r_* + 6$, $L_1 \ge 3$ gives at least $\lfloor (L_1 - 1)/2 \rfloor \ge 1$ active pruning levels), so uniform affine twisted-tree non-concentration inside $t^{r_1}$-balls implies Theorem 1.5(iii).
- **(b) Explicit Deterministic Sub-$1/2$ Family:** Let $D \subseteq \mathbb{F}_q$ satisfy $|D| \ge 2$ and not be contained in any affine proper-subfield coset $c_0 + c_1 \mathbb{F}_{p^{e_0}}$ ($e_0 \mid f$, $e_0 < f$; when $q = p$ is prime, any $D \subseteq \mathbb{F}_p$ with $|D| \ge 2$). The regular-branching $t$-adic Cantor set $C_D := \{\sum_{n=0}^\infty d_n t^n : d_n \in D\}$ is Ahlfors $t$-regular of dimension $t = \log_q |D| \in (0, 1]$ (attaining arbitrarily small $t \in (0, 1/2]$), and for every $\delta_{\mathcal{P}} \in (0, 1)$ there exists $\varepsilon_T(q, D, \delta_{\mathcal{P}}) > 0$ uniform over all $c_* \in (0, \delta_{\mathcal{P}}/16]$ such that every sufficiently large truncation $\rho_m(C_D)$ and rescaled blow-up satisfies Theorem 1.5(iii).
- **(c) Sub-$1/2$ Hausdorff-Dimension Bourgain Projection Theorem:** For any compact Ahlfors $t$-regular $\Lambda \subseteq \mathcal{O}_K$ ($t \in (0, 1]$) whose $t$-adic blow-ups uniformly satisfy part (a) (in particular any $C_D$ with $t \in (0, 1/2]$) and any $\sigma_0 \in (0, 2)$, there exists $\eta = \eta(q, \Lambda, \sigma_0) > 0$ such that every Borel $E \subseteq \mathbb{F}_q((t))^2$ with $\dim_{\mathrm{H}}(E) = \sigma_0$ satisfies $\sup_{\theta \in \Lambda} \dim_{\mathrm{H}} \pi_\theta(E) \ge \sigma_0/2 + \eta(q, \Lambda, \sigma_0)$, strictly beating both Kaufman and Falconer-Mattila across all of $\mathcal{D}_{\mathrm{proj}}$.

### Theorem 1.7 (Sub-Half Furstenberg Sets Over Non-Concentrated Cantor Fibers)
Let $K_0 \subseteq \mathcal{O}_K$ be any compact Ahlfors $s$-regular set with $s \in (0, 1/2)$ whose blow-ups uniformly satisfy the affine twisted-tree pruning criterion of Theorem 1.6(a) (in particular, any $K_0 = C_D$ from Theorem 1.6(b) with $s = \log_q |D| \in (0, 1/2)$). Then there exists $\eta_* = \eta_*(q, K_0, s) > 0$ such that for every $t \in (s, 2 - s)$ and every $(s,t)$-Furstenberg set $E \subseteq K_0 \times \mathcal{O}_K$,

$$\dim_{\mathrm{H}}(E) \ge \max\bigl\{2s,\; 2s + t - 1,\; s + t/2 + \eta_*(q, K_0, s)\bigr\}.$$

On the entire sub-half triangle $\mathcal{T}_{\mathrm{Furst}} = \{0 < s < 1/2,\; 2s \le t \le 1\}$ (including the classical $t = 1$ range), this strictly improves both Wolff and Fu-Ren, contrasting sharply with the Ahlfors $s$-regular subring fiber $R_d \times M_k$ of Theorem 1.4(b), which satisfies $\dim_{\mathrm{H}}(R_d \times M_k) = s + t/2$ with zero gain.

### Remark 1.8 (Role of the Horizontal-Fiber Constraint and Open Problem 1)
Under point-line duality $(a,b) \leftrightarrow \ell_{a,b} = \{y = ax + b\}$, the horizontal coordinate $x \in \pi_x(E)$ acts as the projection parameter in $\pi_x(b, a) = b + xa = y$. Restricting $\pi_x(E) \subseteq K_0$ locks the dual direction covering number at $|\rho_\Delta(K_0)| \asymp \Delta^{-s}$ across all scales and bypasses an unconstrained characteristic-$p$ $ABC$ sum-product theorem (which fails unconditionally by Theorem 1.4(b)).

---

## 2. Section Map and Open Problems (`paper/main.tex`)

- **Section 2:** Proof of Proposition 1.1 (via $u = x^q - x$ and Hensel lifting) and Proposition 1.2 (ultrametric Kaufman/Falconer-Mattila, exact $R_m^2$ high-low decomposition, and semi-well-spaced transfer).
- **Section 3:** Proof of Theorem 1.4 (Möbius circle $v_t = 7$ escape, non-monomial $\mathbb{F}_2[[t^2+t^3]]$, truncated $R_d$-module triples, and Bachoc-Serra-Zémor linear Kneser ceiling).
- **Section 4:** Proof of Theorem 1.5 coupling `charp-sumproduct-fourier` sub-half $L^2$-flattening with graph BSG, Ruzsa-Petridis, 2D Frostman pre-filtering, fixed-shell Möbius bi-Lipschitz inheritance, and non-unit Fiber-Ruzsa reductions.
- **Section 5:** Proof of Theorem 1.6 (mod-$t^L$ Taylor linearization, deterministic $C_D$ pruning, and Davies-Frostman multiscale Hausdorff assembly).
- **Section 6:** Proof of Theorem 1.7 via point-line duality, steep-line rescaling, countable stability, and Theorem 1.6(c).
- **Section 7 (Open Problems 1-4):**
  - *Open Problem 1 (Characteristic-$p$ $ABC$ Sum-Product Theorem):* Determine the weakest non-concentration condition on $(A, B, C) \subseteq R_m^3$ ruling out truncated $R_d$-module triples and their Möbius transforms under which $\exists c \in C$ with $|A + cB| \ge q^{\chi m}|A|$ (and test whether $ABC$ holds unconditionally for $\beta + \gamma > 1$).
  - *Open Problem 2 (Multi-Scale Subring Drift and General Non-Ahlfors Furstenberg Sets):* Remove $E \subseteq K_0 \times \mathcal{O}_K$ in Theorem 1.7 under intrinsic non-concentration allowing local algebraic drift across monomial and non-monomial subrings across scales.
  - *Open Problem 3 (Quantitative and Sharp Gain Exponents):* Bypass the polynomial bounded-torsion PFR losses inherited from $L^2$-flattening (currently below $10^{-7}$) and test whether $\min\{s+t, (3s+t)/2, s+1\}$ holds over $C_D \times \mathcal{O}_K$.
  - *Open Problem 4 (Higher-Dimensional Grassmannian Projections and Pinned Distances):* Extend Theorems 1.5-1.6 to $k$-plane projections $G(d, k)$ and pinned distances over $\mathbb{F}_q((t))^d$ ($d \ge 3$).

---

## 3. Honest Verification Boundary (Table 1 of `paper/main.tex`)

All Tier 1 modules ($10{,}981$ lines across 7 modules plus `CharpProjections.lean`, 51 flagship theorems) compile under Lean 4.36.0 (`leanprover/lean4:v4.36.0`) with pinned `mathlib4` (`fc4f59e5`), `teorth/pfr` (`54dc86a9`), and `charp-sumproduct-fourier` (`66ac5e39`), `autoImplicit = false`, `relaxedAutoImplicit = false`, zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`partial`/`opaque`, and `#print axioms` restricted strictly to `{propext, Classical.choice, Quot.sound}`.

| Module / Layer | Verified Content & Exact Exported Identifiers | Paper Reference |
| :--- | :--- | :--- |
| **Tier 1: Machine-Verified in Lean 4.36.0** | **`CharpProjections` (zero `sorry`/axioms)** | |
| `HighLowAndFalconer.lean` | 2D finite-ring Plancherel/Parseval (`plancherel_2D`, `parseval_2D`); exact constant-1 high-low incidence inequality (`high_low_low_term_eq`, `high_low_high_term_le`, `finite_ring_high_low_incidence`); finite-ring Falconer-Mattila $L^2$ projection and exceptional-set bounds (`falconer_proj_parseval`, `finite_ring_falconer_frostman_l2_bound`, `finite_ring_falconer_projection_lower_bound`, `finite_ring_falconer_projection_exceptional_bound`). | Prop. 1.2(a) (finite-ring Falconer-Mattila), (b), Eq. (1.4), Sec. 2 |
| `ObstructionAtlas.lean` | Universal proper-subfield dimension ceiling $\le 1/2$ (`universal_proper_subfield_ratio_le_half`); Möbius subfield circle sharp $1/2$ projection and exact $v_t = 7$ escape from $\mathcal{Q}_2$ (`mobius_subfield_circle_projection_sharp`, `mobius_circle_escapes_Q2`, `mobius_circle_not_quotient_twisted_tree`); non-monomial $\mathbb{F}_2[[t^2+t^3]]$ subring (`nonmonomial_f2_subring_card_and_projection`); truncated $R_d$-module progression triples (`truncated_module_triple_abc_and_furstenberg_failure`, `truncated_module_triple_furstenberg_2s_sharp`, `truncated_module_triple_abc_superhalf_example`). | Prop. 1.1 (degree ceiling), Thm. 1.4(a)(i),(iii),(iv) (finite-ring), (b) ($R_d$-modules), Eq. (1.7), Sec. 3 |
| `LocalSimilitudePruning.lean` | Exact mod-$t^L$ Möbius local-similitude linearization at $r_1 = \lceil L/2 \rceil + r_*$ (`mobius_local_similitude_mod_tL`, `mobius_local_similitude_tPow_mod_tL`, `mobius_local_similitude_diff_mod_tL`, `mobius_local_similitude_lead_coeff`); unconditional strong $\mathcal{P}$-avoidance for regular-branching $C_D$ over arbitrary $\mathbb{F}_q$ (`cantor_strong_proj_tree_pruning`, `cantor_digit_set_strong_proj_tree_avoidance`). | Thm. 1.6(a)-(b), Eq. (1.9), Sec. 5 |
| `BabyProjection.lean` | Standalone non-unit Fiber-Ruzsa baby projection (`nonunit_baby_projection_subhalf`, `nonunit_baby_projection_super_half`, `fiber_ruzsa_nonunit_reduction`) plus shared core predicates/lemmas (`IsFrostmanFinset`, `uniformMeasure`, `proj_all_scale_frostman`, `l2_flattening_to_sumset_expansion`) imported by `ProjectionReduction.lean` and `BourgainProjection.lean`. | Thm. 4.1 & shared core, Sec. 4 |
| `ProjectionReduction.lean` | Graph BSG (`graph_bsg_dense_sumset`), Ruzsa-Petridis and injective sumset bounds (`ruzsa_petridis_diff_product_bound`, `injective_sumset_le_diff_mul_restricted_unit`), 2D Frostman pre-filtering (`bad_concentration_directions_small`), fixed-shell Möbius bi-Lipschitz and cross-ratio tree inheritance (`mobius_shell_frostman_and_tree`), and coordinate-change identities. | Discretized projection reduction, Sec. 4 |
| `BourgainProjection.lean` | High-degree shell extraction and heavy-fiber BSG contraction (`bourgain_shell_high_degree_extraction`, `bourgain_bsg_heavy_fiber_and_unit_expansion`); explicit-depth, compact-box uniform, and pointwise single-scale characteristic-$p$ discretized Bourgain projection on $R_m^2$ (`discretized_bourgain_projection_explicit_deltaP`, `discretized_bourgain_projection_compact_box`, `discretized_bourgain_projection_subhalf`). | Thm. 1.5, Sec. 4 |
| `CantorFurstenberg.lean` | Exact $t$-adic Cantor Frostman regularity (`cantorFinset_isFrostman`); unconditional sub-$1/2$ discretized Bourgain projection for $C_D$ (`cantor_digit_set_bourgain_projection_subhalf`); unconditional single-scale finite-ring Cantor-fiber sub-half Furstenberg lower bound (`finite_ring_cantor_furstenberg_subhalf`, pointwise in $t \in (0, 2)$). | Thm. 1.6(b) + Thm. 1.5, pointwise-$t$ finite-scale core of Thm. 1.7, Secs. 5-6 |
| **Tier 2: Paper-Verified Assembly & Literature** | **Continuous / measure-theoretic proofs in `paper/main.tex`** | |
| Closed subrings, affine escape & linear Kneser | Complete topological classification of closed (unital and non-unital) subrings of $\mathcal{O}_K$ via $u = x^q - x$ and Hensel lifting; affine proper-subfield escape $\lvert M(\mathcal{O}_F) \cap (a+bF')\rvert \le 2$ and continuous Hensel separability / $\mathbb{F}_2[[t^2]]$-intersection of $\mathbb{F}_2((t^2+t^3))$; inseparable linear Kneser ceiling $\beta + \gamma \le 1$ and deficit $\le 1/(2[K:H]) \le 1/4$ citing Bachoc-Serra-Zémor (2018). | Prop. 1.1, Thm. 1.4(a)(ii),(iv) (continuous), (b), Eq. (1.8) |
| Continuous baseline & high-low | Continuous ultrametric Kaufman and Falconer-Mattila Hausdorff exceptional-set bounds; multiscale semi-well-spaced high-low transfer following Guth-Solomon-Wang, Chu, and Ren-Shen. | Prop. 1.2(a), (c), Sec. 2 |
| Continuous Hausdorff projection | Sub-$1/2$ Hausdorff-dimension Bourgain projection theorem for $C_D$ and locally pruned $\Lambda$, via Davies's Frostman lemma, Borel measurability, Fubini dyadic mass-layer pigeonholing, and Theorem 1.5. | Thm. 1.6(c), Sec. 5 |
| Continuous sub-half Furstenberg | Continuous Hausdorff-dimension sub-half $(s,t)$-Furstenberg lower bound $\dim_{\mathrm{H}}(E) \ge \max\{2s, 2s+t-1, s + t/2 + \eta_*\}$ over $K_0 \times \mathcal{O}_K$, via point-line duality, steep-line rescaling, countable stability, and dyadic scale pigeonholing. | Thm. 1.7, Sec. 6 |

---

## 4. Appendix A: Deterministic Finite-Ring Dual-Litmus Suite (`C1`-`C8`, 8/8 Passing)

Executed by `scripts/verify_charp_projections.py` using exact arithmetic in $R_m = \mathbb{F}_q[t]/(t^m)$ (zero random seeds, zero Monte Carlo) and exact IEEE 754 2D DFT with respect to $\psi_m$ in `C5`-`C6`.

| Control | Ambient Ring | Object / Regime | Theoretical Prediction vs. Exact Measured Output |
| :--- | :--- | :--- | :--- |
| `C1` (Neg) | $\mathbb{F}_3[[t]]/(t^6)$; $\mathbb{F}_p[[t]]/(t^8)$ ($p \in \{2,3,5\}$) | Möbius circle $X = M(\mathcal{O}_F)$, $G = L(\mathcal{O}_F^2)$ ($\lvert\mathcal{O}_F\rvert=\lvert X\rvert=27$, $\lvert G\rvert=729$) | *Pred:* $\lvert\pi_x(G)\rvert = \lvert G\rvert^{1/2} = 27$ for all $x \in X$; odd $v_t = 7$ escape from $\mathcal{Q}_2$. *Meas:* $\min = \max = 27$ across all $27$ directions; $v_t(M(u_1)/M(u_2) - M(u_3)/M(u_4)) = 7$ with $t^7$-coeff. $1, 2, 4$ in $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5$. |
| `C2` (Neg) | $\mathbb{F}_2[[t]]/(t^m)$ ($m \in \{8, 10\}$) | Non-monomial subring $R = \rho_m(\mathbb{F}_2[[t^2+t^3]])$ | *Pred:* $\lvert R\rvert = 2^{\lceil m/2\rceil}$, add/mul closed, non-monomial, $\lvert\pi_x(R^2)\rvert = \lvert R\rvert$. *Meas:* $\lvert R\rvert=16$ ($m=8$), $\lvert R\rvert=32$ ($m=10$), closed and non-monomial (`True`); $\lvert\pi_x(R^2)\rvert = 16$ identically for all $16$ directions at $m=8$. |
| `C3` (Neg) | $\mathbb{F}_2[[t]]/(t^6)$ ($d=3$) | $R_3$-module triples: (a) $(a_1, b)=(1,2)$ ($s=1/3, t=4/3$); (b) $(2,1)$ ($s=2/3, t=1$) | *Pred:* (a) zero $ABC$ gain, $\lvert E\rvert < 2^{\frac{3s+t}{2}\cdot 6}$; (b) $\lvert E\rvert = 2^{2s\cdot 6}$ (Wolff sharp). *Meas:* (a) $\lvert M_2+cM_1\rvert = 16 = \lvert M_2\rvert$ for all $8$ units $c \in S$, $\lvert\pi_c(M_2 \times M_1)\rvert = 16 < 32$, $\lvert E\rvert=64 < 128$ ($\lvert\mathcal{L}\rvert=256$, $\lvert E \cap \ell\rvert=4$); (b) $\lvert\mathcal{L}\rvert=64$, $\lvert E \cap \ell\rvert=16$, $\lvert E\rvert=256 = 2^{2s\cdot 6}$. |
| `C4` (Neg) | $\mathbb{F}_2[[t]]/(t^8)$ ($d=4$) | Linear Kneser audit ($\beta=\gamma=1/2$): intermediate $H$ vs. $\operatorname{Stab} = R_4$ ($a_1=2, b=2, a_2=3$) | *Pred:* $\beta+\gamma \le 1$ and deficit $(\beta+\gamma-\alpha)/2 = 1/(2[K:\operatorname{Stab}]) \le 1/4$. *Meas:* $\lvert M_1\rvert=\lvert S\rvert=16$; for $H$ ($[K:H]=2$): $\lvert M_2\rvert=16$ ($\alpha=0.50$), deficit $0.2500 = 1/4$; for $R_4$ ($[K:R_4]=4$): $\lvert M_2\rvert=64$ ($\alpha=0.75$), deficit $0.1250 = 1/8$. |
| `C5` (Pos/Neg) | $(\mathbb{F}_2[[t]]/(t^4))^2$, $(\mathbb{F}_3[[t]]/(t^3))^2$ | Weighted incidences: $\lvert\mathcal{T}\rvert=32, \|w\|_2=15.2418$ ($q=2$); $\lvert\mathcal{T}\rvert=54, \|w\|_2=30.4597$ ($q=3$) | *Pred:* $L = q^{-k}\mathcal{I}_{\mathrm{thick}}$ exact; $\lvert H\rvert \le q^{(m+k-1)/2}\lvert\mathcal{T}\rvert^{1/2}\|w\|_2$. *Meas:* $\lvert L - q^{-k}\mathcal{I}_{\mathrm{thick}}\rvert \le 1.14 \times 10^{-13}$ for all $k$; $\lvert H\rvert/\text{bound} \in [0.009, 0.022]$ ($q=2, k=1,2,3$) and $[0.026, 0.042]$ ($q=3, k=1,2$). |
| `C6` (Pos) | $(\mathbb{F}_2[[t]]/(t^4))^2$, $(\mathbb{F}_3[[t]]/(t^3))^2$ | Falconer $L^2$ Parseval on full $X=R_m$ and unit $X=R_m^\times$ | *Pred:* $E_{\mathrm{direct}} = E_{\mathrm{Parseval}} \le \text{Fal}_{\mathrm{Fourier}} \le \text{Fal}_{\mathrm{Phys}}$. *Meas:* $\lvert E_{\mathrm{direct}} - E_{\mathrm{Parseval}}\rvert \le 1.39 \times 10^{-17}$ in all $4$ cases (e.g., $q=2, R_4^\times$: $0.07004822 \le 0.08810946 \le 0.18719540$; $q=3, R_3^\times$: $0.04015706 \le 0.04316542 \le 0.07559368$). |
| `C7` (Pos/Neg) | $\mathbb{F}_5[[t]]/(t^{10})$ ($L=6, r_*=1$); $\mathbb{F}_5[[t]]/(t^8)$; $\mathbb{F}_9[[t]]/(t^6)$; $\mathbb{F}_5[[t]]/(t^{12})$ | Sharpness of $r_1 = \lceil L/2 \rceil + r_*$; pruning of $C_{\{0,1\}}$ and $C_{\{0,1,\alpha\}}$; positive Möbius capture | *Pred:* fails at $r_1=3$, exact at $r_1=4$; exponential Cantor decay vs. $100\%$ Möbius capture. *Meas:* $r_1=3$: $v_t(R_2(h))=4 < 6$ (`False`); $r_1=4$: $v_t(R_2(h))=6 \ge 6$ (`True`); $C_{\{0,1\}}$ capture $\le 8/64$ ($12.50\%$); $C_{\{0,1,\alpha\}}$ capture $\le 64/729$ ($8.78\%$); $M(\mathbb{F}_5[[t^2]])$ in $B(M(1), 5^{-6})$ mod $t^{12}$: $125/125$ ($100.00\%$). |
| `C8` (Pos vs. Neg) | $R_4 = \mathbb{F}_5[[t]]/(t^4)$ ($\lvert R_4\rvert=625$, $\lvert G\rvert=625$, $\lvert G\rvert^{1/2}=25$) | $G_L = L(\mathcal{O}_F^2)$ and $G_0 = \mathcal{O}_F^2$ along $X_{\mathrm{mob}}, X_{\mathrm{sub}}$ ($\dim = 0.50$) vs. $C_{\{0,1\}}$ ($\lvert X\rvert=16, \dim = 0.4307 < 1/2$) | *Pred:* zero expansion on $X_{\mathrm{mob}}, X_{\mathrm{sub}}$; strong expansion on $C_{\{0,1\}}$. *Meas:* on $G_L$: $X_{\mathrm{mob}}$ has $0/25$ expanding (mean $25.0$), $C_{\{0,1\}}$ has $14/16$ ($87.5\%$) expanding (dist. $\{25: 2,\, 125: 2,\, 625: 12\}$, mean $487.5$); on $G_0$: $X_{\mathrm{sub}}$ has $0/25$ expanding (mean $25.0$), $C_{\{0,1\}}$ has $12/16$ ($75.0\%$) expanding (dist. $\{25: 4,\, 125: 4,\, 625: 8\}$, mean $350.0$). |

---

## 5. Key References

Full bibliographic details appear in [`paper/main.tex`](main.tex):
- **Companion engine & bounded-torsion PFR:** `FWB1997` (with Gemini 4 Neon), *Sub-half discretized sum-product, $L^2$-flattening, and nonlinear Fourier decay over positive-characteristic local fields* (`charp-sumproduct-fourier`, 2026); Gowers-Green-Manners-Tao (`arXiv:2404.02244`).
- **Real & $p$-adic projections and Furstenberg sets:** Bourgain (2010), Kaufman (1968), Falconer (1982), Wolff (1999), Guth-Solomon-Wang (2019), Fu-Ren (2024), Orponen-Shmerkin (Duke 2023; JAMS 2026), Ren-Wang (`arXiv:2308.08819`), Salehi Golsefidy (2020), de Saxcé (2025), Chu (`arXiv:2510.20104`), Ren-Shen (`arXiv:2511.01257`), O'Regan (`arXiv:2603.29145`), Shen (`arXiv:2607.12251`).
- **Field extensions, subrings, Kakeya, and measure theory:** Bachoc-Serra-Zémor (*Combinatorica* 2018), Kneser (1953), Davies (1952), Edgar-Miller (2003), Arsovski (JAMS 2024), Salvatore (*Mathematika* 2023), Mattila (2015).
