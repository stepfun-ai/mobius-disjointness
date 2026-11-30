# Outline of results and proof architecture
## Setting and conventions
- `G = UT₃(ℝ)`, with `(x,y,z)` representing `[[1,x,z],[0,1,y],[0,0,1]]` and `(x,y,z)(x′,y′,z′) = (x+x′,y+y′,z+z′+xy′)`; `Γ = UT₃(ℤ)`, `Y = Γ\G`, `𝕋 = ℝ/ℤ`.
- Write `φ = (a,b,c) : 𝕋 → G` and `T_α(t,Γg) = (t+α,Γgφ(t))` on `X = 𝕋 × Y`; `μ` is the Möbius function.
- Fix a left-invariant metric on `G`, its quotient metric on `Y`, and a product metric. `‖F‖_Lip = ‖F‖_∞ + Lip(F)`; `MobiusHeisenberg.Heisenberg.lip_norm_le` is its two-constant formulation in `MobiusHeisenberg/Defs.lean`.
- Inversion identifies `Γ\G` with `G/Γ`, so the standard nilsequence estimates apply with fixed metric comparison constants; in particular `ΓgA^m` becomes `A^{-m}g^{-1}Γ`, a polynomial orbit.
- A filtered nilmanifold `Z = G/Γ` has a rational Mal′cev basis, dimension `Z.D`, degree at most `Z.d`, and metric `Z.quotient_distance`. `Z.IsPolynomial g` means `g(n) = ∏_{i=0}^{Z.d} g_i^{C(n,i)}` with `g_i ∈ G_i`.
- `C_Z` depends only on `Z`. Constants in `≪` estimates are independent of the rotation, initial point, and time scale unless stated otherwise.
- The outside statements in `MobiusHeisenberg/External/` are explicit hypotheses, not axioms: `hCop`, `hWeil`, `hGTF`, `hGTM`, `hK`, `hInv`, and `hMaj`. No GRH is assumed.

## Main results
**Theorem 1 (1).** If `a,b,c` are real-valued, `1`-periodic, and their lifts to `ℝ` are real analytic, then every `F ∈ C(𝕋 × Y, ℂ)` satisfies
`lim_{N→∞} sup_{α∈ℝ} sup_{x∈𝕋×Y} |(1/N) ∑_{m=1}^N μ(m)F(T_α^m x)| = 0`.
The Lean form gives, for each `ε > 0`, an `N₀` making this supremum at most `ε` for all `N ≥ N₀`; analyticity is `AnalyticAt ℝ` at every lift coordinate. Component means and rotation numbers are unrestricted.
**Corollary 7.** The conclusion holds if, for fixed `c,C > 0` and `β > 0`, `|â(k)| + |b̂(k)| + |ĉ(k)| ≤ C e^{-c|k|^β}` for every `k ∈ ℤ`.
Fourier coefficients see functions only almost everywhere, while the dynamics uses pointwise values. The continuous representative is intended; the Lean hypotheses impose continuity explicitly, which makes the entries smooth and equal to their absolutely convergent Fourier sums.
Every fixed Gevrey order is also allowed: for `σ > 0`, a lift satisfying `|f^{(n)}(t)| ≤ C₀ R^n (n!)^σ` implies the conclusion (`σ = 1` is analyticity). The Lean Gevrey form assumes `C^∞` and these differentiated bounds. Both corollaries have the same seven hypotheses as Theorem 1.

## Numbered estimates and definitions
### (2) Polynomial orbit growth
`Lip(T_α^m) ≪ (1+m)²` uniformly in `α` for a fixed `C¹` cocycle (in particular, a real-analytic one). Matrix-product and derivative sum formulas prove this and give zero topological entropy. It supplies Lemma 2 with `m = 4`, `s = 2`.
### (3)–(5) Periodic character models `Θ(N,q)`
For `N,q ≥ 1`, each squarefree `d ∣ q` has `q_d = q/d`, a real Dirichlet character `χ_d` modulo `q_d`, and the coefficient
`κ_d = (q_d/φ(q_d)) · (d/(3N)) · ∑_{m≤3N/d} μ(m) 1_{(m,d)=1} χ_d(m)`  (3),
or `κ_d = 0` if the term is deleted. For `d = (n,q)`, define
`θ(n) = μ(d)κ_dχ_d(n/d)` if `d` is squarefree, and `θ(n) = 0` otherwise  (4).
Characters may depend on `N,q,d`; imprimitive zero values are retained. The real weight `θ` is `q`-periodic, and complete-period counting gives
`|κ_d| ≤ 1 + q/(3N)`, `‖θ‖_∞ ≤ 1 + q/(3N)`  (5).
These are `MobiusHeisenberg.PeriodicModel.coefficient` and `MobiusHeisenberg.PeriodicModel.theta_class`; (5) controls the replacement of `H/q` by actual residue counts.
### (6) Cost of large gcds
With `B ≥ 1` and `D = (log N)^B`, prime-power counting gives `(1/N)∑_{N<n≤2N} log(n,q) ≤ ∑_{p^j∣q}(log p)/p^j + (log q)/N ≪ log log(3q) + (log q)/N`. Markov and (5) make the contribution of gcds above `D` at most `O(1/B)+o(1)` in Lemma 2; this input is elementary.
### (7) Small conductor cancellation
If `r_d` is the conductor of the primitive character inducing `χ_d`, then, for `q ≤ N^{1/10}` and fixed `B,E,A > 0`,
`d ≤ D`, `r_d ≤ (log N)^E` implies `|κ_d| ≪_{B,E,A}(log N)^{-A}`  (7).
This eliminates small-conductor terms uniformly in the possibly large `q`. It uses Davenport [1, (1.1)], exposed as `MobiusHeisenberg.Literature.SiegelWalfisz.coprime_moebius_character_bound`, after passing to primitive characters and imposing coprimality to `q`.
### (8) Uniform character moments
Let `χ` modulo `Q` be induced by a primitive real character of conductor `r`. If `1 ≤ h₁,…,h_{2k} ≤ L` include a shift of odd multiplicity, then every interval `J` of length `Y` satisfies
`|(1/Y)∑_{m∈J}∏_{i=1}^{2k}χ(m+h_i)| ≪_k L^{k(2k−1)}r^{-1/4} + Q/Y`  (8).
This handles large conductors by character moments; its arithmetic input is quadratic Weil [5, Chapter 11], as `MobiusHeisenberg.Literature.Weil.quadratic_character_bound`.
### (9) Entropy of orbit patterns
For fixed `F,d,L`, the pattern `(F(S_α^{dh}z))_{1≤h≤L}` has a supremum-norm `η`-net of size `≪_F η^{-m}(dL)^{sm}`, uniformly in `α,z`  (9). A mesh of radius `c_Fη/(dL)^s` suffices.
### (10) Mean maximum block correlation
Put `Q = q_d`, `Y = N/d`. A `2k`-block character moment, using (8) and the net (9), bounds the mean maximum block correlation by
`η + O_{k,F}(η^{-m}(dL)^{sm}[L^{-k} + L^{k(2k−1)}r^{-1/4} + Q/Y])^{1/(2k)}`  (10).
The bracket distinguishes even multiplicities, Weil loss, and period completion. Taking `k > sm`, `η = (log N)^{-2}`, and suitable powers of `L,E` yields, for `r_d > (log N)^E`,
`|(d/N)∑_{N/d<m≤2N/d}χ_d(m)F(S_α^{dm}z)| ≪_{B,F}(log N)^{-2}`.
This is summed over `d ≤ D` in Lemma 2, using (7)–(9).
### (11) Hybrid short-progression theorem
For real multiplicative `f` with `f(1) = 1` and `|f(n)| ≤ 1`, a globally chosen `χ` modulo `q` satisfies
`∫_X^{2X}∑_{a mod q}^{*}|∑_{x<n≤x+h,n≡a(q)}f(n) − (χ(a)h/φ(q))·(1/(3X))∑_{n≤3X}f(n)χ̄(n)|² dx ≪ εφ(q)X(h/q)²`  (11).
Here `∑*` is over reduced residues; `q ≤ X^{ε²⁰⁰}`, `X ≥ h ≥ 10q`, `ε ≥ (log(h/q))^{-1/200}`, and `q` is `(h/q)^{ε²}`-typical, meaning that for every `t ≥ (h/q)^{ε²}` at most `π(t)/100` primes `p ≤ t` divide `q`. The main term may be deleted for nonreal `χ`; `χ` depends on `f,X,q`, not `h,x`.
This is KMT [4, Corollary 1.6]; `hK = MobiusHeisenberg.Literature.KMT.hybrid_subpower` is the specialized range used next.
### (12) Integrated residue-class comparison
For `q ≤ N^{min(ε²⁰⁰/2,1/20)}` and `N^{4/5} ≤ H ≤ N`, choose `θ ∈ Θ(N,q)` with
`(1/N)∫_N^{2N}∑_{a mod q}|∑_{x<n≤x+H,n≡a(q)}(μ(n)−θ(n))| dx ≪ √ε H + q`  (12).
Apply (11) to `f_d(m) = μ(m)1_{(m,d)=1}`, `X = N/d`, `h = H/d`, `q_d = q/d`. Cauchy–Schwarz and `∑_{d∣q}φ(q/d) = q` avoid a divisor loss; (5) controls rounding. Lean states it as `MobiusHeisenberg.Nilsequence.GrowthComparison.windowed_average_comparison`, with `q ≤ N^{ρ′}` and `N^{1−ρ′} ≤ H ≤ N` for some `0 < ρ′ < 1/100`.
### (13) Growing-observable comparison
For `N ≥ 1`, Lemma 3 produces, for one-bounded `Ψ` with `‖Ψ‖_Lip ≤ N^ρ` and every adapted polynomial `g`,
`|(1/N)∑_{N<n≤2N}(μ(n)−θ(n))Ψ(g(n)Γ)| ≤ C_Z√ε + err(N)`  (13),
where `q ≤ N^{1/10}`, `θ ∈ Θ(N,q)`, and `err(N) → 0` uniformly in `Ψ` and all polynomial coefficients.
### (14) Transfer estimate in Lemma 3
Factor `g_N` on `[3N]` as `e_g g′γ` at scale `M ≤ max(2,N^ρ)^{C_A}`: smooth `e_g`, totally equidistributed `g′`, and periodic rational `γ`. After rational conjugation on each residue class, with `H = ⌊N/M³⌋`,
`|Ψ_N(g_N(n)Γ) − V_{a,x}(g_a(n)Λ_a)| ≪ ‖Ψ_N‖_Lip · M(H+1)/N ≪ M^{-1}`  (14)
for `n ∈ (x,x+H]` in that residue class. The inputs are Green–Tao factorization [2, Theorem 1.19] and the conjugation/metric estimates of [1, Section 2], packaged as `hGTF`.
### (15) Product stability
For two length-`h` strings of Heisenberg matrices with bounded entries and entrywise differences at most `ρ ≤ 1`, their products differ by `O(hρ)` horizontally and `O(h²ρ)` centrally; the relative product behaves likewise. When `h²ρ = o(1)`, quotient distance after any initial `Γg` is `O(h²ρ)`  (15).
This elementary estimate gives observable error `O(h³|ω|)` on length-`h` windows after a base-step change `ω`, with smaller base-coordinate error. It supports Lemmas 5–6 and (20).
### (17) Left-trivialised velocity
For `D = (x,y,z)`, `D^{-1}Ḋ = (ẋ,ẏ,ż−xẏ)`  (17). This is `MobiusHeisenberg.Heisenberg.Group.velocity`; it bounds parameter derivatives and the differential of right translation by `(x,y,z)^{-1}`, of norm `O(1+|x|+|y|)`.

## Numbered lemmas
### Lemma 2 — removal of the periodic model
Let `S_α` act on a fixed compact `m`-dimensional Riemannian manifold `X`, with `Lip(S_α^j) ≤ C(1+j)^s` for all `α,j` and fixed `s > 0`. For every continuous `F : X → ℂ`,
`lim_{N→∞} sup_{1≤q≤N^{1/10}} sup_{θ∈Θ(N,q)} sup_{α,z} |(1/N)∑_{N<n≤2N}θ(n)F(S_α^n z)| = 0`.
The Lean statement is general over an arbitrary index type and gives an explicit `ε,N₀`. Its Heisenberg specialization needs only `C¹` entries, with `m = 4`, `s = 2`, since (2) uses only first derivatives.
**Role and inputs.** Removes the model on the original system even after `θ` has been chosen using `α,z,N`. Estimates (3)–(10) use Davenport through (7) and Weil through (8), giving hypotheses `hCop,hWeil`.
### Lemma 3 — comparison for a growing observable
Fix a filtered nilmanifold `Z` of fixed dimension and degree. For every `0 < ε < 1/2`, there is `ρ > 0` such that (13) holds for every one-bounded `Ψ` with `‖Ψ‖_Lip ≤ N^ρ` and every adapted polynomial `g`, with `1 ≤ q ≤ N^{1/10}` and `θ ∈ Θ(N,q)`; `err(N) → 0` uniformly in the observable and polynomial coefficients.
**Role and inputs.** Converts the Möbius sum into a removable periodic weight. Apply (12) to windows `H = ⌊N/M³⌋`, of length between `N^{4/5}` and `N`; Green–Tao Möbius orthogonality [1, Proposition 2.1] controls centered, totally equidistributed progressions, and total equidistribution controls `θ`. Equation (14) makes the errors uniform before start-averaging. Hypotheses: `hGTF,hGTM,hK`.
### Lemma 4 — degree-two short-interval input
Fix `Z.d ≤ 2` and `B > 0`, `0 < ϵ < 1/2`, `τ > 0`. For integer `N^ϵ ≤ H ≤ N^{1−ϵ}` and every `Ψ` with `‖Ψ‖_∞ ≤ 1`, `‖Ψ‖_Lip ≤ (log N)^B`,
`vol{u ∈ [N,2N] : ∃ adapted polynomial g, τH < ‖∑_{u<n≤u+H}μ(n)Ψ(g(n)Γ)‖} ≤ CN(log N)^{-2}`,
with `C` independent of `H,Ψ`. Lean uses `Finset.Ioc ⌊u⌋₊ ⌊u+H⌋₊`, exactly the integers `u < n ≤ u+H`, and the complex norm.
**Role and inputs.** Controls exceptional starts in the large-denominator case. From [3, Theorem 1.1(iv)] one extracts an inverse common-frequency implication (proofs of Theorems 4.2(ii),(iii), 4.8) and the major-arc estimate [3, Theorem 3.1(ii)] at that single frequency: these are `hInv,hMaj`. The proof replaces `μ` by `−Y₀^{-1}(1_𝒫 * μ)`, with `𝒫 = {p prime : N^κ < p ≤ N^{ϵ/10}}`, `Y₀ = ∑_{p∈𝒫}1/p`; prime-square variance permits the replacement, and a polylogarithmic inverse threshold contradicts the major-arc exceptional bound. Arbitrary source/target scaling and integer dilation between dyadic boxes correct the contagion scalings.
### Lemma 5 — controlled Fourier reduction (16)–(18)
For real-analytic entries and truncation `φ_K` at `|k| ≤ K`, let `Q ≤ 2K < Q′` be consecutive convergent denominators of `α`; finite continued fractions are included exactly when a successor exists. There are a trigonometric-polynomial `B_K : 𝕋 → G` and `C_K ∈ G` with
`φ_K(t)B_K(t+α) = B_K(t)C_K`  (16).
For `F̂_K(t,Γg) = F(t,ΓgB_K(t)^{-1})`, the supremum is unchanged and `‖F̂_K‖_Lip ≤ C(Q′)²‖F‖_Lip`. For every orbit and `m ≤ 3N`,
`|F(T_{α,φ}^m x) − F(T_{α,φ_K}^m x)| ≤ ‖F‖_Lip · CN²e^{-c₀K}`, whenever `CN²e^{-c₀K} ≤ δ₀`.
The exact identity is `F(T_{α,φ_K}^m(t,Γg)) = F̂_K(t+mα,ΓgB_K(t)C_K^m)`  (18); `C,c₀,δ₀ > 0` are independent of `K,α`. Lean allows every positive-definite Gram matrix `B`, hence every left-invariant metric.
**Role and inputs.** Supplies an exact polynomial nilsequence on `𝕋 × Y` for the small-`Q′` case. Best approximation and Fourier cohomological equations give (16); (15), (17), and analytic Fourier tails give transfer estimates. No literature hypothesis.
### Lemma 6 — one observable for rational-period orbits (19)
Let `0 ≤ P ≤ Q`, `Q ≥ 1`, and `φ` be `C¹`. There are `C > 0` and one observable `F_{P,Q}` on `Y × 𝕋²`, independent of the initial state, with
`‖F_{P,Q}‖_∞ ≤ ‖F‖_∞`, `‖F_{P,Q}‖_Lip ≤ CQ²‖F‖_Lip`,
and `F(T_{P/Q}^h(t,Γg)) = F_{P,Q}((Γg,0,t)(A_t^{1/Q},1/Q,0)^h)`  (19) for every `h ≥ 0`.
Here `A_t = ∏_{j=0}^{Q−1}φ(t+jP/Q)` has `j = 0` leftmost, `A_t^{1/Q}` is the unique `Q`-th root in `G`, and the right side equals `(ΓgA_t^{h/Q},h/Q,t)`.
**Role and inputs.** Encodes every initial point and frozen rational window as polynomial-orbit parameters of one observable. Continuous exponential/logarithmic interpolation constructs it; (15) and (17) control derivatives. Lean again allows every positive-definite `B` and uses `C¹`, not analytic, entries. No literature hypothesis.

## Assembly of the proof
1. By uniform approximation it suffices to consider a fixed Lipschitz `F` with `‖F‖_∞ ≤ 1`. Fix `0 < ε < 1/2`, choose `ρ` for Lemma 3 on both `𝕋 × Y` and `Y × 𝕋²`, set `0 < d₀ < min(ρ/4,1/4)`, `η = d₀/6`, and `K = ⌈C₀log N⌉` large enough that Lemma 5's orbit error is `O(N^{-3})` up to `3N`. Work on `(N,2N]`, with `α ∈ [0,1)`.
2. If `α` has reduced denominator at most `2K`, Lemma 6 gives a model of norm `O(K²) ≤ N^ρ`. Apply Lemma 3, then Lemma 2 on the original orbit.
3. Otherwise let `Q` be the last convergent denominator at most `2K`. If `Q′ ≤ N^{d₀}`, Lemma 5 gives an exact model of norm `O((Q′)²) ≤ N^ρ` and error `O(N^{-3})`; Lemma 3 and then Lemma 2 again give `C√ε+o(1)`.
4. If `Q′ > N^{d₀}`, use `P/Q` and `H = ⌊N^η⌋`. At each integer start keep the actual state but replace the next `H` steps by rational-base ones. Since `|α−P/Q| ≤ 1/(QQ′)`, (15) yields observable error `O(H³|α−P/Q|) = O(N^{-d₀/2})`  (20).
5. Now Lemma 6 gives one one-bounded observable of norm `O(Q²) = O((log N)²)` on `Y × 𝕋²`; initial points and translating elements are polynomial-orbit parameters. Lemma 4 with `B = 3`, `ϵ = η/2`, `τ = √ε` leaves `o(N)` bad integer starts. Window averaging gives at most `√ε+o(1)`; no union bound over rotation-dependent exceptional sets is needed.
6. All choices precede `N → ∞`; the uniform dyadic bound is `C√ε+o(1)`. Let `N → ∞`, then `ε ↓ 0`; dyadic decomposition, endpoint rounding, and Lipschitz approximation prove Theorem 1.
7. For Corollary 7, take `K = ⌈(C₀log N)^{1/β}⌉`. Fourier tails still cost `O(N^{-3})`, while `Q² = O((log N)^{2/β})`; use Lemma 4 with this power absorbed by its arbitrary `B`. Gevrey derivative bounds imply the Fourier decay.

## Dependency diagram
```text
[1] Davenport -> (7) --+                               |
[5] Weil -> (8) --------+-> (9),(10) -> Lemma 2 ------------+
[4] KMT -> (11) -> (12) --+                                |
[2] factorization -------+-> Lemma 3 + (13),(14) ------------+  (comparison with θ)
[1] Möbius/nilsequences -+                                |
[3] common-T inverse (hypothesis) ------------------------+
[3] major arcs -------------------------------------------+-> Lemma 4 ----+
Lemma 5 + (15),(17) -> small-Q′ case -------------------------------------+
Lemma 6 + (15),(17) -> rational/large-Q′ cases + (20) ---------------------+-> Theorem 1, Corollary 7
```

## References
- [1] B. Green and T. Tao, *The Möbius function is strongly orthogonal to nilsequences*, Ann. of Math. (2) **175** (2012), 541–566, arXiv:0807.1736v4: (1.1), Proposition 2.1, Section 2.
- [2] B. Green and T. Tao, *The quantitative behaviour of polynomial orbits on nilmanifolds*, Ann. of Math. (2) **175** (2012), 465–540, arXiv:0709.3562: especially Theorem 1.19.
- [3] K. Matomäki, M. Radziwiłł, X. Shao, T. Tao, and J. Teräväinen, *Higher uniformity of arithmetic functions in short intervals II. Almost all intervals*, Invent. Math. **244** (2026), 967–1091, doi:10.1007/s00222-026-01408-6, arXiv:2411.05770v2: Theorems 1.1(iv), 3.1(ii), 4.2(ii),(iii), 4.8.
- [4] O. Klurman, A. P. Mangerel, and J. Teräväinen, *Multiplicative functions in short arithmetic progressions*, Proc. Lond. Math. Soc. (3) **127** (2023), 366–446, arXiv:1909.12280v5: Corollary 1.6.
- [5] H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications **53**, 2004: Chapter 11 (quadratic Weil bounds).
