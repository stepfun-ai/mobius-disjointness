import MobiusHeisenberg.Defs
import MobiusHeisenberg.External

/-! The nine target statements, using the definitions in `MobiusHeisenberg/Defs.lean` and taking the required external inputs as hypotheses. `Solution.lean` proves the same statements. -/

open scoped ENNReal NNReal ArithmeticFunction.Moebius Manifold ContDiff
open Bundle

namespace MobiusHeisenberg

/-- **Theorem 1.** For real-analytic Heisenberg entries, the Möbius averages of every continuous observable tend uniformly to zero in the rotation and the initial point. -/
theorem theorem_1
    (hCop : Literature.SiegelWalfisz.coprime_moebius_character_bound) (hWeil : Literature.Weil.quadratic_character_bound)
    (hGTF : Nilsequence.GrowthComparison.factorization) (hGTM : Literature.GreenTao.moebius_orthogonality) (hK : Literature.KMT.hybrid_subpower)
    (hInv : ShortInterval.manuscript_common_frequency_inverse) (hMaj : ShortInterval.major_arc_estimate)
    (a b c : UnitAddCircle → ℝ)
    (ha : ∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ => a (s : UnitAddCircle)) t)
    (hb : ∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ => b (s : UnitAddCircle)) t)
    (hc : ∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ => c (s : UnitAddCircle)) t)
    (F : UnitAddCircle × Heisenberg.Nilmanifold → ℂ) (hF : Continuous F) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (α : ℝ) (x : UnitAddCircle × Heisenberg.Nilmanifold),
      ‖(1 / (N : ℂ)) * ∑ m ∈ Finset.Icc 1 N,
        ((μ m : ℤ) : ℂ) * F ((Heisenberg.Skew.skew_product (Heisenberg.Cocycle.of_components a b c) α)^[m] x)‖ ≤ ε := by
  sorry

/-- **Lemma 2.** Periodic models in `Θ(N,q)` have vanishing correlation with a continuous observable along a family of iterates with at most polynomial Lipschitz growth. -/
theorem lemma_2
    (hCop : Literature.SiegelWalfisz.coprime_moebius_character_bound) (hWeil : Literature.Weil.quadratic_character_bound)
    {m : ℕ} {X : Type*} [EMetricSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 m) x)]
    [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (fun x : X ↦ TangentSpace (𝓡 m) x)]
    [IsRiemannianManifold (𝓡 m) X] [CompactSpace X]
    {ι : Type*} (S : ι → X → X) (s : ℝ) (hs : 0 < s) (C : ℝ≥0)
    (hS : ∀ (α : ι) (j : ℕ), LipschitzWith (C * (1 + (j : ℝ≥0)) ^ s) (S α)^[j])
    (F : X → ℂ) (hF : Continuous F) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
      ∀ θ ∈ PeriodicModel.theta_class N q, ∀ (α : ι) (z : X),
        ‖(1 / (N : ℂ)) * ∑ n ∈ Finset.Ioc N (2 * N), (θ n : ℂ) * F ((S α)^[n] z)‖ ≤ ε := by
  sorry

/-- **Lemma 2** for the Heisenberg skew products; (2) supplies the required quadratic Lipschitz growth for continuously differentiable entries. -/
theorem lemma_2_heisenberg
    (hCop : Literature.SiegelWalfisz.coprime_moebius_character_bound) (hWeil : Literature.Weil.quadratic_character_bound)
    (a b c : UnitAddCircle → ℝ)
    (ha : ContDiff ℝ 1 (fun s : ℝ => a (s : UnitAddCircle)))
    (hb : ContDiff ℝ 1 (fun s : ℝ => b (s : UnitAddCircle)))
    (hc : ContDiff ℝ 1 (fun s : ℝ => c (s : UnitAddCircle)))
    (F : UnitAddCircle × Heisenberg.Nilmanifold → ℂ) (hF : Continuous F) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
      ∀ θ ∈ PeriodicModel.theta_class N q, ∀ (α : ℝ) (x : UnitAddCircle × Heisenberg.Nilmanifold),
        ‖(1 / (N : ℂ)) * ∑ n ∈ Finset.Ioc N (2 * N),
          (θ n : ℂ) * F ((Heisenberg.Skew.skew_product (Heisenberg.Cocycle.of_components a b c) α)^[n] x)‖ ≤ ε := by
  sorry

/-- **Lemma 3.** On a fixed filtered nilmanifold, comparison with a periodic model holds uniformly for observables of polynomially growing Lipschitz norm and for all adapted polynomial orbits. -/
theorem lemma_3
    (hGTF : Nilsequence.GrowthComparison.factorization) (hGTM : Literature.GreenTao.moebius_orthogonality) (hK : Literature.KMT.hybrid_subpower)
    (Z : Nilmanifold.Filtered) :
    ∃ CZ : ℝ, ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ ρ : ℝ, 0 < ρ ∧ ∃ err : ℕ → ℝ,
      Filter.Tendsto err Filter.atTop (nhds 0) ∧
      ∀ N : ℕ, 1 ≤ N → ∀ Ψ : Z.group ⧸ Z.lattice_group → ℂ, (∀ p, ‖Ψ p‖ ≤ 1) →
        Heisenberg.lip_norm_le Z.quotient_distance Ψ ((N : ℝ) ^ ρ) → ∀ g : ℤ → Z.group, Z.IsPolynomial g →
          ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) ∧ ∃ θ ∈ PeriodicModel.theta_class N q,
            ‖(1 / (N : ℂ)) * ∑ n ∈ Finset.Ioc N (2 * N),
                (((μ n : ℤ) : ℂ) - (θ n : ℂ)) * Ψ ((g (n : ℤ) : Z.group) : Z.group ⧸ Z.lattice_group)‖
              ≤ CZ * Real.sqrt ε + err N := by
  sorry

/-- **Lemma 4.** In degree at most two, the real starts in `[N,2N]` with a large short-interval Möbius correlation have measure `O(N (log N)⁻²)`, uniformly in the interval length and the observable. -/
theorem lemma_4
    (hInv : ShortInterval.manuscript_common_frequency_inverse) (hMaj : ShortInterval.major_arc_estimate)
    (Z : Nilmanifold.Filtered) (hZ : Z.d ≤ 2) (B ϵ τ : ℝ) (hB : 0 < B)
    (hϵ : 0 < ϵ) (hϵ' : ϵ < 1 / 2) (hτ : 0 < τ) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ H : ℕ, (N : ℝ) ^ ϵ ≤ H → (H : ℝ) ≤ (N : ℝ) ^ (1 - ϵ) →
      ∀ Ψ : Z.group ⧸ Z.lattice_group → ℂ, (∀ p, ‖Ψ p‖ ≤ 1) → Heisenberg.lip_norm_le Z.quotient_distance Ψ ((Real.log N) ^ B) →
        MeasureTheory.volume {u : ℝ | u ∈ Set.Icc (N : ℝ) (2 * N) ∧
            ∃ g : ℤ → Z.group, Z.IsPolynomial g ∧
              τ * H < ‖∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊u + H⌋₊,
                ((μ n : ℤ) : ℂ) * Ψ ((g (n : ℤ) : Z.group) : Z.group ⧸ Z.lattice_group)‖}
          ≤ ENNReal.ofReal (C * N * (Real.log N) ^ (-2 : ℝ)) := by
  sorry

/-- **Lemma 5.** A Fourier truncation of an analytic cocycle satisfies (16) between successive convergent denominators; the transferred observable grows by at most a quadratic factor in the next denominator, and orbit values change by an exponentially small error. -/

theorem lemma_5 (a b c : UnitAddCircle → ℝ)
    (ha : ∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ => a (s : UnitAddCircle)) t)
    (hb : ∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ => b (s : UnitAddCircle)) t)
    (hc : ∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ => c (s : UnitAddCircle)) t)
    (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : B.PosDef) :
    ∃ C c₀ δ₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ 0 < δ₀ ∧
      (∀ (K : ℕ) (α : ℝ) (j : ℕ),
        (GenContFract.of α).dens j ≤ 2 * (K : ℝ) → 2 * (K : ℝ) < (GenContFract.of α).dens (j + 1) →
        ∃ (BK : UnitAddCircle → Heisenberg.Group) (CK : Heisenberg.Group),
          Heisenberg.Fourier.IsTrigonometricPolynomial (fun t => (BK t).x) ∧ Heisenberg.Fourier.IsTrigonometricPolynomial (fun t => (BK t).y) ∧
          Heisenberg.Fourier.IsTrigonometricPolynomial (fun t => (BK t).z) ∧
          (∀ t : UnitAddCircle,
            Heisenberg.Cocycle.of_components (Heisenberg.Fourier.truncation K a) (Heisenberg.Fourier.truncation K b) (Heisenberg.Fourier.truncation K c) t *
              BK (t + (α : UnitAddCircle)) = BK t * CK) ∧
          ∀ F : UnitAddCircle × Heisenberg.Nilmanifold → ℂ,
            (∀ M : ℝ, (∀ p, ‖F p‖ ≤ M) → ∀ p : UnitAddCircle × Heisenberg.Nilmanifold,
              ‖F (p.1, p.2.rmul (BK p.1)⁻¹)‖ ≤ M) ∧
            (∀ L : ℝ, Heisenberg.lip_norm_le (Heisenberg.Metric.circle_nilmanifold_distance B) F L →
              Heisenberg.lip_norm_le (Heisenberg.Metric.circle_nilmanifold_distance B)
                (fun p : UnitAddCircle × Heisenberg.Nilmanifold => F (p.1, p.2.rmul (BK p.1)⁻¹))
                (C * (GenContFract.of α).dens (j + 1) ^ 2 * L))) ∧
      (∀ (K N : ℕ), C * (N : ℝ) ^ 2 * Real.exp (-c₀ * K) ≤ δ₀ →
        ∀ (F : UnitAddCircle × Heisenberg.Nilmanifold → ℂ) (L : ℝ), Heisenberg.lip_norm_le (Heisenberg.Metric.circle_nilmanifold_distance B) F L →
        ∀ (α : ℝ) (x : UnitAddCircle × Heisenberg.Nilmanifold) (m : ℕ), m ≤ 3 * N →
          ‖F ((Heisenberg.Skew.skew_product (Heisenberg.Cocycle.of_components a b c) α)^[m] x) -
              F ((Heisenberg.Skew.skew_product (Heisenberg.Cocycle.of_components (Heisenberg.Fourier.truncation K a) (Heisenberg.Fourier.truncation K b) (Heisenberg.Fourier.truncation K c)) α)^[m] x)‖
            ≤ L * (C * (N : ℝ) ^ 2 * Real.exp (-c₀ * K))) := by
  sorry

/-- **Lemma 6.** A continuously differentiable rational-period cocycle admits one observable on `Y × 𝕋²` representing all its orbits; its sup norm is preserved and its Lipschitz norm grows at most quadratically in the period. -/

theorem lemma_6 (a b c : UnitAddCircle → ℝ)
    (ha : ContDiff ℝ 1 (fun s : ℝ => a (s : UnitAddCircle)))
    (hb : ContDiff ℝ 1 (fun s : ℝ => b (s : UnitAddCircle)))
    (hc : ContDiff ℝ 1 (fun s : ℝ => c (s : UnitAddCircle)))
    (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : B.PosDef) :
    ∃ C : ℝ, 0 < C ∧ ∀ P Q : ℕ, P ≤ Q → 1 ≤ Q → ∀ F : UnitAddCircle × Heisenberg.Nilmanifold → ℂ,
      ∃ FPQ : Heisenberg.Nilmanifold × UnitAddCircle × UnitAddCircle → ℂ,
        (∀ M : ℝ, (∀ p, ‖F p‖ ≤ M) → ∀ p, ‖FPQ p‖ ≤ M) ∧
        (∀ L : ℝ, Heisenberg.lip_norm_le (Heisenberg.Metric.circle_nilmanifold_distance B) F L → Heisenberg.lip_norm_le (Heisenberg.Metric.nilmanifold_circle_sq_distance B) FPQ (C * (Q : ℝ) ^ 2 * L)) ∧
        ∀ (t : UnitAddCircle) (g R : Heisenberg.Group),
          R ^ Q = ((List.range Q).map fun j : ℕ =>
            Heisenberg.Cocycle.of_components a b c (t + (((j : ℝ) * P / Q : ℝ) : UnitAddCircle))).prod →
          ∀ h : ℕ, F ((Heisenberg.Skew.skew_product (Heisenberg.Cocycle.of_components a b c) ((P : ℝ) / Q))^[h] (t, Heisenberg.Nilmanifold.mk g)) =
            FPQ (Heisenberg.Nilmanifold.mk (g * R ^ h), (((h : ℝ) / Q : ℝ) : UnitAddCircle), t) := by
  sorry

/-- **Corollary 7.** Theorem 1 applies when the continuous entries have Fourier coefficients decaying like `exp(-c |k|^β)` for some `c, β > 0`. -/
theorem corollary_7
    (hCop : Literature.SiegelWalfisz.coprime_moebius_character_bound) (hWeil : Literature.Weil.quadratic_character_bound)
    (hGTF : Nilsequence.GrowthComparison.factorization) (hGTM : Literature.GreenTao.moebius_orthogonality) (hK : Literature.KMT.hybrid_subpower)
    (hInv : ShortInterval.manuscript_common_frequency_inverse) (hMaj : ShortInterval.major_arc_estimate)
    (a b c : UnitAddCircle → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (β c₀ C₀ : ℝ) (hβ : 0 < β) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hdecay : ∀ k : ℤ,
      ‖fourierCoeff (fun t => (a t : ℂ)) k‖ + ‖fourierCoeff (fun t => (b t : ℂ)) k‖ +
        ‖fourierCoeff (fun t => (c t : ℂ)) k‖ ≤ C₀ * Real.exp (-c₀ * |(k : ℝ)| ^ β))
    (F : UnitAddCircle × Heisenberg.Nilmanifold → ℂ) (hF : Continuous F) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (α : ℝ) (x : UnitAddCircle × Heisenberg.Nilmanifold),
      ‖(1 / (N : ℂ)) * ∑ m ∈ Finset.Icc 1 N,
        ((μ m : ℤ) : ℂ) * F ((Heisenberg.Skew.skew_product (Heisenberg.Cocycle.of_components a b c) α)^[m] x)‖ ≤ ε := by
  sorry

/-- **Corollary 7, Gevrey form.** The same uniform conclusion holds when all coordinate derivatives satisfy a fixed Gevrey bound of positive order. -/
theorem corollary_7_gevrey
    (hCop : Literature.SiegelWalfisz.coprime_moebius_character_bound) (hWeil : Literature.Weil.quadratic_character_bound)
    (hGTF : Nilsequence.GrowthComparison.factorization) (hGTM : Literature.GreenTao.moebius_orthogonality) (hK : Literature.KMT.hybrid_subpower)
    (hInv : ShortInterval.manuscript_common_frequency_inverse) (hMaj : ShortInterval.major_arc_estimate)
    (a b c : UnitAddCircle → ℝ) (σ C₀ R : ℝ) (hσ : 0 < σ)
    (ha : ContDiff ℝ ∞ (fun s : ℝ => a (s : UnitAddCircle)))
    (hb : ContDiff ℝ ∞ (fun s : ℝ => b (s : UnitAddCircle)))
    (hc : ContDiff ℝ ∞ (fun s : ℝ => c (s : UnitAddCircle)))
    (ha' : ∀ (n : ℕ) (t : ℝ),
      |iteratedDeriv n (fun s : ℝ => a (s : UnitAddCircle)) t| ≤ C₀ * R ^ n * (n.factorial : ℝ) ^ σ)
    (hb' : ∀ (n : ℕ) (t : ℝ),
      |iteratedDeriv n (fun s : ℝ => b (s : UnitAddCircle)) t| ≤ C₀ * R ^ n * (n.factorial : ℝ) ^ σ)
    (hc' : ∀ (n : ℕ) (t : ℝ),
      |iteratedDeriv n (fun s : ℝ => c (s : UnitAddCircle)) t| ≤ C₀ * R ^ n * (n.factorial : ℝ) ^ σ)
    (F : UnitAddCircle × Heisenberg.Nilmanifold → ℂ) (hF : Continuous F) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (α : ℝ) (x : UnitAddCircle × Heisenberg.Nilmanifold),
      ‖(1 / (N : ℂ)) * ∑ m ∈ Finset.Icc 1 N,
        ((μ m : ℤ) : ℂ) * F ((Heisenberg.Skew.skew_product (Heisenberg.Cocycle.of_components a b c) α)^[m] x)‖ ≤ ε := by
  sorry

end MobiusHeisenberg
