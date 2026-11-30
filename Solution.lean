import MobiusHeisenberg.Defs
import MobiusHeisenberg.External
import MobiusHeisenberg.Lemma2.Proof
import MobiusHeisenberg.Lemma3.Proof
import MobiusHeisenberg.Eq12.Proof
import MobiusHeisenberg.Lemma4.Proof
import MobiusHeisenberg.Heisenberg.MetricTransfer
import MobiusHeisenberg.Theorem1.Bridge.OnModelSpaces
import MobiusHeisenberg.Theorem1.GevreyProof

/-! Proofs of the nine target statements, with the same documentation as `Challenge.lean`. -/

open scoped ENNReal NNReal ArithmeticFunction.Moebius Manifold ContDiff
open Bundle

namespace MobiusHeisenberg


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
  have : Fact Literature.SiegelWalfisz.coprime_moebius_character_bound := ⟨hCop⟩
  have : Fact Literature.Weil.quadratic_character_bound := ⟨hWeil⟩
  exact PeriodicModel.Removal.general_of_coprime_moebius_character_bound (m := m) S s hs C hS F hF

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
  have : Fact Literature.SiegelWalfisz.coprime_moebius_character_bound := ⟨hCop⟩
  have : Fact Literature.Weil.quadratic_character_bound := ⟨hWeil⟩
  exact PeriodicModel.Removal.heisenberg_of_coprime_moebius_character_bound a b c ha hb hc F hF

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
  obtain ⟨C₀, hC₀, hfac⟩ := hGTF Z
  exact Nilsequence.GrowthComparison.periodic_model_of_factorization Z hfac
    (hGTM Z.d Z.D C₀ hC₀) (ModelComparison.periodic_weight_equidistribution_bound Z.d Z.D C₀)
    (fun ε hε hε1 => ModelComparison.windowed_average_of_hybrid_theorem hK hε hε1)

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
  exact Nilsequence.ShortInterval.degree_two_measure_bound_of_inverse_and_major_arc Z
    (fun ϵ κ hϵ hϵ' hκ hκ' => hInv Z hZ ϵ κ hϵ hϵ' hκ hκ')
    (fun ϵ κ hϵ hϵ' hκ hκ' => hMaj ϵ κ hϵ (by linarith) hκ hκ')
    B ϵ τ hB hϵ hϵ' hτ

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
  exact Heisenberg.MetricTransfer.reduction_with_transfer a b c ha hb hc B hB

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
  exact Heisenberg.MetricTransfer.observable a b c ha hb hc B hB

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
  have hL2 : Heisenberg.Skew.lemma2_heis := lemma_2_heisenberg hCop hWeil
  have h3 : Nilmanifold.HeisenbergModel.lemma3_statement Nilmanifold.HeisenbergModel.model_z :=
    lemma_3 hGTF hGTM hK Nilmanifold.HeisenbergModel.model_z
  have h4 : ∀ B ϵ τ : ℝ, 0 < B → 0 < ϵ → ϵ < 1 / 2 → 0 < τ →
      Nilmanifold.HeisenbergModel.lemma4_statement Nilmanifold.HeisenbergModel.model_z B ϵ τ := by
    intro B ϵ τ hB hϵ hϵ' hτ
    exact lemma_4 hInv hMaj Nilmanifold.HeisenbergModel.model_z Nilmanifold.HeisenbergModel.model_z_d_le_two B ϵ τ hB hϵ hϵ' hτ
  exact Nilmanifold.HeisenbergModel.theorem_1_of_statements hL2 h3 h4 a b c ha hb hc F hF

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
  have hL2 : Heisenberg.Skew.lemma2_heis := lemma_2_heisenberg hCop hWeil
  have h3 : Nilmanifold.HeisenbergModel.lemma3_statement Nilmanifold.HeisenbergModel.model_z :=
    lemma_3 hGTF hGTM hK Nilmanifold.HeisenbergModel.model_z
  have h4 : ∀ B ϵ τ : ℝ, 0 < B → 0 < ϵ → ϵ < 1 / 2 → 0 < τ →
      Nilmanifold.HeisenbergModel.lemma4_statement Nilmanifold.HeisenbergModel.model_z B ϵ τ := by
    intro B ϵ τ hB hϵ hϵ' hτ
    exact lemma_4 hInv hMaj Nilmanifold.HeisenbergModel.model_z Nilmanifold.HeisenbergModel.model_z_d_le_two B ϵ τ hB hϵ hϵ' hτ
  exact Nilmanifold.HeisenbergModel.corollary_7_of_statements hL2 h3 h4 a b c ha hb hc β c₀ C₀ hβ hc₀ hdecay F hF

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
  exact Heisenberg.Skew.uniform_moebius_orthogonality_of_gevrey_of_fourier_decay
    (fun a b c ha hb hc β c₀ C₀ hβ hc₀ hC₀ hdecay F hF =>
      corollary_7 hCop hWeil hGTF hGTM hK hInv hMaj a b c ha hb hc β c₀ C₀ hβ hc₀ hC₀
        hdecay F hF)
    a b c σ C₀ R hσ ha hb hc ha' hb' hc' F hF

end MobiusHeisenberg
