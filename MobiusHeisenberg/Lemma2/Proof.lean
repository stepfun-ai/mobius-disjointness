import MobiusHeisenberg.Defs
import MobiusHeisenberg.External
import MobiusHeisenberg.Lemma2.Assembly
import MobiusHeisenberg.Heisenberg.QuotientMetric
import MobiusHeisenberg.Lemma2.Eq10
import MobiusHeisenberg.Lemma2.LipschitzApprox
import Mathlib
import MobiusHeisenberg.Lemma2.CoveringNumber.Proof
import MobiusHeisenberg.Lemma2.Eq7
import MobiusHeisenberg.Heisenberg.ProductEstimates
import MobiusHeisenberg.Lemma2.Eq8
import MobiusHeisenberg.External.SiegelWalfisz
import MobiusHeisenberg.Lemma2.Proof.Riemannian
import MobiusHeisenberg.Lemma2.Proof.HeisCover

/-! Lemma 2 for compact Riemannian families and for Heisenberg skew products, using estimates (6)–(10). -/


section

open scoped NNReal ENNReal ArithmeticFunction.Moebius Manifold ContDiff

open Bundle

namespace MobiusHeisenberg.PeriodicModel.Removal

/-- Lemma 2 on a compact Riemannian manifold, using the Siegel–Walfisz and Weil inputs through (7) and (8). -/
theorem general_of_coprime_moebius_character_bound [Fact MobiusHeisenberg.Literature.SiegelWalfisz.coprime_moebius_character_bound] [Fact MobiusHeisenberg.Literature.Weil.quadratic_character_bound]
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
      ∀ θ ∈ MobiusHeisenberg.PeriodicModel.theta_class N q, ∀ (α : ι) (z : X),
        ‖(1 / (N : ℂ)) * ∑ n ∈ Finset.Ioc N (2 * N), (θ n : ℂ) * F ((S α)^[n] z)‖ ≤ ε := by
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
      (fun x : X ↦ TangentSpace (𝓡 m) x) := by
    rcases (inferInstance : IsContMDiffRiemannianBundle (𝓡 m) ∞
      (EuclideanSpace ℝ (Fin m)) (fun x : X ↦ TangentSpace (𝓡 m) x)).exists_contMDiff with
      ⟨g, hg, hinner⟩
    exact ⟨g, hg.continuous, hinner⟩
  obtain ⟨CX, hCX, hX⟩ :=
    exists_has_poly_cover_riemannian (𝓡 m) (X := X)
  exact continuous_correlation_of_s_wmu
    MobiusHeisenberg.PeriodicModel.CharacterMoment.shifted_real_character_bound hCX (Nat.cast_nonneg _) hX hs.le
    (show MobiusHeisenberg.PeriodicModel.poly_lip S C s from hS) F hF

/-- Lemma 2 for continuously differentiable Heisenberg cocycles, with dimension four and growth exponent two supplied by (2). -/
theorem heisenberg_of_coprime_moebius_character_bound [Fact MobiusHeisenberg.Literature.SiegelWalfisz.coprime_moebius_character_bound] [Fact MobiusHeisenberg.Literature.Weil.quadratic_character_bound] (a b c : UnitAddCircle → ℝ)
    (ha : ContDiff ℝ 1 (fun s : ℝ => a (s : UnitAddCircle)))
    (hb : ContDiff ℝ 1 (fun s : ℝ => b (s : UnitAddCircle)))
    (hc : ContDiff ℝ 1 (fun s : ℝ => c (s : UnitAddCircle)))
    (F : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → ℂ) (hF : Continuous F) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
      ∀ θ ∈ MobiusHeisenberg.PeriodicModel.theta_class N q, ∀ (α : ℝ) (x : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold),
        ‖(1 / (N : ℂ)) * ∑ n ∈ Finset.Ioc N (2 * N),
          (θ n : ℂ) * F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[n] x)‖ ≤ ε := by
  open scoped MobiusHeisenberg.Heisenberg.Metric in
  obtain ⟨K, hK⟩ :=
    MobiusHeisenberg.Heisenberg.Skew.ProductEstimates.iterate_lipschitz_with a b c ha hb hc
  exact continuous_correlation_of_s_wmu
    MobiusHeisenberg.PeriodicModel.CharacterMoment.shifted_real_character_bound (by norm_num) (by norm_num)
    has_poly_cover_heis (by norm_num)
    (show MobiusHeisenberg.PeriodicModel.poly_lip (fun α : ℝ => MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α) K 2 from hK)
    F hF

end MobiusHeisenberg.PeriodicModel.Removal

end
