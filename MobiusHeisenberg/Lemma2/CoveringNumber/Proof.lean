import MobiusHeisenberg.Defs
import MobiusHeisenberg.External
import Mathlib
import MobiusHeisenberg.Lemma2.CoveringNumber.Proof.RiemannianNet


section

open Bundle Set Manifold Filter Metric Module

open scoped ENNReal ContDiff Topology NNReal

noncomputable section

namespace MobiusHeisenberg.PeriodicModel.Net

/-- A compact Riemannian `m`-manifold has `δ`-nets of cardinality `O(δ^{-m})`, with a uniform constant. -/
theorem exists_net_card_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [PseudoEMetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
    [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompactSpace M] :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∃ s : Finset M,
      (s.card : ℝ) ≤ C * (1 + 1 / δ) ^ finrank ℝ E ∧
      ∀ x : M, ∃ y ∈ s, edist x y ≤ ENNReal.ofReal δ := by
  exact exists_net_card_le_aux I M

end MobiusHeisenberg.PeriodicModel.Net

end

end
