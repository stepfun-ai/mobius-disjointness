import MobiusHeisenberg.Lemma2.Proof.Continuous

open Bundle Set Module
open scoped NNReal ENNReal Manifold ContDiff Topology

namespace MobiusHeisenberg.PeriodicModel.Removal

lemma exists_has_poly_cover_riemannian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (I : ModelWithCorners ℝ E E)
    {X : Type*} [PseudoEMetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    [IsManifold I ∞ X]
    [IsContinuousRiemannianBundle E (fun x : X ↦ TangentSpace I x)]
    [IsRiemannianManifold I X] [CompactSpace X] :
    ∃ C : ℝ, 0 ≤ C ∧
      MobiusHeisenberg.PeriodicModel.has_poly_cover X C (Module.finrank ℝ E : ℝ) := by
  obtain ⟨C, hC, hnet⟩ := MobiusHeisenberg.PeriodicModel.Net.exists_net_card_le I X
  refine ⟨C * 2 ^ (Module.finrank ℝ E), by positivity, ?_⟩
  intro δ hδ hδ1
  obtain ⟨T, hcard, hcover⟩ := hnet δ hδ
  refine ⟨T, ?_, hcover⟩
  have hbase : 1 + 1 / δ ≤ 2 / δ := by
    have h : (1 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by simpa using hδ1)
    calc
      1 + 1 / δ ≤ 1 / δ + 1 / δ := add_le_add h le_rfl
      _ = 2 / δ := by ring
  have hpow := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ 1 + 1 / δ) hbase
    (Nat.cast_nonneg (Module.finrank ℝ E))
  calc
    (T.card : ℝ) ≤ C * (1 + 1 / δ) ^ Module.finrank ℝ E := hcard
    _ ≤ C * (2 / δ) ^ (Module.finrank ℝ E : ℝ) := by
      simpa only [Real.rpow_natCast] using mul_le_mul_of_nonneg_left hpow hC.le
    _ = (C * 2 ^ (Module.finrank ℝ E)) * δ ^ (-(Module.finrank ℝ E : ℝ)) := by
      rw [Real.div_rpow (by norm_num) hδ.le, Real.rpow_neg hδ.le, Real.rpow_natCast]
      ring

end MobiusHeisenberg.PeriodicModel.Removal
