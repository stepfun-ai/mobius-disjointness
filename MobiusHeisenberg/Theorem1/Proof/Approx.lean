import Mathlib
import MobiusHeisenberg.Heisenberg.Algebra
import MobiusHeisenberg.Theorem1.LipschitzApprox
import MobiusHeisenberg.Heisenberg.QuotientMetric
import MobiusHeisenberg.Heisenberg.TopologyAndChains
import MobiusHeisenberg.Lemma6.Proof

open scoped NNReal

namespace MobiusHeisenberg.Heisenberg.Skew.Assembly

lemma lipschitz_star_subalgebra_separates {X : Type*} [MetricSpace X] [CompactSpace X] :
    (MobiusHeisenberg.Heisenberg.LipschitzApproximation.lipschitz_star_subalgebra X ℂ).SeparatesPoints := by
  intro x y hxy
  let f : C(X, ℂ) := ⟨fun z => (dist z x : ℂ), by fun_prop⟩
  have hlip : LipschitzWith (1 : ℝ≥0) (fun z => (dist z x : ℂ)) := by
    have hd : LipschitzWith (1 : ℝ≥0) (fun z : X => dist z x) :=
      LipschitzWith.dist_left x
    have ho : LipschitzWith (1 : ℝ≥0) (fun r : ℝ => (r : ℂ)) := by
      apply LipschitzWith.of_dist_le_mul
      intro r s
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
      simp [Real.norm_eq_abs, Real.dist_eq]
    simpa [Function.comp_def] using ho.comp hd
  refine ⟨f, ⟨f, ?_, rfl⟩, ?_⟩
  · apply (MobiusHeisenberg.Heisenberg.LipschitzApproximation.mem_lipschitz_star_subalgebra).mpr
    exact ⟨1, hlip⟩
  · change (dist x x : ℂ) ≠ (dist y x : ℂ)
    simpa only [dist_self, Complex.ofReal_zero] using
      (show (dist y x : ℂ) ≠ 0 by
        exact_mod_cast (ne_of_gt (dist_pos.mpr hxy.symm))).symm

lemma exists_lipschitz_approx {X : Type*} [MetricSpace X] [CompactSpace X]
    (F : X → ℂ) (hF : Continuous F) (ε : ℝ) (hε : 0 < ε) :
    ∃ (G : X → ℂ) (K : ℝ≥0), Continuous G ∧ LipschitzWith K G ∧
      ∀ x, ‖G x - F x‖ < ε := by
  let A := MobiusHeisenberg.Heisenberg.LipschitzApproximation.lipschitz_star_subalgebra X ℂ
  have hclose : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A
      lipschitz_star_subalgebra_separates
  let Fcm : C(X, ℂ) := ⟨F, hF⟩
  have hmem : Fcm ∈ A.topologicalClosure := by rw [hclose]; trivial
  obtain ⟨g, hgA, hg⟩ := (Metric.mem_closure_iff.mp hmem) ε hε
  rw [dist_eq_norm] at hg
  obtain ⟨K, hK⟩ := (MobiusHeisenberg.Heisenberg.LipschitzApproximation.mem_lipschitz_star_subalgebra).mp hgA
  refine ⟨fun x => g x, K, g.continuous, hK, ?_⟩
  intro x
  have hpoint := (ContinuousMap.norm_lt_iff (Fcm - g) hε).mp hg x
  change ‖F x - g x‖ < ε at hpoint
  rw [norm_sub_rev]
  simpa only [ContinuousMap.sub_apply, ContinuousMap.coe_mk] using hpoint

open scoped MobiusHeisenberg.Heisenberg.Metric

lemma metric_action_rmul : MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.MetricAction MobiusHeisenberg.Heisenberg.Nilmanifold.rmul 1 1 where
  cN_nonneg := zero_le_one
  cR_nonneg := zero_le_one
  act_one := by intro y; exact MobiusHeisenberg.Heisenberg.Nilmanifold.rmul_one y
  act_mul := by intro y g h; exact MobiusHeisenberg.Heisenberg.Nilmanifold.rmul_rmul y g h
  dist_act_le := by
    intro y b
    simpa [MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.group_norm] using MobiusHeisenberg.Heisenberg.Metric.dist_rmul_self_le y b
  dist_act_act_le := by
    intro y y' b
    simpa using MobiusHeisenberg.Heisenberg.Metric.dist_rmul_le y y' b

end MobiusHeisenberg.Heisenberg.Skew.Assembly
