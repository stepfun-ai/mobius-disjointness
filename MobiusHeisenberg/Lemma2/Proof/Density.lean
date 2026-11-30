import MobiusHeisenberg.Defs
import MobiusHeisenberg.External
import MobiusHeisenberg.Lemma2.LipschitzApprox
import Mathlib
import MobiusHeisenberg.Heisenberg.QuotientMetric
import MobiusHeisenberg.Lemma2.Eq10

open scoped NNReal ENNReal Topology
open Set Filter

namespace MobiusHeisenberg.PeriodicModel.Removal

lemma min_add_one_le_add_min_one (a b : ℝ≥0∞) : min (a + b) 1 ≤ min a 1 + b := by
  rw [← min_add_add_right]
  exact min_le_min_left _ (le_add_of_nonneg_right bot_le)

/-- A bounded, one-Lipschitz real-valued separator on an extended metric space. -/
noncomputable def clamped_e_dist {X : Type*} [EMetricSpace X] (a x : X) : ℝ :=
  (min (edist a x) 1 : ℝ≥0∞).toReal

lemma lipschitz_with_clamped_e_dist {X : Type*} [EMetricSpace X] (a : X) :
    LipschitzWith 1 (fun x => (clamped_e_dist a x : ℂ)) := by
  intro x y
  by_cases hfin : edist x y = ⊤
  · simp [hfin]
  let dx : ℝ≥0∞ := min (edist a x) 1
  let dy : ℝ≥0∞ := min (edist a y) 1
  have hdx_ne : dx ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top)
  have hdy_ne : dy ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top)
  have hxy : dx ≤ dy + edist x y := by
    calc
      dx ≤ min (edist a y + edist y x) 1 :=
        min_le_min_right _ (edist_triangle _ _ _)
      _ = min (edist a y + edist x y) 1 := by rw [edist_comm y x]
      _ ≤ dy + edist x y := min_add_one_le_add_min_one _ _
  have hyx : dy ≤ dx + edist x y := by
    calc
      dy ≤ min (edist a x + edist x y) 1 :=
        min_le_min_right _ (edist_triangle _ _ _)
      _ ≤ dx + edist x y := min_add_one_le_add_min_one _ _
  have hxy' : dx.toReal ≤ dy.toReal + (edist x y).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hdy_ne, hfin⟩) hxy
    simpa [ENNReal.toReal_add hdy_ne hfin] using h
  have hyx' : dy.toReal ≤ dx.toReal + (edist x y).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hdx_ne, hfin⟩) hyx
    simpa [ENNReal.toReal_add hdx_ne hfin] using h
  have habs : |(dx.toReal : ℝ) - dy.toReal| ≤ (edist x y).toReal := by
    rcases le_total dx.toReal dy.toReal with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith
  change edist (clamped_e_dist a x : ℂ) (clamped_e_dist a y : ℂ) ≤ _
  rw [show (clamped_e_dist a x : ℂ) = (dx.toReal : ℂ) from rfl,
    show (clamped_e_dist a y : ℂ) = (dy.toReal : ℂ) from rfl]
  rw [edist_dist, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
    ← ENNReal.ofReal_toReal hfin]
  simpa [Real.norm_eq_abs] using ENNReal.ofReal_le_ofReal habs

lemma clamped_e_dist_self {X : Type*} [EMetricSpace X] (a : X) : clamped_e_dist a a = 0 := by
  simp [clamped_e_dist]

lemma clamped_e_dist_pos {X : Type*} [EMetricSpace X] {a x : X} (h : a ≠ x) :
    0 < clamped_e_dist a x := by
  apply ENNReal.toReal_pos
  · exact ne_of_gt (lt_min (edist_pos.mpr h) zero_lt_one)
  · exact ne_of_lt (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top)

/-- The Lipschitz continuous functions separate points, also on spaces with infinite extended
distances. -/
lemma lipschitz_star_subalgebra_separates_points {X : Type*} [EMetricSpace X] [CompactSpace X] :
    (MobiusHeisenberg.PeriodicModel.lipschitz_star_subalgebra X).SeparatesPoints := by
  intro x y hxy
  let f : C(X, ℂ) := ⟨fun z => (clamped_e_dist x z : ℂ),
    (lipschitz_with_clamped_e_dist x).continuous⟩
  have hf : f ∈ MobiusHeisenberg.PeriodicModel.lipschitz_star_subalgebra X :=
    ⟨1, lipschitz_with_clamped_e_dist x⟩
  refine ⟨(fun z => (clamped_e_dist x z : ℂ)), ⟨f, hf, rfl⟩, ?_⟩
  change (clamped_e_dist x x : ℂ) ≠ (clamped_e_dist x y : ℂ)
  rw [clamped_e_dist_self]
  exact_mod_cast (ne_of_gt (clamped_e_dist_pos hxy)).symm

/-- Continuous complex-valued functions on a compact extended metric space are uniform limits of
Lipschitz functions. -/
lemma is_uniform_limit_of_lipschitz_of_continuous {X : Type*} [EMetricSpace X] [CompactSpace X]
    (F : X → ℂ) (hF : Continuous F) : MobiusHeisenberg.PeriodicModel.is_uniform_limit_of_lipschitz F := by
  intro ε hε
  let f : C(X, ℂ) := ⟨F, hF⟩
  have hf : f ∈ (MobiusHeisenberg.PeriodicModel.lipschitz_star_subalgebra X).topologicalClosure := by
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
      lipschitz_star_subalgebra_separates_points]
    trivial
  have hfreq := mem_closure_iff_frequently.mp hf
  rw [Metric.nhds_basis_ball.frequently_iff] at hfreq
  obtain ⟨g, hg, hgf⟩ := hfreq ε hε
  rw [Metric.mem_ball, dist_eq_norm] at hg
  obtain ⟨K, hK⟩ := hgf
  refine ⟨fun x => g x, K, ‖g‖, hK, fun x => g.norm_coe_le_norm x, ?_⟩
  intro x
  have hx := (ContinuousMap.norm_lt_iff (g - f) hε).mp hg x
  have hx' : ‖g x - F x‖ < ε := by simpa [f] using hx
  simpa [norm_sub_rev] using hx'.le

end MobiusHeisenberg.PeriodicModel.Removal
