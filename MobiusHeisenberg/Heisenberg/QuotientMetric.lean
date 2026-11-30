import MobiusHeisenberg.Defs
import MobiusHeisenberg.External
import MobiusHeisenberg.Heisenberg.Metric
import MobiusHeisenberg.Heisenberg.MetricSpace
import MobiusHeisenberg.Heisenberg.QuotientMetric.HeisMetricAux


section

open scoped NNReal

namespace MobiusHeisenberg

namespace Heisenberg.Group

lemma qdist_le_nrm (g h : Group) : qdist g h ≤ nrm (g⁻¹ * h) := by
  exact MobiusHeisenberg.Heisenberg.Nilmanifold.Metric.qdist_le_nrm g h

end Heisenberg.Group

namespace Heisenberg.Nilmanifold

lemma ndist_rmul_rmul_le (y y' : MobiusHeisenberg.Heisenberg.Nilmanifold) (b c : MobiusHeisenberg.Heisenberg.Group) :
    ndist (y.rmul b) (y'.rmul c) ≤ (1 + ‖b.x‖₊ + ‖b.y‖₊) * ndist y y' + MobiusHeisenberg.Heisenberg.Group.nrm (b⁻¹ * c) := by
  simpa [Metric.right_factor] using
    Metric.ndist_rmul_rmul y y' b c

/-- A right-step Lipschitz bound on a lattice-invariant function descends to the quotient. -/
lemma dist_le_mul_ndist_mk {Z : Type*} [PseudoMetricSpace Z] {K : ℝ≥0} (F : MobiusHeisenberg.Heisenberg.Group → Z)
    (hF : ∀ (γ : MobiusHeisenberg.Heisenberg.lattice) g, F ((γ : MobiusHeisenberg.Heisenberg.Group) * g) = F g)
    (h : ∀ g b, dist (F g) (F (g * b)) ≤ K * MobiusHeisenberg.Heisenberg.Group.nrm b) (g g' : MobiusHeisenberg.Heisenberg.Group) :
    dist (F g) (F g') ≤ K * ndist (mk g) (mk g') := by
  rw [ndist_mk]
  exact Metric.dist_le_mul_qdist_of_right_step F hF h g g'

end Heisenberg.Nilmanifold

end MobiusHeisenberg

end

section

open scoped NNReal

namespace MobiusHeisenberg

namespace Heisenberg.Metric

lemma dist_rmul_self_le (y : MobiusHeisenberg.Heisenberg.Nilmanifold) (b : MobiusHeisenberg.Heisenberg.Group) :
    dist y (y.rmul b) ≤ |b.x| + |b.y| + |b.z| := by
  induction y using MobiusHeisenberg.Heisenberg.Nilmanifold.ind_mk with
  | h g =>
    change (MobiusHeisenberg.Heisenberg.Nilmanifold.ndist (MobiusHeisenberg.Heisenberg.Nilmanifold.mk g) (MobiusHeisenberg.Heisenberg.Nilmanifold.mk (g * b)) : ℝ) ≤
      |b.x| + |b.y| + |b.z|
    have hh : MobiusHeisenberg.Heisenberg.Nilmanifold.ndist (MobiusHeisenberg.Heisenberg.Nilmanifold.mk g) (MobiusHeisenberg.Heisenberg.Nilmanifold.mk (g * b)) ≤ MobiusHeisenberg.Heisenberg.Group.nrm b := by
      rw [MobiusHeisenberg.Heisenberg.Nilmanifold.ndist_mk]
      rw [MobiusHeisenberg.Heisenberg.Group.qdist_comm]
      exact MobiusHeisenberg.Heisenberg.Nilmanifold.Metric.qdist_rmul_self g b
    have hh' : (MobiusHeisenberg.Heisenberg.Nilmanifold.ndist (MobiusHeisenberg.Heisenberg.Nilmanifold.mk g) (MobiusHeisenberg.Heisenberg.Nilmanifold.mk (g * b)) : ℝ) ≤
        (MobiusHeisenberg.Heisenberg.Group.nrm b : ℝ) :=
      NNReal.coe_le_coe.mpr hh
    rwa [MobiusHeisenberg.Heisenberg.Group.coe_nrm] at hh'

lemma dist_rmul_le (y y' : MobiusHeisenberg.Heisenberg.Nilmanifold) (b : MobiusHeisenberg.Heisenberg.Group) :
    dist (y.rmul b) (y'.rmul b) ≤ (1 + |b.x| + |b.y|) * dist y y' := by
  have h := MobiusHeisenberg.Heisenberg.Nilmanifold.ndist_rmul_rmul_le y y' b b
  simp only [inv_mul_cancel, MobiusHeisenberg.Heisenberg.Group.nrm_one, add_zero] at h
  simp only [dist_heis_nil]
  exact_mod_cast h

end Heisenberg.Metric

end MobiusHeisenberg

end
