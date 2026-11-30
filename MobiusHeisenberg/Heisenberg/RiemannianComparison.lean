import MobiusHeisenberg.Defs
import MobiusHeisenberg.External
import MobiusHeisenberg.Heisenberg.Riemannian
import MobiusHeisenberg.Heisenberg.RiemannianComparison.RiemannianBounds
import MobiusHeisenberg.Heisenberg.RiemannianComparison.RiemannianUpper
import MobiusHeisenberg.Heisenberg.RiemannianComparison.RiemannianLower2


section

open scoped NNReal Topology

open Set Filter Matrix

namespace MobiusHeisenberg

namespace Heisenberg.Group

theorem exists_metric_bounds {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.PosDef) :
    ∃ κ M : ℝ, 0 < κ ∧ 0 < M ∧ MetricBounds B κ M := by
  exact MobiusHeisenberg.Heisenberg.Riemannian.exists_metric_bounds_aux hB

end Heisenberg.Group

end MobiusHeisenberg

namespace MobiusHeisenberg

namespace Heisenberg.Metric

open scoped MobiusHeisenberg.Heisenberg.Metric

variable {B : Matrix (Fin 3) (Fin 3) ℝ} {κ M : ℝ}

theorem dist_le_mul_dist_ty (hB : MobiusHeisenberg.Heisenberg.Group.MetricBounds B κ M) (p q : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold) :
    dist p q ≤ max 1 κ * circle_nilmanifold_distance B p q := by
  exact MobiusHeisenberg.Heisenberg.Riemannian.dist_le_mul_dist_ty_aux hB p q

theorem max_le_mul_dist_ytt (hB : MobiusHeisenberg.Heisenberg.Group.MetricBounds B κ M) (y y' : MobiusHeisenberg.Heisenberg.Nilmanifold)
    (s s' t t' : UnitAddCircle) :
    max (dist y y') (max (dist s s') (dist t t')) ≤
      max 1 κ * nilmanifold_circle_sq_distance B (y, s, t) (y', s', t') := by
  exact MobiusHeisenberg.Heisenberg.Riemannian.max_le_mul_dist_ytt_aux hB y y' s s' t t'

/-- A Lipschitz bound in the target product metric gives the stated bound in the sum of the two working distances. -/
theorem dist_le_sum_of_dist_ty (hB : MobiusHeisenberg.Heisenberg.Group.MetricBounds B κ M) {Z : Type*} [PseudoMetricSpace Z]
    {F : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → Z} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ p q, dist (F p) (F q) ≤ L * circle_nilmanifold_distance B p q)
    (t : UnitAddCircle) (y : MobiusHeisenberg.Heisenberg.Nilmanifold) (t' : UnitAddCircle) (y' : MobiusHeisenberg.Heisenberg.Nilmanifold) :
    dist (F (t, y)) (F (t', y')) ≤ L * max 1 M * (dist t t' + dist y y') := by
  exact MobiusHeisenberg.Heisenberg.Riemannian.dist_ty_le_sum_of_lipschitz hB hL h t y t' y'

/-- Converts the target-metric Lipschitz estimate to the maximum product metric, with the explicit factor `2 max(1,M)`. -/
theorem dist_le_of_dist_ty (hB : MobiusHeisenberg.Heisenberg.Group.MetricBounds B κ M) {Z : Type*} [PseudoMetricSpace Z]
    {F : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → Z} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ p q, dist (F p) (F q) ≤ L * circle_nilmanifold_distance B p q)
    (p q : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold) : dist (F p) (F q) ≤ 2 * (L * max 1 M) * dist p q := by
  rcases p with ⟨t, y⟩
  rcases q with ⟨t', y'⟩
  have hsum := dist_le_sum_of_dist_ty hB hL h t y t' y'
  have hC : 0 ≤ max 1 M := le_trans zero_le_one (le_max_left _ _)
  have hty : dist t t' + dist y y' ≤ 2 * dist (t, y) (t', y') := by
    change dist t t' + dist y y' ≤ 2 * max (dist t t') (dist y y')
    have h1 : dist t t' ≤ max (dist t t') (dist y y') := le_max_left _ _
    have h2 : dist y y' ≤ max (dist t t') (dist y y') := le_max_right _ _
    linarith
  calc
    dist (F (t, y)) (F (t', y')) ≤ L * max 1 M * (dist t t' + dist y y') := hsum
    _ ≤ (L * max 1 M) * (2 * dist (t, y) (t', y')) :=
      mul_le_mul_of_nonneg_left hty (mul_nonneg hL hC)
    _ = 2 * (L * max 1 M) * dist (t, y) (t', y') := by ring

end Heisenberg.Metric

end MobiusHeisenberg

end
