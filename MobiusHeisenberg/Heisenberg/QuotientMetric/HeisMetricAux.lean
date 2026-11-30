import MobiusHeisenberg.Heisenberg.MetricSpace

open scoped NNReal

namespace MobiusHeisenberg.Heisenberg.Nilmanifold.Metric

open MobiusHeisenberg.Heisenberg.Group MobiusHeisenberg.Heisenberg.Nilmanifold MobiusHeisenberg.Heisenberg.Metric

/-- The Lipschitz constant for right translation. -/
def right_factor (b : MobiusHeisenberg.Heisenberg.Group) : ℝ≥0 := 1 + ‖b.x‖₊ + ‖b.y‖₊

@[simp] lemma coe_right_factor (b : MobiusHeisenberg.Heisenberg.Group) :
    (right_factor b : ℝ) = 1 + |b.x| + |b.y| := by
  simp [right_factor]

private lemma conj_mul_x (a b : MobiusHeisenberg.Heisenberg.Group) : (b⁻¹ * a * b).x = a.x := by
  simp

private lemma conj_mul_y (a b : MobiusHeisenberg.Heisenberg.Group) : (b⁻¹ * a * b).y = a.y := by
  simp

private lemma conj_mul_z (a b : MobiusHeisenberg.Heisenberg.Group) :
    (b⁻¹ * a * b).z = a.z + b.y * a.x - b.x * a.y := by
  simp
  ring

/-- Right conjugation has only a horizontal central shear. -/
lemma nrm_conj_mul_right (a b : MobiusHeisenberg.Heisenberg.Group) : MobiusHeisenberg.Heisenberg.Group.nrm (b⁻¹ * a * b) ≤ right_factor b * MobiusHeisenberg.Heisenberg.Group.nrm a := by
  rw [← NNReal.coe_le_coe]
  simp only [MobiusHeisenberg.Heisenberg.Group.coe_nrm, NNReal.coe_mul, coe_right_factor]
  rw [conj_mul_x, conj_mul_y, conj_mul_z]
  have htri : |a.z + b.y * a.x - b.x * a.y| ≤
      |a.z| + |b.y| * |a.x| + |b.x| * |a.y| := by
    calc
      |a.z + b.y * a.x - b.x * a.y|
          ≤ |a.z + b.y * a.x| + |b.x * a.y| := abs_sub _ _
      _ ≤ (|a.z| + |b.y * a.x|) + |b.x * a.y| :=
        add_le_add_left (abs_add_le _ _) _
      _ = _ := by rw [abs_mul, abs_mul]
  have hbx : 0 ≤ |b.x| := abs_nonneg _
  have hby : 0 ≤ |b.y| := abs_nonneg _
  have hax : 0 ≤ |a.x| := abs_nonneg _
  have hay : 0 ≤ |a.y| := abs_nonneg _
  have haz : 0 ≤ |a.z| := abs_nonneg _
  nlinarith

/-- The gauge is Lipschitz under right multiplication on both arguments. -/
lemma gauge_rmul (g h b : MobiusHeisenberg.Heisenberg.Group) :
    MobiusHeisenberg.Heisenberg.Group.gauge (g * b) (h * b) ≤ right_factor b * MobiusHeisenberg.Heisenberg.Group.gauge g h := by
  unfold MobiusHeisenberg.Heisenberg.Group.gauge
  rw [mul_min_of_nonneg _ _ (by positivity)]
  apply min_le_min
  · have heq : (g * b)⁻¹ * (h * b) = b⁻¹ * (g⁻¹ * h) * b := by
      simp only [mul_inv_rev, mul_assoc]
    rw [heq]
    exact nrm_conj_mul_right _ _
  · have heq : (h * b)⁻¹ * (g * b) = b⁻¹ * (h⁻¹ * g) * b := by
      simp only [mul_inv_rev, mul_assoc]
    rw [heq]
    exact nrm_conj_mul_right _ _

/-- Right multiplication is Lipschitz for the chain metric. -/
lemma cdist_rmul (g h b : MobiusHeisenberg.Heisenberg.Group) :
    MobiusHeisenberg.Heisenberg.Group.cdist (g * b) (h * b) ≤ right_factor b * MobiusHeisenberg.Heisenberg.Group.cdist g h := by
  change MobiusHeisenberg.Heisenberg.Chain.cdist MobiusHeisenberg.Heisenberg.Group.gauge (g * b) (h * b) ≤ right_factor b * MobiusHeisenberg.Heisenberg.Chain.cdist MobiusHeisenberg.Heisenberg.Group.gauge g h
  exact MobiusHeisenberg.Heisenberg.Chain.cdist_map_le (d := MobiusHeisenberg.Heisenberg.Group.gauge) (d' := MobiusHeisenberg.Heisenberg.Group.gauge) (fun x : MobiusHeisenberg.Heisenberg.Group ↦ x * b)
    (fun x y ↦ gauge_rmul x y b) g h

/-- Right multiplication is Lipschitz for the quotient distance. -/
lemma qdist_rmul (g h b : MobiusHeisenberg.Heisenberg.Group) :
    MobiusHeisenberg.Heisenberg.Group.qdist (g * b) (h * b) ≤ right_factor b * MobiusHeisenberg.Heisenberg.Group.qdist g h := by
  change (⨅ γ : MobiusHeisenberg.Heisenberg.lattice, MobiusHeisenberg.Heisenberg.Group.cdist ((γ : MobiusHeisenberg.Heisenberg.Group) * (g * b)) (h * b)) ≤
    right_factor b * ⨅ γ : MobiusHeisenberg.Heisenberg.lattice, MobiusHeisenberg.Heisenberg.Group.cdist ((γ : MobiusHeisenberg.Heisenberg.Group) * g) h
  apply NNReal.le_mul_iInf
  intro γ
  calc
    (⨅ δ : MobiusHeisenberg.Heisenberg.lattice, MobiusHeisenberg.Heisenberg.Group.cdist ((δ : MobiusHeisenberg.Heisenberg.Group) * (g * b)) (h * b))
        ≤ MobiusHeisenberg.Heisenberg.Group.cdist ((γ : MobiusHeisenberg.Heisenberg.Group) * (g * b)) (h * b) :=
      MobiusHeisenberg.Heisenberg.Chain.qdist_le_cdist_smul MobiusHeisenberg.Heisenberg.Group.gauge γ (g * b) (h * b)
    _ = MobiusHeisenberg.Heisenberg.Group.cdist (((γ : MobiusHeisenberg.Heisenberg.Group) * g) * b) (h * b) := by rw [mul_assoc]
    _ ≤ right_factor b * MobiusHeisenberg.Heisenberg.Group.cdist ((γ : MobiusHeisenberg.Heisenberg.Group) * g) h := cdist_rmul _ _ _

/-- The quotient distance is bounded by the norm of the relative group element. -/
lemma qdist_le_nrm (g h : MobiusHeisenberg.Heisenberg.Group) : MobiusHeisenberg.Heisenberg.Group.qdist g h ≤ MobiusHeisenberg.Heisenberg.Group.nrm (g⁻¹ * h) :=
  (MobiusHeisenberg.Heisenberg.Group.qdist_le_cdist g h).trans (MobiusHeisenberg.Heisenberg.Group.cdist_le_nrm g h)

/-- Moving the right translation on the right from `b` to `c` costs at most `‖b⁻¹c‖`. -/
lemma qdist_rmul_sub (g b c : MobiusHeisenberg.Heisenberg.Group) :
    MobiusHeisenberg.Heisenberg.Group.qdist (g * b) (g * c) ≤ MobiusHeisenberg.Heisenberg.Group.nrm (b⁻¹ * c) := by
  calc
    MobiusHeisenberg.Heisenberg.Group.qdist (g * b) (g * c) ≤ MobiusHeisenberg.Heisenberg.Group.nrm ((g * b)⁻¹ * (g * c)) := qdist_le_nrm _ _
    _ = MobiusHeisenberg.Heisenberg.Group.nrm (b⁻¹ * c) := by simp [mul_assoc]

/-- A return after one right step is bounded by the step's norm. -/
lemma qdist_rmul_self (g b : MobiusHeisenberg.Heisenberg.Group) : MobiusHeisenberg.Heisenberg.Group.qdist (g * b) g ≤ MobiusHeisenberg.Heisenberg.Group.nrm b := by
  calc
    MobiusHeisenberg.Heisenberg.Group.qdist (g * b) g = MobiusHeisenberg.Heisenberg.Group.qdist g (g * b) := MobiusHeisenberg.Heisenberg.Group.qdist_comm _ _
    _ ≤ MobiusHeisenberg.Heisenberg.Group.nrm (g⁻¹ * (g * b)) := qdist_le_nrm _ _
    _ = MobiusHeisenberg.Heisenberg.Group.nrm b := by simp

/-- Simultaneously moving the base points and their right translations. -/
lemma ndist_rmul_rmul (y y' : MobiusHeisenberg.Heisenberg.Nilmanifold) (b c : MobiusHeisenberg.Heisenberg.Group) :
    MobiusHeisenberg.Heisenberg.Nilmanifold.ndist (y.rmul b) (y'.rmul c) ≤
      right_factor b * MobiusHeisenberg.Heisenberg.Nilmanifold.ndist y y' + MobiusHeisenberg.Heisenberg.Group.nrm (b⁻¹ * c) := by
  induction y using MobiusHeisenberg.Heisenberg.Nilmanifold.ind_mk with
  | h g =>
    induction y' using MobiusHeisenberg.Heisenberg.Nilmanifold.ind_mk with
    | h g' =>
      change MobiusHeisenberg.Heisenberg.Nilmanifold.ndist (MobiusHeisenberg.Heisenberg.Nilmanifold.mk (g * b)) (MobiusHeisenberg.Heisenberg.Nilmanifold.mk (g' * c)) ≤
        right_factor b * MobiusHeisenberg.Heisenberg.Nilmanifold.ndist (MobiusHeisenberg.Heisenberg.Nilmanifold.mk g) (MobiusHeisenberg.Heisenberg.Nilmanifold.mk g') + MobiusHeisenberg.Heisenberg.Group.nrm (b⁻¹ * c)
      calc
        MobiusHeisenberg.Heisenberg.Nilmanifold.ndist (MobiusHeisenberg.Heisenberg.Nilmanifold.mk (g * b)) (MobiusHeisenberg.Heisenberg.Nilmanifold.mk (g' * c)) = MobiusHeisenberg.Heisenberg.Group.qdist (g * b) (g' * c) := MobiusHeisenberg.Heisenberg.Nilmanifold.ndist_mk _ _
        _ ≤ MobiusHeisenberg.Heisenberg.Group.qdist (g * b) (g' * b) + MobiusHeisenberg.Heisenberg.Group.qdist (g' * b) (g' * c) :=
          MobiusHeisenberg.Heisenberg.Group.qdist_triangle _ _ _
        _ ≤ right_factor b * MobiusHeisenberg.Heisenberg.Group.qdist g g' + MobiusHeisenberg.Heisenberg.Group.nrm (b⁻¹ * c) :=
          add_le_add (qdist_rmul _ _ _) (qdist_rmul_sub _ _ _)
        _ = right_factor b * MobiusHeisenberg.Heisenberg.Nilmanifold.ndist (MobiusHeisenberg.Heisenberg.Nilmanifold.mk g) (MobiusHeisenberg.Heisenberg.Nilmanifold.mk g') + MobiusHeisenberg.Heisenberg.Group.nrm (b⁻¹ * c) := by
          rw [MobiusHeisenberg.Heisenberg.Nilmanifold.ndist_mk]

/-- Real-valued right-step bounds are Lipschitz for the chain distance. -/
lemma dist_le_mul_cdist_of_right_step {Z : Type*} [PseudoMetricSpace Z] {K : ℝ≥0}
    (F : MobiusHeisenberg.Heisenberg.Group → Z)
    (h : ∀ g b, dist (F g) (F (g * b)) ≤ (K : ℝ) * MobiusHeisenberg.Heisenberg.Group.nrm b) (g g' : MobiusHeisenberg.Heisenberg.Group) :
    dist (F g) (F g') ≤ (K : ℝ) * MobiusHeisenberg.Heisenberg.Group.cdist g g' := by
  let D : MobiusHeisenberg.Heisenberg.Group → MobiusHeisenberg.Heisenberg.Group → ℝ≥0 := fun x y ↦ (dist (F x) (F y)).toNNReal
  have htri : ∀ x y z, D x z ≤ D x y + D y z := by
    intro x y z
    dsimp [D]
    rw [← Real.toNNReal_add (dist_nonneg : 0 ≤ dist (F x) (F y))
      (dist_nonneg : 0 ≤ dist (F y) (F z))]
    exact Real.toNNReal_le_toNNReal (dist_triangle (F x) (F y) (F z))
  have hgauge : ∀ x y, D x y ≤ K * MobiusHeisenberg.Heisenberg.Group.gauge x y := by
    intro x y
    rw [← NNReal.coe_le_coe]
    simp only [D, Real.coe_toNNReal _ (dist_nonneg), NNReal.coe_mul, MobiusHeisenberg.Heisenberg.Group.coe_gauge]
    rw [mul_min_of_nonneg _ _ (NNReal.coe_nonneg K)]
    apply le_min
    · simpa using h x (x⁻¹ * y)
    · calc
        dist (F x) (F y) = dist (F y) (F x) := dist_comm _ _
        _ ≤ (K : ℝ) * MobiusHeisenberg.Heisenberg.Group.nrm (y⁻¹ * x) := by simpa using h y (y⁻¹ * x)
  have hD : D g g' ≤ K * MobiusHeisenberg.Heisenberg.Group.cdist g g' := MobiusHeisenberg.Heisenberg.Chain.le_mul_cdist htri hgauge g g'
  have hD' : (D g g' : ℝ) ≤ ((K * MobiusHeisenberg.Heisenberg.Group.cdist g g' : ℝ≥0) : ℝ) :=
    NNReal.coe_le_coe.mpr hD
  simpa [D, Real.coe_toNNReal _ (dist_nonneg), NNReal.coe_mul] using hD'

/-- The quotient form of the right-step Lipschitz estimate. -/
lemma dist_le_mul_qdist_of_right_step {Z : Type*} [PseudoMetricSpace Z] {K : ℝ≥0}
    (F : MobiusHeisenberg.Heisenberg.Group → Z)
    (hF : ∀ (γ : MobiusHeisenberg.Heisenberg.lattice) g, F ((γ : MobiusHeisenberg.Heisenberg.Group) * g) = F g)
    (h : ∀ g b, dist (F g) (F (g * b)) ≤ (K : ℝ) * MobiusHeisenberg.Heisenberg.Group.nrm b) (g g' : MobiusHeisenberg.Heisenberg.Group) :
    dist (F g) (F g') ≤ (K : ℝ) * MobiusHeisenberg.Heisenberg.Group.qdist g g' := by
  have hcdist := dist_le_mul_cdist_of_right_step F h
  have hq : (dist (F g) (F g')).toNNReal ≤ K * MobiusHeisenberg.Heisenberg.Group.qdist g g' := by
    change (dist (F g) (F g')).toNNReal ≤ K *
      ⨅ γ : MobiusHeisenberg.Heisenberg.lattice, MobiusHeisenberg.Heisenberg.Group.cdist ((γ : MobiusHeisenberg.Heisenberg.Group) * g) g'
    apply NNReal.le_mul_iInf
    intro γ
    have hh := hcdist ((γ : MobiusHeisenberg.Heisenberg.Group) * g) g'
    rw [hF γ g] at hh
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ (dist_nonneg), NNReal.coe_mul]
    exact hh
  have hq' : ((dist (F g) (F g')).toNNReal : ℝ) ≤ ((K * MobiusHeisenberg.Heisenberg.Group.qdist g g' : ℝ≥0) : ℝ) :=
    NNReal.coe_le_coe.mpr hq
  simpa [Real.coe_toNNReal _ (dist_nonneg), NNReal.coe_mul] using hq'

end MobiusHeisenberg.Heisenberg.Nilmanifold.Metric
