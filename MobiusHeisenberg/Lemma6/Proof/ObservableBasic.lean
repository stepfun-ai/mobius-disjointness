import MobiusHeisenberg.Lemma6.Main

namespace MobiusHeisenberg.Heisenberg.RationalPeriod.Construction

open MobiusHeisenberg
open MobiusHeisenberg.Heisenberg.RationalPeriod.Construction

lemma metric_action_dist_act_le_nrm_inv_mul_aux {Y : Type*} [PseudoMetricSpace Y]
    {act : Y → MobiusHeisenberg.Heisenberg.Group → Y} {cN cR : ℝ} (hY : MetricAction act cN cR) (y : Y) (a a' : MobiusHeisenberg.Heisenberg.Group) :
    dist (act y a) (act y a') ≤ cN * group_norm (a⁻¹ * a') := by
  have h := hY.dist_act_le (act y a) (a⁻¹ * a')
  simpa only [hY.act_mul, ← mul_assoc, mul_inv_cancel, one_mul] using h

lemma exists_rep_dist_aux (x y : UnitAddCircle) :
    ∃ a b : ℝ, (a : UnitAddCircle) = x ∧ (b : UnitAddCircle) = y ∧ |a - b| = dist x y := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  refine ⟨a - (round (a - b) : ℝ), b, ?_, rfl, ?_⟩
  · simp
  · rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]
    rw [show a - (round (a - b) : ℝ) - b = (a - b) - (round (a - b) : ℝ) by ring]

lemma Nilmanifold.rmul_one_aux (y : MobiusHeisenberg.Heisenberg.Nilmanifold) : y.rmul 1 = y := by
  induction y using Quotient.inductionOn with
  | h g =>
      unfold MobiusHeisenberg.Heisenberg.Nilmanifold.rmul
      rw [Quotient.map'_mk]
      congr 1
      exact mul_one g

lemma Nilmanifold.rmul_mul_aux (y : MobiusHeisenberg.Heisenberg.Nilmanifold) (g h : MobiusHeisenberg.Heisenberg.Group) : (y.rmul g).rmul h = y.rmul (g * h) := by
  induction y using Quotient.inductionOn with
  | h g =>
      unfold MobiusHeisenberg.Heisenberg.Nilmanifold.rmul
      rw [Quotient.map'_mk, Quotient.map'_mk]
      congr 1
      simp [mul_assoc]

lemma circle_nat_smul_coe (n : ℕ) (α : ℝ) :
    n • (α : UnitAddCircle) = (((n : ℝ) * α : ℝ) : UnitAddCircle) := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]

lemma skew_iterate_aux (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (α : ℝ) (t : ℝ) (y : MobiusHeisenberg.Heisenberg.Nilmanifold) (h : ℕ) :
    (MobiusHeisenberg.Heisenberg.Skew.skew_product φ α)^[h] ((t : UnitAddCircle), y) =
      ((t : UnitAddCircle) + h • (α : UnitAddCircle), y.rmul (lifted_product (lift φ) α h t)) := by
  induction h with
  | zero => simp [Nilmanifold.rmul_one_aux]
  | succ h ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [MobiusHeisenberg.Heisenberg.Skew.skew_product, lifted_product_succ, lift]
      rw [Nilmanifold.rmul_mul_aux]
      congr 1
      · rw [circle_nat_smul_coe, circle_nat_smul_coe]
        push_cast
        rw [show (α : UnitAddCircle) = (((1 : ℝ) * α : ℝ) : UnitAddCircle) by norm_num, add_assoc]
        apply congrArg (fun z : UnitAddCircle => (t : UnitAddCircle) + z)
        rw [← AddCircle.coe_add]
        congr 1
        ring
      · rw [circle_nat_smul_coe]
        congr 2

lemma lifted_product_lift_eq_prod_aux (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (α : ℝ) (m : ℕ) (t : ℝ) :
    lifted_product (lift φ) α m t =
      ((List.range m).map fun j : ℕ => φ ((t : UnitAddCircle) + j • (α : UnitAddCircle))).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [lifted_product_succ, ih, List.range_succ, List.map_append, List.prod_append]
      simp only [List.map_singleton, List.prod_singleton, lift]
      rw [circle_nat_smul_coe]
      congr 2

lemma a_eq_prod_aux (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (P Q : ℕ) (t : ℝ) :
    period_product φ P Q t = ((List.range Q).map fun j : ℕ =>
      φ ((t : UnitAddCircle) + j • (((P : ℝ) / Q : ℝ) : UnitAddCircle))).prod := by
  exact lifted_product_lift_eq_prod_aux φ ((P : ℝ) / Q) Q t

end MobiusHeisenberg.Heisenberg.RationalPeriod.Construction
