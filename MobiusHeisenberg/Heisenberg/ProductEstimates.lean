import MobiusHeisenberg.Defs
import MobiusHeisenberg.External
import MobiusHeisenberg.Heisenberg.SkewEstimates
import MobiusHeisenberg.Heisenberg.QuotientMetric
import MobiusHeisenberg.Heisenberg.Algebra
import MobiusHeisenberg.Lemma6.Proof
import MobiusHeisenberg.Heisenberg.ProductEstimates.Auxiliary


section

namespace MobiusHeisenberg

namespace Heisenberg.Skew.ProductEstimates

open MobiusHeisenberg.Heisenberg.RationalPeriod

section GSkew

variable {Y : Type*}

variable [PseudoMetricSpace Y] {act : Y → MobiusHeisenberg.Heisenberg.Group → Y} {cN cR : ℝ} {φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group} {M : ℝ}

/-- Equation (20): changing the base step by `|α-α'|` changes an `h`-step orbit by at most a constant times `h³|α-α'|`. -/
theorem dist_iterate_base_le (hY : MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.MetricAction act cN cR) (hφ : MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.HorizontalBoundedLipschitz (MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.lift φ) M M M M)
    (hM : 1 ≤ M) (α α' : ℝ) (h : ℕ) (p : UnitAddCircle × Y) :
    dist ((generalized_skew_product act φ α)^[h] p) ((generalized_skew_product act φ α')^[h] p) ≤
      (1 + 5 * cN * M ^ 2) * h ^ 3 * |α - α'| := by
  by_cases hh0 : h = 0
  · subst h
    simp
  · have hh : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr hh0
    have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have hh2 : (h : ℝ) ≤ (h : ℝ) ^ 2 := by nlinarith
    have hh3 : (h : ℝ) ≤ (h : ℝ) ^ 3 :=
      hh2.trans (by simpa [pow_succ] using
        mul_le_mul_of_nonneg_left hh1 (sq_nonneg (h : ℝ)))
    rcases p with ⟨x, y⟩
    induction x using QuotientAddGroup.induction_on with
    | H t =>
        let D : ℝ := |α - α'|
        let P := MobiusHeisenberg.Heisenberg.Group.cocycle_product φ α h (t : UnitAddCircle)
        let P' := MobiusHeisenberg.Heisenberg.Group.cocycle_product φ α' h (t : UnitAddCircle)
        have hrel : (MobiusHeisenberg.Heisenberg.Group.nrm (P⁻¹ * P') : ℝ) ≤ 5 * M ^ 2 * (h : ℝ) ^ 3 * D := by
          by_cases hq : (h : ℝ) * D ≤ 2
          · exact rel_cocycle_prod_nrm_le_of_mul_dist_le_two hφ hM α α' h t hh hq
          · exact rel_cocycle_prod_nrm_le_of_two_lt_mul_dist hφ hM α α' h t hh
              (lt_of_not_ge hq)
        have hbase : dist ((t : UnitAddCircle) + h • (α : UnitAddCircle))
            ((t : UnitAddCircle) + h • (α' : UnitAddCircle)) ≤ (h : ℝ) ^ 3 * D := by
          rw [dist_add_left]
          exact (dist_nsmul_coe_le h α α').trans
            (mul_le_mul_of_nonneg_right hh3 (abs_nonneg _))
        have hfiber : dist (act y P) (act y P') ≤ cN * (5 * M ^ 2 * (h : ℝ) ^ 3 * D) := by
          calc
            dist (act y P) (act y P') ≤ cN * (MobiusHeisenberg.Heisenberg.Group.nrm (P⁻¹ * P') : ℝ) :=
              MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.MetricAction.dist_act_le_norm_inv_mul hY y P P'
            _ ≤ cN * (5 * M ^ 2 * (h : ℝ) ^ 3 * D) :=
              mul_le_mul_of_nonneg_left hrel hY.cN_nonneg
        rw [gskew_iterate hY, gskew_iterate hY, Prod.dist_eq]
        have hd : 0 ≤ (h : ℝ) ^ 3 * D := by positivity
        have hc : 0 ≤ cN * (5 * M ^ 2 * (h : ℝ) ^ 3 * D) := by
          exact mul_nonneg hY.cN_nonneg (by positivity)
        dsimp [D]
        exact max_le (by nlinarith) (by nlinarith)

end GSkew

end Heisenberg.Skew.ProductEstimates

end MobiusHeisenberg

end

section

open scoped NNReal MobiusHeisenberg.Heisenberg.Metric

namespace MobiusHeisenberg

namespace Heisenberg.Skew.ProductEstimates

/-- The quotient chain metric satisfies `MetricAction` with both constants equal to one. -/
theorem right_translation_metric_action : MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.MetricAction MobiusHeisenberg.Heisenberg.Nilmanifold.rmul 1 1 := by
  refine ⟨by norm_num, by norm_num, MobiusHeisenberg.Heisenberg.Nilmanifold.rmul_one, MobiusHeisenberg.Heisenberg.Nilmanifold.rmul_rmul, ?_, ?_⟩
  · intro y b
    simpa [MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.group_norm, Real.norm_eq_abs] using MobiusHeisenberg.Heisenberg.Metric.dist_rmul_self_le y b
  · intro y y' b
    simpa [Real.norm_eq_abs] using MobiusHeisenberg.Heisenberg.Metric.dist_rmul_le y y' b

/-- Equation (2): iterates of a `C¹` Heisenberg skew product have Lipschitz constant `O((1+j)²)`, uniformly in the rotation. -/
theorem iterate_lipschitz_with (a b c : UnitAddCircle → ℝ)
    (ha : ContDiff ℝ 1 (fun t : ℝ => a t)) (hb : ContDiff ℝ 1 (fun t : ℝ => b t))
    (hc : ContDiff ℝ 1 (fun t : ℝ => c t)) :
    ∃ K : ℝ≥0, ∀ (α : ℝ) (j : ℕ),
      LipschitzWith (K * (1 + (j : ℝ≥0)) ^ (2 : ℝ)) (MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[j] := by
  obtain ⟨M, hM, hφ⟩ := MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.exists_bounded_lipschitz_cocycle a b c ha hb hc
  let φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group := MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c
  change ∃ K : ℝ≥0, ∀ (α : ℝ) (j : ℕ),
    LipschitzWith (K * (1 + (j : ℝ≥0)) ^ (2 : ℝ)) (MobiusHeisenberg.Heisenberg.Skew.skew_product φ α)^[j]
  let C : ℝ := 1 + 5 * M + 2 * M ^ 2
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  let K : ℝ≥0 := ⟨C, hC0⟩
  refine ⟨K, ?_⟩
  intro α j
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rcases p with ⟨x, y⟩
  rcases q with ⟨x', y'⟩
  obtain ⟨t, t', ht, ht', hdist⟩ := MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.representatives_realizing_distance x x'
  subst x
  subst x'
  have hM0 : 0 ≤ M := by linarith
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  let P := MobiusHeisenberg.Heisenberg.Group.cocycle_product φ α j (t : UnitAddCircle)
  let P' := MobiusHeisenberg.Heisenberg.Group.cocycle_product φ α j (t' : UnitAddCircle)
  have hφ' : MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.HorizontalBoundedLipschitz (MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.lift φ) M M M M := hφ
  have hP : MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.HorizontalBoundedLipschitz (fun s : ℝ => MobiusHeisenberg.Heisenberg.Group.cocycle_product φ α j (s : UnitAddCircle))
      ((j : ℝ) * M) ((j : ℝ) * M) ((j : ℝ) * M + (j : ℝ) ^ 2 * M ^ 2)
      ((j : ℝ) * M + (j : ℝ) ^ 2 * M ^ 2) := by
    simpa only [lifted_product_eq_cocycle_prod] using MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.HorizontalBoundedLipschitz.cprod hφ' α j
  have hA : 1 + |P.x| + |P.y| ≤ 1 + 2 * (j : ℝ) * M := by
    have hx := hP.bdx t
    have hy := hP.bdy t
    change |P.x| ≤ (j : ℝ) * M at hx
    change |P.y| ≤ (j : ℝ) * M at hy
    nlinarith [abs_nonneg P.x, abs_nonneg P.y]
  have hinc : (MobiusHeisenberg.Heisenberg.Group.nrm (P⁻¹ * P') : ℝ) ≤
      (3 * (j : ℝ) * M + 2 * (j : ℝ) ^ 2 * M ^ 2) *
        dist (t : UnitAddCircle) (t' : UnitAddCircle) := by
    calc
      (MobiusHeisenberg.Heisenberg.Group.nrm (P⁻¹ * P') : ℝ) ≤
          (2 * ((j : ℝ) * M) + ((j : ℝ) * M + (j : ℝ) ^ 2 * M ^ 2) +
            ((j : ℝ) * M) * ((j : ℝ) * M)) * |t - t'| := MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.HorizontalBoundedLipschitz.left_trivialized_increment_le hP t t'
      _ = (3 * (j : ℝ) * M + 2 * (j : ℝ) ^ 2 * M ^ 2) * |t - t'| := by ring
      _ = (3 * (j : ℝ) * M + 2 * (j : ℝ) ^ 2 * M ^ 2) *
          dist (t : UnitAddCircle) (t' : UnitAddCircle) := by rw [hdist]
  have hnd := MobiusHeisenberg.Heisenberg.Nilmanifold.ndist_rmul_rmul_le y y' P P'
  have hf0 : dist (y.rmul P) (y'.rmul P') ≤
      (1 + |P.x| + |P.y|) * dist y y' + (MobiusHeisenberg.Heisenberg.Group.nrm (P⁻¹ * P') : ℝ) := by
    exact_mod_cast hnd
  have hfiber : dist (y.rmul P) (y'.rmul P') ≤
      (1 + 5 * (j : ℝ) * M + 2 * (j : ℝ) ^ 2 * M ^ 2) *
        max (dist (t : UnitAddCircle) (t' : UnitAddCircle)) (dist y y') := by
    calc
      dist (y.rmul P) (y'.rmul P') ≤
          (1 + |P.x| + |P.y|) * dist y y' + (MobiusHeisenberg.Heisenberg.Group.nrm (P⁻¹ * P') : ℝ) := hf0
      _ ≤ (1 + 2 * (j : ℝ) * M) * dist y y' +
          (3 * (j : ℝ) * M + 2 * (j : ℝ) ^ 2 * M ^ 2) *
            dist (t : UnitAddCircle) (t' : UnitAddCircle) :=
        add_le_add (mul_le_mul_of_nonneg_right hA dist_nonneg) hinc
      _ ≤ (1 + 2 * (j : ℝ) * M) *
            max (dist (t : UnitAddCircle) (t' : UnitAddCircle)) (dist y y') +
          (3 * (j : ℝ) * M + 2 * (j : ℝ) ^ 2 * M ^ 2) *
            max (dist (t : UnitAddCircle) (t' : UnitAddCircle)) (dist y y') :=
        add_le_add
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
      _ = (1 + 5 * (j : ℝ) * M + 2 * (j : ℝ) ^ 2 * M ^ 2) *
          max (dist (t : UnitAddCircle) (t' : UnitAddCircle)) (dist y y') := by ring
  have hbase : dist ((t : UnitAddCircle) + j • (α : UnitAddCircle))
      ((t' : UnitAddCircle) + j • (α : UnitAddCircle)) =
        dist (t : UnitAddCircle) (t' : UnitAddCircle) := dist_add_right _ _ _
  have hpoly : 1 + 5 * (j : ℝ) * M + 2 * (j : ℝ) ^ 2 * M ^ 2 ≤
      C * (1 + (j : ℝ)) ^ 2 := by
    dsimp [C]
    nlinarith [mul_nonneg (show 0 ≤ 5 * M + 2 * M ^ 2 by positivity) (sq_nonneg (j : ℝ)),
      show 0 ≤ (j : ℝ) ^ 3 by positivity]
  have hcoeff : ((K * (1 + (j : ℝ≥0)) ^ (2 : ℝ) : ℝ≥0) : ℝ) =
      C * (1 + (j : ℝ)) ^ 2 := by
    rw [NNReal.coe_mul, NNReal.coe_rpow]
    change C * (1 + (j : ℝ)) ^ (2 : ℝ) = C * (1 + (j : ℝ)) ^ 2
    rw [Real.rpow_two]
  rw [MobiusHeisenberg.Heisenberg.Skew.iterate_eq_cocycle_product, MobiusHeisenberg.Heisenberg.Skew.iterate_eq_cocycle_product, Prod.dist_eq]
  have hmax0 : 0 ≤ max (dist (t : UnitAddCircle) (t' : UnitAddCircle)) (dist y y') :=
    dist_nonneg.trans (le_max_left _ _)
  have hCj1 : 1 ≤ 1 + 5 * (j : ℝ) * M + 2 * (j : ℝ) ^ 2 * M ^ 2 := by
    nlinarith [mul_nonneg hj0 hM0, mul_nonneg (sq_nonneg (j : ℝ)) (sq_nonneg M)]
  have hbase' : dist ((t : UnitAddCircle) + j • (α : UnitAddCircle))
      ((t' : UnitAddCircle) + j • (α : UnitAddCircle)) ≤
      (1 + 5 * (j : ℝ) * M + 2 * (j : ℝ) ^ 2 * M ^ 2) *
        max (dist (t : UnitAddCircle) (t' : UnitAddCircle)) (dist y y') := by
    rw [hbase]
    exact (le_max_left _ _).trans (by simpa using mul_le_mul_of_nonneg_right hCj1 hmax0)
  calc
    max (dist ((t : UnitAddCircle) + j • (α : UnitAddCircle))
        ((t' : UnitAddCircle) + j • (α : UnitAddCircle)))
        (dist (y.rmul P) (y'.rmul P')) ≤
      (1 + 5 * (j : ℝ) * M + 2 * (j : ℝ) ^ 2 * M ^ 2) *
        max (dist (t : UnitAddCircle) (t' : UnitAddCircle)) (dist y y') :=
      max_le hbase' hfiber
    _ ≤ (C * (1 + (j : ℝ)) ^ 2) *
        max (dist (t : UnitAddCircle) (t' : UnitAddCircle)) (dist y y') := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hpoly) hmax0]
    _ = ((K * (1 + (j : ℝ≥0)) ^ (2 : ℝ) : ℝ≥0) : ℝ) *
        max (dist (t : UnitAddCircle) (t' : UnitAddCircle)) (dist y y') := by rw [hcoeff]

end Heisenberg.Skew.ProductEstimates

end MobiusHeisenberg

end
