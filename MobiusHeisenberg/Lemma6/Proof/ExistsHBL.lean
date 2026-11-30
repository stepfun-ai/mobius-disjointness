import MobiusHeisenberg.Lemma6.Proof.Bounds
import MobiusHeisenberg.Lemma6.Observable

namespace MobiusHeisenberg.Heisenberg.RationalPeriod.Construction

open MobiusHeisenberg
open MobiusHeisenberg.Heisenberg.RationalPeriod.Construction

lemma periodic_scalar_bounds (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hper : Function.Periodic f 1) :
    ∃ M : ℝ, 1 ≤ M ∧ (∀ t, |f t| ≤ M) ∧
      (∀ t t', |f t - f t'| ≤ M * |t - t'|) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
    hf.continuous.continuousOn
  obtain ⟨d, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
    hf.continuous_deriv_one.continuousOn
  have hfract (t : ℝ) : Int.fract t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg t, le_of_lt (Int.fract_lt_one t)⟩
  have hval (t : ℝ) : |f t| ≤ B := by
    have heq : f t = f (Int.fract t) := by
      rw [← Int.floor_add_fract t]
      have hp := hper.int_mul ⌊t⌋
      simpa using hp (Int.fract t)
    rw [heq]
    simpa only [Real.norm_eq_abs] using hB _ (hfract t)
  have hderiv_per : Function.Periodic (deriv f) 1 := by
    have hfun : (fun t => f (t + 1)) = f := funext hper
    have hh := congrArg (fun q : ℝ → ℝ => deriv q) hfun
    intro t
    simpa only [deriv_comp_add_const] using congrFun hh t
  have hderiv (t : ℝ) : ‖deriv f t‖ ≤ d := by
    have heq : deriv f t = deriv f (Int.fract t) := by
      rw [← Int.floor_add_fract t]
      have hp := hderiv_per.int_mul ⌊t⌋
      simpa using hp (Int.fract t)
    rw [heq]
    exact hD _ (hfract t)
  let M : ℝ := max 1 (max B d)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMB : B ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMD : d ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  refine ⟨M, hM1, ?_, ?_⟩
  · intro t
    exact (hval t).trans hMB
  · intro t t'
    have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hd.differentiableAt) (fun x _ => (hderiv x).trans hMD)
      (Set.mem_univ t) (Set.mem_univ t')
    simpa only [Real.norm_eq_abs, abs_sub_comm] using h

lemma exists_hbl_aux (a b c : UnitAddCircle → ℝ)
    (ha : ContDiff ℝ 1 (fun t : ℝ => a t)) (hb : ContDiff ℝ 1 (fun t : ℝ => b t))
    (hc : ContDiff ℝ 1 (fun t : ℝ => c t)) :
    ∃ M : ℝ, 1 ≤ M ∧ HorizontalBoundedLipschitz (lift (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c)) M M M M := by
  obtain ⟨Ma, hMa1, hba, hla⟩ := periodic_scalar_bounds (fun t => a t) ha
    (fun t => by simp [ ])
  obtain ⟨Mb, hMb1, hbb, hlb⟩ := periodic_scalar_bounds (fun t => b t) hb
    (fun t => by simp [ ])
  obtain ⟨Mc, hMc1, hbc, hlc⟩ := periodic_scalar_bounds (fun t => c t) hc
    (fun t => by simp [ ])
  let M : ℝ := max Ma (max Mb Mc)
  have hM1 : 1 ≤ M := hMa1.trans (le_max_left _ _)
  have hMa : Ma ≤ M := le_max_left _ _
  have hMb : Mb ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMc : Mc ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M, hM1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    exact (hba t).trans hMa
  · intro t
    exact (hbb t).trans hMb
  · intro t
    exact (hbc t).trans hMc
  · intro t t'
    exact (hla t t').trans (mul_le_mul_of_nonneg_right hMa (abs_nonneg _))
  · intro t t'
    exact (hlb t t').trans (mul_le_mul_of_nonneg_right hMb (abs_nonneg _))
  · intro t t'
    exact (hlc t t').trans (mul_le_mul_of_nonneg_right hMc (abs_nonneg _))

end MobiusHeisenberg.Heisenberg.RationalPeriod.Construction
