import MobiusHeisenberg.Defs
import MobiusHeisenberg.External
import MobiusHeisenberg.Lemma6.Algebra
import MobiusHeisenberg.Lemma6.Bounds
import MobiusHeisenberg.Lemma6.Lipschitz
import MobiusHeisenberg.Lemma6.Observable
import MobiusHeisenberg.Lemma6.Main
import MobiusHeisenberg.Lemma6.Proof.ObservableEst

/-! Lemma 6: interpolation estimates and one observable for all rational-period orbits. -/

open MobiusHeisenberg.Heisenberg.RationalPeriod.Construction


section

namespace MobiusHeisenberg

namespace Heisenberg.RationalPeriod.Construction

lemma pow_rpow_one_div (g : MobiusHeisenberg.Heisenberg.Group) {n : ℕ} (hn : n ≠ 0) : (rpow g (1 / n)) ^ n = g := by
  exact rpow_one_div_pow_aux g hn

lemma eq_rpow_of_pow_eq {b g : MobiusHeisenberg.Heisenberg.Group} {n : ℕ} (hn : n ≠ 0) (h : b ^ n = g) :
    b = rpow g (1 / n) := by
  exact eq_rpow_of_pow_eq_aux hn h

end Heisenberg.RationalPeriod.Construction

end MobiusHeisenberg

end

section

namespace MobiusHeisenberg

namespace Heisenberg.RationalPeriod.Construction

namespace HorizontalBoundedLipschitz

variable {f g : ℝ → MobiusHeisenberg.Heisenberg.Group} {B L B₂ L₂ B' L' B₂' L₂' : ℝ}

lemma nonneg_sup (hf : HorizontalBoundedLipschitz f B L B₂ L₂) : 0 ≤ B := by
  exact nonneg_b_aux hf

lemma nonneg_lip (hf : HorizontalBoundedLipschitz f B L B₂ L₂) : 0 ≤ L := by
  exact nonneg_l_aux hf

lemma mono (hf : HorizontalBoundedLipschitz f B L B₂ L₂) (hB : B ≤ B') (hL : L ≤ L') (hB₂ : B₂ ≤ B₂') (hL₂ : L₂ ≤ L₂') :
    HorizontalBoundedLipschitz f B' L' B₂' L₂' := by
  refine ⟨fun t => (hf.bdx t).trans hB, fun t => (hf.bdy t).trans hB,
    fun t => (hf.bdz t).trans hB₂, ?_, ?_, ?_⟩
  · intro t t'
    exact (hf.lipx t t').trans (mul_le_mul_of_nonneg_right hL (abs_nonneg _))
  · intro t t'
    exact (hf.lipy t t').trans (mul_le_mul_of_nonneg_right hL (abs_nonneg _))
  · intro t t'
    exact (hf.lipz t t').trans (mul_le_mul_of_nonneg_right hL₂ (abs_nonneg _))

lemma zero : HorizontalBoundedLipschitz (fun _ => (1 : MobiusHeisenberg.Heisenberg.Group)) 0 0 0 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp

lemma mul (hf : HorizontalBoundedLipschitz f B L B₂ L₂) (hg : HorizontalBoundedLipschitz g B' L' B₂' L₂') :
    HorizontalBoundedLipschitz (fun t => f t * g t) (B + B') (L + L') (B₂ + B₂' + B * B')
      (L₂ + L₂' + B * L' + L * B') := by
  exact mul_aux hf hg

lemma left_trivialized_increment_le (hf : HorizontalBoundedLipschitz f B L B₂ L₂) (t t' : ℝ) :
    MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.group_norm ((f t)⁻¹ * f t') ≤ (2 * L + L₂ + B * L) * |t - t'| := by
  exact nrm_inv_mul_le_aux hf t t' 

lemma cprod {φ : ℝ → MobiusHeisenberg.Heisenberg.Group} {M : ℝ} (hφ : HorizontalBoundedLipschitz φ M M M M) (α : ℝ) (m : ℕ) :
    HorizontalBoundedLipschitz (fun t => lifted_product φ α m t) (m * M) (m * M) (m * M + m ^ 2 * M ^ 2)
      (m * M + m ^ 2 * M ^ 2) := by
  exact lifted_product_aux hφ α m

end HorizontalBoundedLipschitz

end Heisenberg.RationalPeriod.Construction

end MobiusHeisenberg

end

section

namespace MobiusHeisenberg

namespace Heisenberg.RationalPeriod.Construction

section Estimates

variable {Y : Type*} [PseudoMetricSpace Y] {act : Y → MobiusHeisenberg.Heisenberg.Group → Y} {cN cR : ℝ}

lemma MetricAction.dist_act_le_norm_inv_mul (hY : MetricAction act cN cR) (y : Y) (a a' : MobiusHeisenberg.Heisenberg.Group) :
    dist (act y a) (act y a') ≤ cN * group_norm (a⁻¹ * a') := by
  exact metric_action_dist_act_le_nrm_inv_mul_aux hY y a a' 

end Estimates

end Heisenberg.RationalPeriod.Construction

end MobiusHeisenberg

end

section

namespace MobiusHeisenberg

namespace Heisenberg.RationalPeriod.Construction

open Function

lemma representatives_realizing_distance (x y : UnitAddCircle) :
    ∃ a b : ℝ, (a : UnitAddCircle) = x ∧ (b : UnitAddCircle) = y ∧ |a - b| = dist x y := by
  exact exists_rep_dist_aux x y

theorem iterate_eq_lifted_product (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (α : ℝ) (t : ℝ) (y : MobiusHeisenberg.Heisenberg.Nilmanifold) (h : ℕ) :
    (MobiusHeisenberg.Heisenberg.Skew.skew_product φ α)^[h] ((t : UnitAddCircle), y) =
      ((t : UnitAddCircle) + h • (α : UnitAddCircle), y.rmul (lifted_product (lift φ) α h t)) := by
  exact skew_iterate_aux φ α t y h

end Heisenberg.RationalPeriod.Construction

end MobiusHeisenberg

end

section

namespace MobiusHeisenberg

namespace Heisenberg.RationalPeriod.Construction

open Function

lemma exists_bounded_lipschitz_cocycle (a b c : UnitAddCircle → ℝ)
    (ha : ContDiff ℝ 1 (fun t : ℝ => a t)) (hb : ContDiff ℝ 1 (fun t : ℝ => b t))
    (hc : ContDiff ℝ 1 (fun t : ℝ => c t)) :
    ∃ M : ℝ, 1 ≤ M ∧ HorizontalBoundedLipschitz (lift (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c)) M M M M := by
  exact exists_hbl_aux a b c ha hb hc

/-- Lemma 6 over any `MetricAction` space: one observable has quadratic Lipschitz loss and identifies every rational-period orbit. -/
theorem observable_in_metric_action {Y : Type*} [PseudoMetricSpace Y] {act : Y → MobiusHeisenberg.Heisenberg.Group → Y}
    {cN cR : ℝ} (hY : MetricAction act cN cR) (a b c : UnitAddCircle → ℝ)
    (ha : ContDiff ℝ 1 (fun t : ℝ => a t)) (hb : ContDiff ℝ 1 (fun t : ℝ => b t))
    (hc : ContDiff ℝ 1 (fun t : ℝ => c t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P Q : ℕ, P ≤ Q → 1 ≤ Q → ∀ F : UnitAddCircle × Y → ℂ,
      ∃ F' : Y × UnitAddCircle × UnitAddCircle → ℂ,
        (∀ B : ℝ, (∀ x, ‖F x‖ ≤ B) → ∀ p, ‖F' p‖ ≤ B) ∧
        (∀ L : ℝ, 0 ≤ L →
          (∀ t y t' y', dist (F (t, y)) (F (t', y')) ≤ L * (dist t t' + dist y y')) →
          ∀ y y' s s' t t', dist (F' (y, s, t)) (F' (y', s', t')) ≤
            C * (Q : ℝ) ^ 2 * L * max (dist y y') (max (dist s s') (dist t t'))) ∧
        ∀ (t : ℝ) (y : Y) (h : ℕ),
          F ((t : UnitAddCircle) + h • (((P : ℝ) / Q : ℝ) : UnitAddCircle),
              act y (lifted_product (lift (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c)) ((P : ℝ) / Q) h t)) =
            F' (act y (rpow (period_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) P Q t) (1 / Q) ^ h),
              (((h : ℝ) / Q : ℝ) : UnitAddCircle), (t : UnitAddCircle)) := by
  obtain ⟨M, hM, hφ⟩ := exists_hbl_aux a b c ha hb hc
  let C : ℝ := 2 + 9 * cR * M + 256 * cN * M ^ 2
  have hC : 0 ≤ C := by
    have hcN := hY.cN_nonneg
    have hcR := hY.cR_nonneg
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro P Q hPQ hQnat F
  have hQ : 1 ≤ (Q : ℝ) := by exact_mod_cast hQnat
  refine ⟨observable act (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) P Q F, ?_, ?_, ?_⟩
  · intro B hB p
    exact hB _
  · intro L hL hF y y' s s' t t'
    exact obs_lipschitz_aux hY (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) hφ hM P Q hPQ hQ F L hL hF y y' s s' t t'
  · intro t y h
    exact obs_orbit_aux hY (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) P Q h hQ F t y

theorem iterate_mk_eq_cocycle_product (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (α : ℝ) (t : ℝ) (g : MobiusHeisenberg.Heisenberg.Group) (h : ℕ) :
    (MobiusHeisenberg.Heisenberg.Skew.skew_product φ α)^[h] ((t : UnitAddCircle), MobiusHeisenberg.Heisenberg.Nilmanifold.mk g) =
      ((t : UnitAddCircle) + h • (α : UnitAddCircle),
        (MobiusHeisenberg.Heisenberg.Nilmanifold.mk g).rmul (lifted_product (lift φ) α h t)) := by
  exact skew_iterate_aux φ α t (MobiusHeisenberg.Heisenberg.Nilmanifold.mk g) h

lemma product_lift_eq_list_product (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (α : ℝ) (m : ℕ) (t : ℝ) :
    lifted_product (lift φ) α m t =
      ((List.range m).map fun j : ℕ => φ ((t : UnitAddCircle) + j • (α : UnitAddCircle))).prod := by
  exact lifted_product_lift_eq_prod_aux φ α m t

lemma period_product_eq_list_product (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (P Q : ℕ) (t : ℝ) :
    period_product φ P Q t = ((List.range Q).map fun j : ℕ =>
      φ ((t : UnitAddCircle) + j • (((P : ℝ) / Q : ℝ) : UnitAddCircle))).prod := by
  exact a_eq_prod_aux φ P Q t

/-- Lemma 6 with `LipschitzWith` for maximum product metrics and any specified `Q`-th root of the period product. -/
theorem observable_lipschitz_with {Y : Type*} [PseudoMetricSpace Y] {act : Y → MobiusHeisenberg.Heisenberg.Group → Y}
    {cN cR : ℝ} (hY : MetricAction act cN cR) (a b c : UnitAddCircle → ℝ)
    (ha : ContDiff ℝ 1 (fun t : ℝ => a t)) (hb : ContDiff ℝ 1 (fun t : ℝ => b t))
    (hc : ContDiff ℝ 1 (fun t : ℝ => c t)) :
    ∃ C : NNReal, ∀ P Q : ℕ, P ≤ Q → 1 ≤ Q → ∀ F : UnitAddCircle × Y → ℂ,
      ∃ F' : Y × UnitAddCircle × UnitAddCircle → ℂ,
        (∀ B : ℝ, (∀ x, ‖F x‖ ≤ B) → ∀ p, ‖F' p‖ ≤ B) ∧
        (∀ L : NNReal, LipschitzWith L F → LipschitzWith (C * (Q : NNReal) ^ 2 * L) F') ∧
        ∀ (t : ℝ) (y : Y) (h : ℕ) (r : MobiusHeisenberg.Heisenberg.Group),
          r ^ Q = ((List.range Q).map fun j : ℕ =>
            MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c ((t : UnitAddCircle) + j • (((P : ℝ) / Q : ℝ) : UnitAddCircle))).prod →
          F ((t : UnitAddCircle) + h • (((P : ℝ) / Q : ℝ) : UnitAddCircle),
              act y (((List.range h).map fun j : ℕ =>
                MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c ((t : UnitAddCircle) + j • (((P : ℝ) / Q : ℝ) : UnitAddCircle))).prod)) =
            F' (act y (r ^ h), (((h : ℝ) / Q : ℝ) : UnitAddCircle), (t : UnitAddCircle)) := by
  obtain ⟨Cr, hCr, hgen⟩ := observable_in_metric_action hY a b c ha hb hc
  let C : NNReal := ⟨Cr, hCr⟩
  refine ⟨C, ?_⟩
  intro P Q hPQ hQnat F
  have hQ : 1 ≤ (Q : ℝ) := by exact_mod_cast hQnat
  obtain ⟨F', hbd, hlip, horbit⟩ := hgen P Q hPQ hQnat F
  refine ⟨F', hbd, ?_, ?_⟩
  · intro L hL
    apply LipschitzWith.of_dist_le_mul
    intro p q
    have hreal := hlip (L : ℝ) L.property ?_ p.1 q.1 p.2.1 q.2.1 p.2.2 q.2.2
    · change dist (F' p) (F' q) ≤ (Cr * (Q : ℝ) ^ 2 * (L : ℝ)) * dist p q
      simpa only [Prod.dist_eq] using hreal
    · intro t y t' y'
      have h := hL.dist_le_mul (t, y) (t', y')
      rw [Prod.dist_eq] at h
      calc
        dist (F (t, y)) (F (t', y')) ≤ (L : ℝ) * max (dist t t') (dist y y') := h
        _ ≤ (L : ℝ) * (dist t t' + dist y y') := by
          apply mul_le_mul_of_nonneg_left _ L.property
          exact max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)
  · intro t y h r hr
    have hQne : Q ≠ 0 := by omega
    have hroot : r = rpow (period_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) P Q t) (1 / Q) := by
      apply eq_rpow_of_pow_eq_aux hQne
      rw [a_eq_prod_aux]
      exact hr
    rw [hroot]
    have ho := horbit t y h
    rw [lifted_product_lift_eq_prod_aux] at ho
    exact ho

end Heisenberg.RationalPeriod.Construction

end MobiusHeisenberg

end
