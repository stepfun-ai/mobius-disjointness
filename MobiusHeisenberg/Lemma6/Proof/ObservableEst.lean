import MobiusHeisenberg.Lemma6.Proof.DAnalysis
import MobiusHeisenberg.Lemma6.Proof.ObservableBasic

namespace MobiusHeisenberg.Heisenberg.RationalPeriod.Construction

open MobiusHeisenberg
open MobiusHeisenberg.Heisenberg.RationalPeriod.Construction
open Function

lemma dc_coe_aux (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (α : ℝ) (Q : ℕ) (t s : ℝ) :
    dc φ α Q (t : UnitAddCircle) (s : UnitAddCircle) = d (lift φ) α Q t s := by
  unfold dc
  rw [Periodic.lift_coe]
  exact dc1_coe φ α Q t s

lemma exists_nonneg_rep_dist_aux (x y : UnitAddCircle) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (a : UnitAddCircle) = x ∧ (b : UnitAddCircle) = y ∧
      |a - b| = dist x y := by
  obtain ⟨a, b, ha, hb, hdist⟩ := exists_rep_dist_aux x y
  let k : ℤ := min ⌊a⌋ ⌊b⌋
  have hka : k ≤ ⌊a⌋ := min_le_left _ _
  have hkb : k ≤ ⌊b⌋ := min_le_right _ _
  have ha0 : 0 ≤ a - (k : ℝ) := by
    have h1 : (k : ℝ) ≤ (⌊a⌋ : ℝ) := by exact_mod_cast hka
    have h2 : (⌊a⌋ : ℝ) ≤ a := Int.floor_le a
    linarith
  have hb0 : 0 ≤ b - (k : ℝ) := by
    have h1 : (k : ℝ) ≤ (⌊b⌋ : ℝ) := by exact_mod_cast hkb
    have h2 : (⌊b⌋ : ℝ) ≤ b := Int.floor_le b
    linarith
  refine ⟨a - k, b - k, ha0, hb0, ?_, ?_, ?_⟩
  · rw [← ha, AddCircle.coe_sub]
    simp
  · rw [← hb, AddCircle.coe_sub]
    simp
  · convert hdist using 1 ; ring_nf

lemma dc_horizontal_bounds_aux (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) {M : ℝ} (hφ : HorizontalBoundedLipschitz (lift φ) M M M M)
    (hM : 1 ≤ M) (P Q : ℕ) (hQ : 1 ≤ (Q : ℝ)) (t s : UnitAddCircle) :
    |(dc φ ((P : ℝ) / Q) Q t s).x| ≤ 4 * Q * M ∧
      |(dc φ ((P : ℝ) / Q) Q t s).y| ≤ 4 * Q * M := by
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective t
  subst t
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective s
  subst s
  rw [dc_coe_aux, d]
  have hu0 : 0 ≤ Int.fract u := Int.fract_nonneg u
  have hu1 : Int.fract u ≤ 1 := le_of_lt (Int.fract_lt_one u)
  have hv0 : 0 ≤ Int.fract v := Int.fract_nonneg v
  have hv1 : Int.fract v ≤ 1 := le_of_lt (Int.fract_lt_one v)
  exact ⟨dhat_base_bdx hφ hM P Q hQ u _ hv0 hv1,
    dhat_base_bdy hφ hM P Q hQ u _ hv0 hv1⟩

lemma dc_nrm_inc_dist_aux (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) {M : ℝ} (hφ : HorizontalBoundedLipschitz (lift φ) M M M M)
    (hM : 1 ≤ M) (P Q : ℕ) (hQ : 1 ≤ (Q : ℝ)) (t t' s s' : UnitAddCircle) :
    group_norm ((dc φ ((P : ℝ) / Q) Q t s)⁻¹ * dc φ ((P : ℝ) / Q) Q t' s') ≤
      128 * Q ^ 2 * M ^ 2 * (dist t t' + dist s s') := by
  obtain ⟨a, b, ha0, hb0, ha, hb, hab⟩ := exists_nonneg_rep_dist_aux s s'
  obtain ⟨c, d, hc0, hd0, hc, hd, hcd⟩ := exists_nonneg_rep_dist_aux t t'
  have hQne : Q ≠ 0 := by
    have hh : 1 ≤ Q := by exact_mod_cast hQ
    omega
  have heq1 : dc φ ((P : ℝ) / Q) Q t s = interpolated_correction (lift φ) ((P : ℝ) / Q) Q c a := by
    rw [← ha, ← hc, dc_coe_aux]
    exact d_eq_dhat_nonneg φ P Q hQne c a ha0
  have heq2 : dc φ ((P : ℝ) / Q) Q t' s' = interpolated_correction (lift φ) ((P : ℝ) / Q) Q d b := by
    rw [← hb, ← hd, dc_coe_aux]
    exact d_eq_dhat_nonneg φ P Q hQne d b hb0
  rw [heq1, heq2]
  have h := dhat_nrm_inc_nonneg hφ hM P Q hQ c d a b ha0 hb0
  simpa only [hab, hcd] using h

lemma circle_add_nsmul_dist_le_aux (t t' s s' : UnitAddCircle) (P Q : ℕ) (hPQ : P ≤ Q)
    (hQ : 1 ≤ (Q : ℝ)) :
    dist (t + P • s) (t' + P • s') ≤ (Q : ℝ) * (dist t t' + dist s s') := by
  obtain ⟨a, b, ha0, hb0, ha, hb, hab⟩ := exists_nonneg_rep_dist_aux s s'
  obtain ⟨c, d, hc0, hd0, hc, hd, hcd⟩ := exists_nonneg_rep_dist_aux t t'
  conv_lhs => rw [← ha, ← hb, ← hc, ← hd, circle_nat_smul_coe, circle_nat_smul_coe,
    ← AddCircle.coe_add, ← AddCircle.coe_add]
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  calc
    ‖(((c + (P : ℝ) * a : ℝ) : UnitAddCircle) - ((d + (P : ℝ) * b : ℝ) : UnitAddCircle))‖ =
        ‖((((c + (P : ℝ) * a) - (d + (P : ℝ) * b) : ℝ) : UnitAddCircle))‖ := by
      rw [AddCircle.coe_sub]
    _ ≤ |(c + (P : ℝ) * a) - (d + (P : ℝ) * b)| := by
      simpa only [Real.norm_eq_abs] using
        (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ))
          (m := (c + (P : ℝ) * a) - (d + (P : ℝ) * b)))
    _ ≤ |c - d| + (P : ℝ) * |a - b| := by
      have heq : c + (P : ℝ) * a - (d + (P : ℝ) * b) =
          (c - d) + (P : ℝ) * (a - b) := by ring
      rw [heq]
      calc
        |(c - d) + (P : ℝ) * (a - b)| ≤ |c - d| + |(P : ℝ) * (a - b)| := abs_add_le _ _
        _ = |c - d| + (P : ℝ) * |a - b| := by
          have habsP : |(P : ℝ)| = (P : ℝ) := abs_of_nonneg (Nat.cast_nonneg P)
          rw [abs_mul, habsP]
    _ ≤ dist t t' + (P : ℝ) * dist s s' := by rw [hcd, hab]
    _ ≤ (Q : ℝ) * dist t t' + (Q : ℝ) * dist s s' := by
      apply add_le_add
      · exact le_mul_of_one_le_left dist_nonneg hQ
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hPQ) dist_nonneg
    _ = (Q : ℝ) * (dist t t' + dist s s') := by ring

lemma obs_lipschitz_aux {Y : Type*} [PseudoMetricSpace Y] {act : Y → MobiusHeisenberg.Heisenberg.Group → Y} {cN cR : ℝ}
    (hY : MetricAction act cN cR) (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) {M : ℝ} (hφ : HorizontalBoundedLipschitz (lift φ) M M M M)
    (hM : 1 ≤ M) (P Q : ℕ) (hPQ : P ≤ Q) (hQ : 1 ≤ (Q : ℝ))
    (F : UnitAddCircle × Y → ℂ) (L : ℝ) (hL : 0 ≤ L)
    (hF : ∀ t y t' y', dist (F (t, y)) (F (t', y')) ≤ L * (dist t t' + dist y y'))
    (y y' : Y) (s s' t t' : UnitAddCircle) :
    dist (observable act φ P Q F (y, s, t)) (observable act φ P Q F (y', s', t')) ≤
      (2 + 9 * cR * M + 256 * cN * M ^ 2) * (Q : ℝ) ^ 2 * L *
        max (dist y y') (max (dist s s') (dist t t')) := by
  let d := dc φ ((P : ℝ) / Q) Q t s
  let e := dc φ ((P : ℝ) / Q) Q t' s'
  let dt : ℝ := dist t t'
  let ds : ℝ := dist s s'
  let dy : ℝ := dist y y'
  let S : ℝ := max dy (max ds dt)
  have hQ0 : (0 : ℝ) ≤ Q := by linarith
  have hM0 : (0 : ℝ) ≤ M := by linarith
  have hQ2 : (Q : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith
  have hQM1 : 1 ≤ (Q : ℝ) * M := by nlinarith
  have hdtS : dt ≤ S := (le_max_right ds dt).trans (le_max_right dy _)
  have hdsS : ds ≤ S := (le_max_left ds dt).trans (le_max_right dy _)
  have hdyS : dy ≤ S := le_max_left _ _
  have hsumS : dt + ds ≤ 2 * S := by linarith
  have hbase : dist (t + P • s) (t' + P • s') ≤ (Q : ℝ) * (dt + ds) :=
    circle_add_nsmul_dist_le_aux t t' s s' P Q hPQ hQ
  have hbase' : (Q : ℝ) * (dt + ds) ≤ 2 * (Q : ℝ) ^ 2 * S := by
    calc
      (Q : ℝ) * (dt + ds) ≤ (Q : ℝ) * (2 * S) := mul_le_mul_of_nonneg_left hsumS hQ0
      _ = (2 * S) * (Q : ℝ) := by ring
      _ ≤ (2 * S) * (Q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hQ2 (by have hc := hY.cR_nonneg; positivity)
      _ = 2 * (Q : ℝ) ^ 2 * S := by ring
  have hhor := dc_horizontal_bounds_aux φ hφ hM P Q hQ t s
  have hcoef : 1 + |d.x| + |d.y| ≤ 9 * (Q : ℝ) * M := by
    dsimp [d]
    linarith [hhor.1, hhor.2]
  have hnrm : group_norm (d⁻¹ * e) ≤ 128 * (Q : ℝ) ^ 2 * M ^ 2 * (dt + ds) := by
    dsimp [d, e, dt, ds]
    exact dc_nrm_inc_dist_aux φ hφ hM P Q hQ t t' s s'
  have hact : dist (act y d) (act y' e) ≤ cR * (9 * (Q : ℝ) * M) * dy +
      cN * (128 * (Q : ℝ) ^ 2 * M ^ 2 * (dt + ds)) := by
    calc
      dist (act y d) (act y' e) ≤ dist (act y d) (act y' d) + dist (act y' d) (act y' e) := dist_triangle _ _ _
      _ ≤ cR * (1 + |d.x| + |d.y|) * dy + cN * group_norm (d⁻¹ * e) :=
        add_le_add (hY.dist_act_act_le y y' d) (metric_action_dist_act_le_nrm_inv_mul_aux hY y' d e)
      _ ≤ cR * (9 * (Q : ℝ) * M) * dy + cN * (128 * (Q : ℝ) ^ 2 * M ^ 2 * (dt + ds)) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcoef hY.cR_nonneg) dist_nonneg
        · exact mul_le_mul_of_nonneg_left hnrm hY.cN_nonneg
  have hact' : cR * (9 * (Q : ℝ) * M) * dy + cN * (128 * (Q : ℝ) ^ 2 * M ^ 2 * (dt + ds)) ≤
      9 * cR * M * (Q : ℝ) ^ 2 * S + 256 * cN * M ^ 2 * (Q : ℝ) ^ 2 * S := by
    apply add_le_add
    · calc
        cR * (9 * (Q : ℝ) * M) * dy ≤ cR * (9 * (Q : ℝ) * M) * S :=
          mul_le_mul_of_nonneg_left hdyS (by have hc := hY.cR_nonneg; positivity)
        _ = (9 * cR * M * S) * (Q : ℝ) := by ring
        _ ≤ (9 * cR * M * S) * (Q : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hQ2 (by have hc := hY.cR_nonneg; positivity)
        _ = 9 * cR * M * (Q : ℝ) ^ 2 * S := by ring
    · calc
        cN * (128 * (Q : ℝ) ^ 2 * M ^ 2 * (dt + ds)) ≤
            cN * (128 * (Q : ℝ) ^ 2 * M ^ 2 * (2 * S)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsumS (by positivity)) hY.cN_nonneg
        _ = 256 * cN * M ^ 2 * (Q : ℝ) ^ 2 * S := by ring
  have hmain := hF (t + P • s) (act y d) (t' + P • s') (act y' e)
  change dist (F (t + P • s, act y d)) (F (t' + P • s', act y' e)) ≤ _
  calc
    dist (F (t + P • s, act y d)) (F (t' + P • s', act y' e)) ≤
        L * (dist (t + P • s) (t' + P • s') + dist (act y d) (act y' e)) := hmain
    _ ≤ L * ((Q : ℝ) * (dt + ds) +
        (cR * (9 * (Q : ℝ) * M) * dy + cN * (128 * (Q : ℝ) ^ 2 * M ^ 2 * (dt + ds)))) := by
      gcongr
    _ ≤ L * (2 * (Q : ℝ) ^ 2 * S +
        (9 * cR * M * (Q : ℝ) ^ 2 * S + 256 * cN * M ^ 2 * (Q : ℝ) ^ 2 * S)) :=
      mul_le_mul_of_nonneg_left (add_le_add hbase' hact') hL
    _ = (2 + 9 * cR * M + 256 * cN * M ^ 2) * (Q : ℝ) ^ 2 * L * S := by ring

lemma obs_orbit_aux {Y : Type*} [PseudoMetricSpace Y] {act : Y → MobiusHeisenberg.Heisenberg.Group → Y} {cN cR : ℝ}
    (hY : MetricAction act cN cR) (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (P Q h : ℕ) (hQ : 1 ≤ (Q : ℝ))
    (F : UnitAddCircle × Y → ℂ) (t : ℝ) (y : Y) :
    F ((t : UnitAddCircle) + h • (((P : ℝ) / Q : ℝ) : UnitAddCircle),
      act y (lifted_product (lift φ) ((P : ℝ) / Q) h t)) =
    observable act φ P Q F (act y (rpow (period_product φ P Q t) (1 / Q) ^ h), (((h : ℝ) / Q : ℝ) : UnitAddCircle),
      (t : UnitAddCircle)) := by
  have hQne : Q ≠ 0 := by
    have hh : 1 ≤ Q := by exact_mod_cast hQ
    omega
  have hbase : (t : UnitAddCircle) + h • (((P : ℝ) / Q : ℝ) : UnitAddCircle) =
      (t : UnitAddCircle) + P • (((h : ℝ) / Q : ℝ) : UnitAddCircle) := by
    rw [circle_nat_smul_coe h ((P : ℝ) / Q), circle_nat_smul_coe P ((h : ℝ) / Q)]
    rw [← AddCircle.coe_add]
    congr 1
    ring
  have hD : dc φ ((P : ℝ) / Q) Q (t : UnitAddCircle) (((h : ℝ) / Q : ℝ) : UnitAddCircle) =
      d (lift φ) ((P : ℝ) / Q) Q t ((h : ℝ) / Q) := dc_coe_aux _ _ _ _ _
  have hDhat : d (lift φ) ((P : ℝ) / Q) Q t ((h : ℝ) / Q) =
      interpolated_correction (lift φ) ((P : ℝ) / Q) Q t ((h : ℝ) / Q) :=
    d_eq_dhat_nonneg φ P Q hQne t _ (by positivity)
  symm
  unfold observable
  rw [hbase, hD, hDhat, hY.act_mul]
  change F ((t : UnitAddCircle) + P • (((h : ℝ) / Q : ℝ) : UnitAddCircle),
    act y (rpow (period_product φ P Q t) (1 / Q) ^ h * interpolated_correction (lift φ) ((P : ℝ) / Q) Q t ((h : ℝ) / Q))) = _
  have hprod := root_pow_mul_d_eq_lifted_product φ P Q h hQ t
  rw [← hDhat, hprod]

end MobiusHeisenberg.Heisenberg.RationalPeriod.Construction
