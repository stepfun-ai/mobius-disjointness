import MobiusHeisenberg.Defs

import MobiusHeisenberg.Heisenberg.TopologyAndChains

open scoped NNReal

namespace MobiusHeisenberg

namespace Heisenberg.Group

/-- The `ℓ¹` gauge on Heisenberg coordinates. -/
noncomputable def nrm (g : Group) : ℝ≥0 := ‖g.x‖₊ + ‖g.y‖₊ + ‖g.z‖₊

lemma coe_nrm (g : Group) : (nrm g : ℝ) = |g.x| + |g.y| + |g.z| := by
  rfl

@[simp] lemma nrm_one : nrm (1 : Group) = 0 := by
  simp [nrm]

/-- The smaller symmetric left-invariant step `‖g⁻¹h‖₁` or `‖h⁻¹g‖₁`. -/
noncomputable def gauge (g h : Group) : ℝ≥0 := min (nrm (g⁻¹ * h)) (nrm (h⁻¹ * g))

lemma gauge_self (g : Group) : gauge g g = 0 := by
  simp [gauge]

lemma gauge_comm (g h : Group) : gauge g h = gauge h g := by
  simp only [gauge, min_comm]

lemma gauge_mul_left (a g h : Group) : gauge (a * g) (a * h) = gauge g h := by
  simp [gauge]

lemma gauge_le_nrm (g h : Group) : gauge g h ≤ nrm (g⁻¹ * h) := by
  exact min_le_left _ _

/-- Left-invariant chain distance constructed from `gauge`. -/
noncomputable def cdist (g h : Group) : ℝ≥0 := MobiusHeisenberg.Heisenberg.Chain.cdist gauge g h

lemma cdist_le_gauge (g h : Group) : cdist g h ≤ gauge g h := by
  exact MobiusHeisenberg.Heisenberg.Chain.cdist_le gauge g h

lemma cdist_le_nrm (g h : Group) : cdist g h ≤ nrm (g⁻¹ * h) := by
  exact (cdist_le_gauge g h).trans (gauge_le_nrm g h)

lemma cdist_self (g : Group) : cdist g g = 0 := by
  exact MobiusHeisenberg.Heisenberg.Chain.cdist_self gauge_self g

lemma cdist_comm (g h : Group) : cdist g h = cdist h g := by
  exact MobiusHeisenberg.Heisenberg.Chain.cdist_comm gauge_self gauge_comm g h

lemma cdist_triangle (g h k : Group) : cdist g k ≤ cdist g h + cdist h k := by
  exact MobiusHeisenberg.Heisenberg.Chain.cdist_triangle gauge g h k

lemma cdist_mul_left (a g h : Group) : cdist (a * g) (a * h) = cdist g h := by
  exact MobiusHeisenberg.Heisenberg.Chain.cdist_map_eq (d := gauge) (Equiv.mulLeft a)
    (fun x y => gauge_mul_left a x y) g h

end Heisenberg.Group

namespace Heisenberg.Group

private lemma inv_mul_x_aux (g h : Group) : (g⁻¹ * h).x = h.x - g.x := by
  simp only [mul_x, inv_x]
  ring

private lemma inv_mul_y_aux (g h : Group) : (g⁻¹ * h).y = h.y - g.y := by
  simp only [mul_y, inv_y]
  ring

private lemma inv_mul_z_aux (g h : Group) : (g⁻¹ * h).z = h.z - g.z - g.x * (h.y - g.y) := by
  simp only [mul_z, inv_x, inv_z]
  ring

lemma coe_gauge (g h : Group) :
    (gauge g h : ℝ) = min (nrm (g⁻¹ * h) : ℝ) (nrm (h⁻¹ * g) : ℝ) := by
  exact_mod_cast (show gauge g h = min (nrm (g⁻¹ * h)) (nrm (h⁻¹ * g)) from rfl)

lemma abs_x_sub_le_cdist (g h : Group) : |g.x - h.x| ≤ cdist g h := by
  have hD : ∀ a b : Group, ‖(a⁻¹ * b).x‖₊ ≤ 1 * gauge a b := by
    intro a b
    have h1 : ‖(a⁻¹ * b).x‖₊ ≤ nrm (a⁻¹ * b) := by
      change (‖(a⁻¹ * b).x‖₊ : ℝ) ≤ (nrm (a⁻¹ * b) : ℝ)
      rw [coe_nrm]
      simp only [coe_nnnorm, Real.norm_eq_abs]
      nlinarith [abs_nonneg ((a⁻¹ * b).y), abs_nonneg ((a⁻¹ * b).z)]
    have h2 : ‖(b⁻¹ * a).x‖₊ ≤ nrm (b⁻¹ * a) := by
      change (‖(b⁻¹ * a).x‖₊ : ℝ) ≤ (nrm (b⁻¹ * a) : ℝ)
      rw [coe_nrm]
      simp only [coe_nnnorm, Real.norm_eq_abs]
      nlinarith [abs_nonneg ((b⁻¹ * a).y), abs_nonneg ((b⁻¹ * a).z)]
    have hc : ‖(a⁻¹ * b).x‖₊ = ‖(b⁻¹ * a).x‖₊ := by
      apply NNReal.coe_injective
      simp only [coe_nnnorm, Real.norm_eq_abs, inv_mul_x_aux]
      exact abs_sub_comm _ _
    rw [one_mul, gauge]
    exact le_min h1 (by rwa [hc])
  have H := MobiusHeisenberg.Heisenberg.Chain.abs_sub_le_mul_cdist (d := gauge) (K := 1) (fun a : Group => a.x)
    (fun a b => show |a.x - b.x| ≤ (1 : ℝ) * (gauge a b : ℝ) from by
      have H := hD a b
      rw [← NNReal.coe_le_coe] at H
      simpa only [NNReal.coe_mul, NNReal.coe_one, one_mul, coe_nnnorm, Real.norm_eq_abs,
        inv_mul_x_aux, abs_sub_comm] using H) g h
  change |g.x - h.x| ≤ (MobiusHeisenberg.Heisenberg.Chain.cdist gauge g h : ℝ)
  simpa only [NNReal.coe_mul, NNReal.coe_one, one_mul] using H

lemma abs_y_sub_le_cdist (g h : Group) : |g.y - h.y| ≤ cdist g h := by
  have hD : ∀ a b : Group, ‖(a⁻¹ * b).y‖₊ ≤ 1 * gauge a b := by
    intro a b
    have h1 : ‖(a⁻¹ * b).y‖₊ ≤ nrm (a⁻¹ * b) := by
      change (‖(a⁻¹ * b).y‖₊ : ℝ) ≤ (nrm (a⁻¹ * b) : ℝ)
      rw [coe_nrm]
      simp only [coe_nnnorm, Real.norm_eq_abs]
      nlinarith [abs_nonneg ((a⁻¹ * b).x), abs_nonneg ((a⁻¹ * b).z)]
    have h2 : ‖(b⁻¹ * a).y‖₊ ≤ nrm (b⁻¹ * a) := by
      change (‖(b⁻¹ * a).y‖₊ : ℝ) ≤ (nrm (b⁻¹ * a) : ℝ)
      rw [coe_nrm]
      simp only [coe_nnnorm, Real.norm_eq_abs]
      nlinarith [abs_nonneg ((b⁻¹ * a).x), abs_nonneg ((b⁻¹ * a).z)]
    have hc : ‖(a⁻¹ * b).y‖₊ = ‖(b⁻¹ * a).y‖₊ := by
      apply NNReal.coe_injective
      simp only [coe_nnnorm, Real.norm_eq_abs, inv_mul_y_aux]
      exact abs_sub_comm _ _
    rw [one_mul, gauge]
    exact le_min h1 (by rwa [hc])
  have H := MobiusHeisenberg.Heisenberg.Chain.abs_sub_le_mul_cdist (d := gauge) (K := 1) (fun a : Group => a.y)
    (fun a b => show |a.y - b.y| ≤ (1 : ℝ) * (gauge a b : ℝ) from by
      have H := hD a b
      rw [← NNReal.coe_le_coe] at H
      simpa only [NNReal.coe_mul, NNReal.coe_one, one_mul, coe_nnnorm, Real.norm_eq_abs,
        inv_mul_y_aux, abs_sub_comm] using H) g h
  change |g.y - h.y| ≤ (MobiusHeisenberg.Heisenberg.Chain.cdist gauge g h : ℝ)
  simpa only [NNReal.coe_mul, NNReal.coe_one, one_mul] using H

noncomputable def chi (x₀ s : ℝ) : ℝ := max (1 - |s - x₀|) 0

noncomputable def tau (z₀ s : ℝ) : ℝ := max (-1) (min 1 (s - z₀))

private lemma chi_nonneg (x₀ s : ℝ) : 0 ≤ chi x₀ s := by
  exact le_max_right _ _

private lemma chi_le_one (x₀ s : ℝ) : chi x₀ s ≤ 1 := by
  apply max_le
  · have := abs_nonneg (s - x₀)
    linarith
  · norm_num

private lemma chi_lip (x₀ a b : ℝ) : |chi x₀ a - chi x₀ b| ≤ |a - b| := by
  calc
    |chi x₀ a - chi x₀ b| ≤ |(1 - |a - x₀|) - (1 - |b - x₀|)| := by
      simpa only [chi, sub_zero] using abs_max_sub_max_le_abs (1 - |a - x₀|) (1 - |b - x₀|) 0
    _ = abs (|a - x₀| - |b - x₀|) := by
      rw [show (1 - |a - x₀|) - (1 - |b - x₀|) = -(|a - x₀| - |b - x₀|) by ring, abs_neg]
    _ ≤ |a - b| := by
      simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (a - x₀) (b - x₀)

private lemma chi_mul_abs_le (x₀ s : ℝ) : chi x₀ s * |s| ≤ 1 + |x₀| := by
  by_cases hc : chi x₀ s = 0
  · rw [hc, zero_mul]
    positivity
  · have hpos : 0 < chi x₀ s := lt_of_le_of_ne (chi_nonneg x₀ s) (Ne.symm hc)
    have hlt : |s - x₀| < 1 := by
      have hramp : 0 < 1 - |s - x₀| := by
        by_contra hn
        have hz : chi x₀ s = 0 := max_eq_right (le_of_not_gt hn)
        linarith
      linarith
    calc
      chi x₀ s * |s| ≤ 1 * |s| := mul_le_mul_of_nonneg_right (chi_le_one x₀ s) (abs_nonneg _)
      _ = |s| := one_mul _
      _ ≤ |s - x₀| + |x₀| := by simpa only [sub_add_cancel] using abs_add_le (s - x₀) x₀
      _ ≤ 1 + |x₀| := by linarith

private lemma abs_tau_le_one (z₀ s : ℝ) : |tau z₀ s| ≤ 1 := by
  apply abs_le.mpr
  constructor
  · exact le_max_left _ _
  · exact max_le (show (-1 : ℝ) ≤ 1 by norm_num) (min_le_left 1 (s - z₀))

private lemma tau_lip (z₀ a b : ℝ) : |tau z₀ a - tau z₀ b| ≤ |a - b| := by
  calc
    |tau z₀ a - tau z₀ b| ≤ |min 1 (a - z₀) - min 1 (b - z₀)| := by
      simpa only [tau, max_comm] using
        abs_max_sub_max_le_abs (min 1 (a - z₀)) (min 1 (b - z₀)) (-1)
    _ ≤ max |(1 : ℝ) - 1| |(a - z₀) - (b - z₀)| := abs_min_sub_min_le_max _ _ _ _
    _ = |a - b| := by
      have he : a - z₀ - (b - z₀) = a - b := by ring
      rw [he, sub_self, abs_zero]
      exact max_eq_right (abs_nonneg _)

private lemma abs_tau (z₀ s : ℝ) : |tau z₀ s| = min 1 |s - z₀| := by
  by_cases hlo : -1 ≤ s - z₀
  · by_cases hhi : s - z₀ ≤ 1
    · have ht : tau z₀ s = s - z₀ := by simp [tau, min_eq_right hhi, max_eq_right hlo]
      rw [ht, min_eq_right (abs_le.mpr ⟨hlo, hhi⟩)]
    · have hp : 1 < s - z₀ := lt_of_not_ge hhi
      have ht : tau z₀ s = 1 := by
        simp only [tau, min_eq_left hp.le, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
      have ha : 1 ≤ |s - z₀| := by
        rw [abs_of_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) hp.le)]
        exact hp.le
      rw [ht, min_eq_left ha]
      norm_num
  · have hn : s - z₀ < -1 := lt_of_not_ge hlo
    have ht : tau z₀ s = -1 := by
      simp only [tau, min_eq_right (hn.le.trans (by norm_num : (-1 : ℝ) ≤ 1)), max_eq_left hn.le]
    have ha : 1 ≤ |s - z₀| := by
      rw [abs_of_neg (hn.trans (by norm_num : (-1 : ℝ) < 0))]
      linarith
    rw [ht, min_eq_left ha]
    norm_num

noncomputable def test_f (x₀ z₀ : ℝ) (g : Group) : ℝ := chi x₀ g.x * tau z₀ g.z

private lemma abs_testF_sub_le_nrm (x₀ z₀ : ℝ) (g h : Group) :
    |test_f x₀ z₀ h - test_f x₀ z₀ g| ≤ (1 + |x₀|) * nrm (g⁻¹ * h) := by
  let C : ℝ := 1 + |x₀|
  have hC : 1 ≤ C := by dsimp [C]; have := abs_nonneg x₀; linarith
  have hc : 0 ≤ chi x₀ g.x := chi_nonneg x₀ g.x
  have ht : test_f x₀ z₀ h - test_f x₀ z₀ g =
      (chi x₀ h.x - chi x₀ g.x) * tau z₀ h.z +
        chi x₀ g.x * (tau z₀ h.z - tau z₀ g.z) := by
    dsimp [test_f]
    ring
  have hz : h.z - g.z = (g⁻¹ * h).z + g.x * (h.y - g.y) := by
    rw [inv_mul_z_aux]
    ring
  calc
    |test_f x₀ z₀ h - test_f x₀ z₀ g|
        ≤ |(chi x₀ h.x - chi x₀ g.x) * tau z₀ h.z| +
          |chi x₀ g.x * (tau z₀ h.z - tau z₀ g.z)| := by
      rw [ht]
      exact abs_add_le _ _
    _ = |chi x₀ h.x - chi x₀ g.x| * |tau z₀ h.z| +
        chi x₀ g.x * |tau z₀ h.z - tau z₀ g.z| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (chi_nonneg x₀ g.x)]
    _ ≤ |chi x₀ h.x - chi x₀ g.x| + chi x₀ g.x * |tau z₀ h.z - tau z₀ g.z| := by
      have hb : |chi x₀ h.x - chi x₀ g.x| * |tau z₀ h.z| ≤
          |chi x₀ h.x - chi x₀ g.x| := by
        calc
          _ ≤ |chi x₀ h.x - chi x₀ g.x| * 1 :=
            mul_le_mul_of_nonneg_left (abs_tau_le_one z₀ h.z) (abs_nonneg _)
          _ = _ := mul_one _
      linarith
    _ ≤ |h.x - g.x| + chi x₀ g.x * |h.z - g.z| := by
      exact add_le_add (chi_lip x₀ h.x g.x)
        (mul_le_mul_of_nonneg_left (tau_lip z₀ h.z g.z) hc)
    _ ≤ C * |h.x - g.x| + chi x₀ g.x * (|(g⁻¹ * h).z| + |g.x| * |h.y - g.y|) := by
      apply add_le_add (le_mul_of_one_le_left (abs_nonneg _) hC)
      rw [hz]
      exact mul_le_mul_of_nonneg_left (by
        simpa only [abs_mul] using abs_add_le (g⁻¹ * h).z (g.x * (h.y - g.y))) hc
    _ = C * |h.x - g.x| + chi x₀ g.x * |(g⁻¹ * h).z| +
        (chi x₀ g.x * |g.x|) * |h.y - g.y| := by ring
    _ ≤ C * |h.x - g.x| + C * |(g⁻¹ * h).z| + C * |h.y - g.y| := by
      have h₁ : chi x₀ g.x * |(g⁻¹ * h).z| ≤ C * |(g⁻¹ * h).z| :=
        mul_le_mul_of_nonneg_right ((chi_le_one x₀ g.x).trans hC) (abs_nonneg _)
      have h₂ : (chi x₀ g.x * |g.x|) * |h.y - g.y| ≤ C * |h.y - g.y| :=
        mul_le_mul_of_nonneg_right (chi_mul_abs_le x₀ g.x) (abs_nonneg _)
      exact add_le_add (add_le_add le_rfl h₁) h₂
    _ = C * nrm (g⁻¹ * h) := by
      rw [coe_nrm, inv_mul_x_aux, inv_mul_y_aux]
      dsimp [C]
      ring

private lemma abs_testF_sub_le_cdist (x₀ z₀ : ℝ) (g h : Group) :
    |test_f x₀ z₀ g - test_f x₀ z₀ h| ≤ (1 + |x₀|) * cdist g h := by
  have H := MobiusHeisenberg.Heisenberg.Chain.abs_sub_le_mul_cdist (d := gauge) (K := (1 + |x₀|).toNNReal)
    (test_f x₀ z₀) (fun a b => by
      have h₁ := abs_testF_sub_le_nrm x₀ z₀ a b
      have h₂ := abs_testF_sub_le_nrm x₀ z₀ b a
      rw [abs_sub_comm (test_f x₀ z₀ b) (test_f x₀ z₀ a)] at h₁
      rw [coe_gauge, Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 1 + |x₀|),
        mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 + |x₀|)]
      exact le_min h₁ h₂) g h
  simpa only [cdist, Real.coe_toNNReal _ (by have := abs_nonneg x₀; linarith :
    (0 : ℝ) ≤ 1 + |x₀|)] using H

/-- A small chain distance forces the central coordinates to be close, up to a factor involving the base `x`-coordinate. -/
lemma min_one_abs_z_sub_le (g h : Group) :
    min 1 |h.z - g.z| ≤ 2 * (1 + |g.x|) * cdist g h := by
  have hFh : test_f g.x h.z h = 0 := by simp [test_f, chi, tau]
  have hFg : |test_f g.x h.z g| = min 1 |h.z - g.z| := by
    unfold test_f
    have hc : chi g.x g.x = 1 := by simp [chi]
    rw [hc, one_mul, abs_tau, abs_sub_comm]
  have H := abs_testF_sub_le_cdist g.x h.z h g
  rw [hFh] at H
  simp only [zero_sub, abs_neg] at H
  rw [hFg, cdist_comm h g] at H
  have hnonneg : 0 ≤ (1 + |g.x|) * (cdist g h : ℝ) := by positivity
  nlinarith

lemma eq_of_cdist_eq_zero {g h : Group} (hd : cdist g h = 0) : g = h := by
  have Hx := abs_x_sub_le_cdist g h
  have Hy := abs_y_sub_le_cdist g h
  rw [hd] at Hx Hy
  norm_num at Hx Hy
  have hx : g.x = h.x := sub_eq_zero.mp Hx
  have hy : g.y = h.y := sub_eq_zero.mp Hy
  have Hz := min_one_abs_z_sub_le g h
  simp only [hd, NNReal.coe_zero, mul_zero] at Hz
  have hz0 : |h.z - g.z| = 0 := by
    rcases min_le_iff.mp Hz with H | H
    · norm_num at H
    · exact le_antisymm H (abs_nonneg _)
  have hz : |g.z - h.z| = 0 := by
    rw [abs_sub_comm g.z h.z]
    exact hz0
  have hzeq : g.z = h.z := sub_eq_zero.mp (abs_eq_zero.mp hz)
  exact Group.ext hx hy hzeq

end Heisenberg.Group

namespace Heisenberg.Group

lemma heis_z_smul_def (γ : MobiusHeisenberg.Heisenberg.lattice) (g : Group) : γ • g = (γ : Group) * g := rfl

lemma gauge_smul (γ : MobiusHeisenberg.Heisenberg.lattice) (g h : Group) : gauge (γ • g) (γ • h) = gauge g h := by
  rw [heis_z_smul_def, heis_z_smul_def, gauge_mul_left]

/-- Chain distance minimized over integer left translations. -/
noncomputable def qdist (g h : Group) : ℝ≥0 := MobiusHeisenberg.Heisenberg.Chain.qdist MobiusHeisenberg.Heisenberg.lattice gauge g h

lemma qdist_le_cdist (g h : Group) : qdist g h ≤ cdist g h := by
  exact MobiusHeisenberg.Heisenberg.Chain.qdist_le_cdist gauge g h

lemma qdist_self (g : Group) : qdist g g = 0 := by
  exact MobiusHeisenberg.Heisenberg.Chain.qdist_self gauge_self g

lemma qdist_comm (g h : Group) : qdist g h = qdist h g := by
  exact MobiusHeisenberg.Heisenberg.Chain.qdist_comm gauge_self gauge_comm gauge_smul g h

lemma qdist_triangle (g h k : Group) : qdist g k ≤ qdist g h + qdist h k := by
  exact MobiusHeisenberg.Heisenberg.Chain.qdist_triangle gauge_smul g h k

lemma qdist_heis_z_mul_left (γ : MobiusHeisenberg.Heisenberg.lattice) (g h : Group) :
    qdist ((γ : Group) * g) h = qdist g h := by
  change MobiusHeisenberg.Heisenberg.Chain.qdist MobiusHeisenberg.Heisenberg.lattice gauge (γ • g) h = MobiusHeisenberg.Heisenberg.Chain.qdist MobiusHeisenberg.Heisenberg.lattice gauge g h
  exact MobiusHeisenberg.Heisenberg.Chain.qdist_smul_left gauge γ g h

lemma qdist_heis_z_mul_right (γ : MobiusHeisenberg.Heisenberg.lattice) (g h : Group) :
    qdist g ((γ : Group) * h) = qdist g h := by
  change MobiusHeisenberg.Heisenberg.Chain.qdist MobiusHeisenberg.Heisenberg.lattice gauge g (γ • h) = MobiusHeisenberg.Heisenberg.Chain.qdist MobiusHeisenberg.Heisenberg.lattice gauge g h
  exact MobiusHeisenberg.Heisenberg.Chain.qdist_smul_right gauge_smul γ g h

lemma exists_cdist_lt_of_qdist_lt {g h : Group} {r : ℝ≥0} (hr : qdist g h < r) :
    ∃ γ : MobiusHeisenberg.Heisenberg.lattice, cdist ((γ : Group) * g) h < r := by
  change MobiusHeisenberg.Heisenberg.Chain.qdist MobiusHeisenberg.Heisenberg.lattice gauge g h < r at hr
  exact MobiusHeisenberg.Heisenberg.Chain.exists_cdist_lt_of_qdist_lt hr

lemma heis_z_mk_mem (a b c : ℤ) : (⟨a, b, c⟩ : Group) ∈ MobiusHeisenberg.Heisenberg.lattice := by
  exact ⟨a, b, c, rfl⟩

lemma exists_coords_of_mem_heis_z {γ : Group} (hγ : γ ∈ MobiusHeisenberg.Heisenberg.lattice) :
    (∃ a : ℤ, γ.x = a) ∧ (∃ b : ℤ, γ.y = b) ∧ (∃ c : ℤ, γ.z = c) := by
  obtain ⟨a, b, c, rfl⟩ := hγ
  exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩

private lemma int_eq_of_abs_lt {m n : ℤ} {t : ℝ} (h1 : |(m : ℝ) - t| < 1 / 2) (h2 : |(n : ℝ) - t| < 1 / 2) :
    m = n := by
  have h : |((m - n : ℤ) : ℝ)| < 1 := by
    rw [Int.cast_sub]
    calc
      |(m : ℝ) - (n : ℝ)| ≤ |(m : ℝ) - t| + |(n : ℝ) - t| := by
        calc
          |(m : ℝ) - (n : ℝ)| = |((m : ℝ) - t) + (t - (n : ℝ))| := by congr 1; ring
          _ ≤ |(m : ℝ) - t| + |t - (n : ℝ)| := abs_add_le _ _
          _ = |(m : ℝ) - t| + |(n : ℝ) - t| := by simp only [abs_sub_comm]
      _ < 1 := by linarith
  have hz : |(m - n : ℤ)| < 1 := by exact_mod_cast h
  rw [abs_lt] at hz
  omega

lemma exists_heis_z_mul_eq_of_qdist_eq_zero {g h : Group} (hd : qdist g h = 0) :
    ∃ γ : MobiusHeisenberg.Heisenberg.lattice, (γ : Group) * g = h := by
  have happrox {r : ℝ≥0} (hr : 0 < r) : ∃ γ : MobiusHeisenberg.Heisenberg.lattice, cdist ((γ : Group) * g) h < r := by
    have hlt : qdist g h < r := by rwa [hd]
    change MobiusHeisenberg.Heisenberg.Chain.qdist MobiusHeisenberg.Heisenberg.lattice gauge g h < r at hlt
    exact MobiusHeisenberg.Heisenberg.Chain.exists_cdist_lt_of_qdist_lt hlt
  have key {γ δ : MobiusHeisenberg.Heisenberg.lattice} (hγ : cdist ((γ : Group) * g) h < 1 / 4)
      (hδ : cdist ((δ : Group) * g) h < 1 / 4) : γ = δ := by
    obtain ⟨mx, hmx⟩ := (exists_coords_of_mem_heis_z γ.property).1
    obtain ⟨my, hmy⟩ := (exists_coords_of_mem_heis_z γ.property).2.1
    obtain ⟨mz, hmz⟩ := (exists_coords_of_mem_heis_z γ.property).2.2
    obtain ⟨nx, hnx⟩ := (exists_coords_of_mem_heis_z δ.property).1
    obtain ⟨ny, hny⟩ := (exists_coords_of_mem_heis_z δ.property).2.1
    obtain ⟨nz, hnz⟩ := (exists_coords_of_mem_heis_z δ.property).2.2
    have hγx := abs_x_sub_le_cdist ((γ : Group) * g) h
    have hδx := abs_x_sub_le_cdist ((δ : Group) * g) h
    have hγy := abs_y_sub_le_cdist ((γ : Group) * g) h
    have hδy := abs_y_sub_le_cdist ((δ : Group) * g) h
    rw [mul_x, hmx] at hγx
    rw [mul_x, hnx] at hδx
    rw [mul_y, hmy] at hγy
    rw [mul_y, hny] at hδy
    have hγxR : (cdist ((γ : Group) * g) h : ℝ) < 1 / 4 := by exact_mod_cast hγ
    have hδxR : (cdist ((δ : Group) * g) h : ℝ) < 1 / 4 := by exact_mod_cast hδ
    have hxint : mx = nx := int_eq_of_abs_lt (t := h.x - g.x)
      (by convert lt_of_le_of_lt hγx (lt_trans hγxR (by norm_num : (1 / 4 : ℝ) < 1 / 2)) using 1 ; ring_nf)
      (by convert lt_of_le_of_lt hδx (lt_trans hδxR (by norm_num : (1 / 4 : ℝ) < 1 / 2)) using 1 ; ring_nf)
    have hyint : my = ny := int_eq_of_abs_lt (t := h.y - g.y)
      (by convert lt_of_le_of_lt hγy (lt_trans hγxR (by norm_num : (1 / 4 : ℝ) < 1 / 2)) using 1 ; ring_nf)
      (by convert lt_of_le_of_lt hδy (lt_trans hδxR (by norm_num : (1 / 4 : ℝ) < 1 / 2)) using 1 ; ring_nf)
    have hx : (γ : Group).x = (δ : Group).x := by rwa [hmx, hnx, hxint]
    have hy : (γ : Group).y = (δ : Group).y := by rwa [hmy, hny, hyint]
    let A : Group := (γ : Group) * g
    let B : Group := (δ : Group) * g
    have hxAB : A.x = B.x := by dsimp [A, B]; simpa using hx
    have hyAB : A.y = B.y := by dsimp [A, B]; simpa using hy
    have hdAB : (cdist A B : ℝ) < 1 / 2 := by
      have H := NNReal.coe_le_coe.mpr (cdist_triangle A h B)
      have Hγ : (cdist ((γ : Group) * g) h : ℝ) < 1 / 4 := hγxR
      have Hδ : (cdist ((δ : Group) * g) h : ℝ) < 1 / 4 := hδxR
      change (cdist A B : ℝ) ≤ cdist A h + cdist h B at H
      rw [cdist_comm] at Hδ
      linarith
    have hrelx : (A⁻¹ * B).x = 0 := by rw [inv_mul_x_aux, hxAB]; ring
    have hrely : (A⁻¹ * B).y = 0 := by rw [inv_mul_y_aux, hyAB]; ring
    have hzsub : B.z - A.z = (δ : Group).z - (γ : Group).z := by
      dsimp [A, B]
      rw [hx]
      ring
    have hrelz : (A⁻¹ * B).z = (δ : Group).z - (γ : Group).z := by
      rw [inv_mul_z_aux, hxAB, hyAB, ← hzsub]
      ring
    have hd01 : cdist (1 : Group) (A⁻¹ * B) = cdist A B := by
      have H := cdist_mul_left A 1 (A⁻¹ * B)
      simpa only [mul_one, mul_inv_cancel_left] using H.symm
    have Hcentral := min_one_abs_z_sub_le (1 : Group) (A⁻¹ * B)
    have hzabs0 : |(δ : Group).z - (γ : Group).z| < 1 := by
      have hmin : min 1 |(δ : Group).z - (γ : Group).z| < 1 := by
        simp only [hrelz, one_z, sub_zero, one_x, abs_zero, add_zero, hd01] at Hcentral
        nlinarith
      rcases min_lt_iff.mp hmin with H | H
      · norm_num at H
      · exact H
    have hzabs : |(mz : ℝ) - (nz : ℝ)| < 1 := by
      rw [← hmz, ← hnz]
      simpa only [abs_sub_comm] using hzabs0
    have hi : |(mz - nz : ℤ)| < 1 := by
      exact_mod_cast hzabs
    rw [abs_lt] at hi
    have hzint : mz = nz := by omega
    have hz : (γ : Group).z = (δ : Group).z := by rwa [hmz, hnz, hzint]
    exact Subtype.ext (Group.ext hx hy hz)
  obtain ⟨γ, hγ⟩ := happrox (show (0 : ℝ≥0) < 1 / 4 by norm_num)
  have hzero : cdist ((γ : Group) * g) h = 0 := by
    apply NNReal.coe_injective
    change (cdist ((γ : Group) * g) h : ℝ) = 0
    refine le_antisymm (le_of_forall_pos_le_add ?_)
      (show (0 : ℝ) ≤ (cdist ((γ : Group) * g) h : ℝ) by positivity)
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (by linarith : 0 < ε / 2)
      (by norm_num : (0 : ℝ) < 1 / 16))
    have hnle : (1 / ((n : ℝ) + 1)) < 1 / 16 :=
      lt_of_lt_of_le hn (min_le_right _ _)
    obtain ⟨δ, hδ⟩ := happrox (r := (1 / ((n : ℝ) + 1)).toNNReal) (by positivity)
    have hδR : (cdist ((δ : Group) * g) h : ℝ) < 1 / ((n : ℝ) + 1) := by
      have H := NNReal.coe_lt_coe.mpr hδ
      simpa only [Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1))] using H
    have hδsmall : cdist ((δ : Group) * g) h < 1 / 4 := by
      apply NNReal.coe_lt_coe.mp
      norm_num
      exact lt_of_lt_of_le hδR (show (1 / ((n : ℝ) + 1)) ≤ (1 / 4 : ℝ) by linarith)
    have hδγ : δ = γ := key (γ := δ) (δ := γ) hδsmall hγ
    rw [hδγ] at hδR
    have hnε : 1 / ((n : ℝ) + 1) < ε := by
      have hh := lt_of_le_of_lt (min_le_left (ε / 2) (1 / 16)) (by linarith : ε / 2 < ε)
      exact lt_trans hn hh
    simpa only [zero_add] using (le_of_lt hδR).trans hnε.le
  exact ⟨γ, eq_of_cdist_eq_zero hzero⟩

lemma qdist_eq_zero_iff {g h : Group} : qdist g h = 0 ↔ ∃ γ : MobiusHeisenberg.Heisenberg.lattice, (γ : Group) * g = h := by
  constructor
  · exact exists_heis_z_mul_eq_of_qdist_eq_zero
  · rintro ⟨γ, rfl⟩
    rw [qdist_heis_z_mul_right, qdist_self]

end Heisenberg.Group

namespace Heisenberg.Nilmanifold

@[elab_as_elim]
lemma ind_mk {p : MobiusHeisenberg.Heisenberg.Nilmanifold → Prop} (h : ∀ g, p (mk g)) (y : MobiusHeisenberg.Heisenberg.Nilmanifold) : p y := by
  exact Quotient.inductionOn y h

lemma mk_eq_mk_iff_exists_heis_z {g h : MobiusHeisenberg.Heisenberg.Group} : mk g = mk h ↔ ∃ γ : MobiusHeisenberg.Heisenberg.lattice, (γ : MobiusHeisenberg.Heisenberg.Group) * g = h := by
  constructor
  · intro H
    have hm := MobiusHeisenberg.Heisenberg.Nilmanifold.mk_eq_mk_iff_mul_inv_mem.mp H
    refine ⟨⟨h * g⁻¹, hm⟩, ?_⟩
    simp
  · rintro ⟨γ, rfl⟩
    apply Quotient.sound
    change QuotientGroup.rightRel MobiusHeisenberg.Heisenberg.lattice g ((γ : MobiusHeisenberg.Heisenberg.Group) * g)
    rw [QuotientGroup.rightRel_apply]
    simp

lemma mk_heis_z_mul (γ : MobiusHeisenberg.Heisenberg.lattice) (g : MobiusHeisenberg.Heisenberg.Group) : mk ((γ : MobiusHeisenberg.Heisenberg.Group) * g) = mk g := by
  apply Quotient.sound
  change QuotientGroup.rightRel MobiusHeisenberg.Heisenberg.lattice ((γ : MobiusHeisenberg.Heisenberg.Group) * g) g
  rw [QuotientGroup.rightRel_apply]
  simp

/-- Quotient distance induced by `Group.qdist`. -/
noncomputable def ndist (y y' : MobiusHeisenberg.Heisenberg.Nilmanifold) : ℝ≥0 :=
  Quotient.liftOn₂ (s₁ := QuotientGroup.rightRel MobiusHeisenberg.Heisenberg.lattice) (s₂ := QuotientGroup.rightRel MobiusHeisenberg.Heisenberg.lattice)
    y y' MobiusHeisenberg.Heisenberg.Group.qdist (by
      intro a₁ b₁ a₂ b₂ ha hb
      change QuotientGroup.rightRel MobiusHeisenberg.Heisenberg.lattice a₁ a₂ at ha
      change QuotientGroup.rightRel MobiusHeisenberg.Heisenberg.lattice b₁ b₂ at hb
      rw [QuotientGroup.rightRel_apply] at ha hb
      let γa : MobiusHeisenberg.Heisenberg.lattice := ⟨a₂ * a₁⁻¹, ha⟩
      let γb : MobiusHeisenberg.Heisenberg.lattice := ⟨b₂ * b₁⁻¹, hb⟩
      have ea : a₂ = (γa : MobiusHeisenberg.Heisenberg.Group) * a₁ := by simp [γa]
      have eb : b₂ = (γb : MobiusHeisenberg.Heisenberg.Group) * b₁ := by simp [γb]
      change MobiusHeisenberg.Heisenberg.Group.qdist a₁ b₁ =
        MobiusHeisenberg.Heisenberg.Group.qdist a₂ b₂
      calc
        MobiusHeisenberg.Heisenberg.Group.qdist a₁ b₁ =
            MobiusHeisenberg.Heisenberg.Group.qdist
              ((γa : MobiusHeisenberg.Heisenberg.Group) * a₁)
              ((γb : MobiusHeisenberg.Heisenberg.Group) * b₁) := by
          rw [MobiusHeisenberg.Heisenberg.Group.qdist_heis_z_mul_left,
            MobiusHeisenberg.Heisenberg.Group.qdist_heis_z_mul_right]
        _ = MobiusHeisenberg.Heisenberg.Group.qdist a₂ b₂ := by rw [ea, eb])

@[simp] lemma ndist_mk (g h : MobiusHeisenberg.Heisenberg.Group) : ndist (mk g) (mk h) = MobiusHeisenberg.Heisenberg.Group.qdist g h := rfl

lemma ndist_self (y : MobiusHeisenberg.Heisenberg.Nilmanifold) : ndist y y = 0 := by
  induction y using Quotient.inductionOn with
  | h g => exact MobiusHeisenberg.Heisenberg.Group.qdist_self g

lemma ndist_comm (y y' : MobiusHeisenberg.Heisenberg.Nilmanifold) : ndist y y' = ndist y' y := by
  induction y using Quotient.inductionOn with
  | h g =>
    induction y' using Quotient.inductionOn with
    | h h => exact MobiusHeisenberg.Heisenberg.Group.qdist_comm g h

lemma ndist_triangle (y₁ y₂ y₃ : MobiusHeisenberg.Heisenberg.Nilmanifold) : ndist y₁ y₃ ≤ ndist y₁ y₂ + ndist y₂ y₃ := by
  induction y₁ using Quotient.inductionOn with
  | h g =>
    induction y₂ using Quotient.inductionOn with
    | h k =>
      induction y₃ using Quotient.inductionOn with
      | h l => exact MobiusHeisenberg.Heisenberg.Group.qdist_triangle g k l

lemma ndist_eq_zero_iff {y y' : MobiusHeisenberg.Heisenberg.Nilmanifold} : ndist y y' = 0 ↔ y = y' := by
  constructor
  · intro H
    induction y using Quotient.inductionOn with
    | h g =>
      induction y' using Quotient.inductionOn with
      | h k =>
        change MobiusHeisenberg.Heisenberg.Group.qdist g k = 0 at H
        obtain ⟨γ, hγ⟩ := MobiusHeisenberg.Heisenberg.Group.exists_heis_z_mul_eq_of_qdist_eq_zero H
        change mk g = mk k
        rw [← hγ, mk_heis_z_mul]
  · rintro rfl
    exact ndist_self y

end Heisenberg.Nilmanifold

end MobiusHeisenberg
