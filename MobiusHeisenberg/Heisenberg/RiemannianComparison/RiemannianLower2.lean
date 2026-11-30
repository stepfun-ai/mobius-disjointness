import MobiusHeisenberg.Heisenberg.RiemannianComparison.RiemannianUpper

open scoped NNReal Topology Matrix ContDiff MobiusHeisenberg.Heisenberg.Metric
open Set Filter Matrix

namespace MobiusHeisenberg.Heisenberg.Riemannian

open MobiusHeisenberg.Heisenberg.Group MobiusHeisenberg.Heisenberg.Nilmanifold MobiusHeisenberg.Heisenberg.Metric

variable {B : Matrix (Fin 3) (Fin 3) ℝ} {κ M : ℝ}

lemma abs_sub_le_integral_abs_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {a b : ℝ} (hab : a ≤ b) :
    |f b - f a| ≤ ∫ t in a..b, |deriv f t| := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hcd : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hi : IntervalIntegrable (fun t => |deriv f t|) MeasureTheory.volume a b :=
    hcd.abs.intervalIntegrable a b
  have hh := norm_sub_le_integral_of_norm_deriv_le_of_le (f := f) (B := fun t => |deriv f t|)
    hab hf.continuous.continuousOn (fun t ht => (hd t).differentiableWithinAt)
    (by filter_upwards [] with t ht; simp [Real.norm_eq_abs]) hi
  simpa [Real.norm_eq_abs] using hh

lemma abs_sub_le_const_mul_sub {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {a b C : ℝ}
    (hab : a ≤ b) (_hC : 0 ≤ C) (hbound : ∀ t ∈ Set.Icc a b, |deriv f t| ≤ C) :
    |f b - f a| ≤ C * (b - a) := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hi : IntervalIntegrable (fun _ : ℝ => C) MeasureTheory.volume a b :=
    continuous_const.intervalIntegrable a b
  have hh := norm_sub_le_integral_of_norm_deriv_le_of_le (f := f) (B := fun _ => C)
    hab hf.continuous.continuousOn (fun t ht => (hd t).differentiableWithinAt)
    (by
      filter_upwards [] with t ht
      simpa [Real.norm_eq_abs] using hbound t ⟨ht.1.le, ht.2.le⟩) hi
  simpa [Real.norm_eq_abs, intervalIntegral.integral_const, mul_comm] using hh

lemma gauge_le_integral_l1_speed_add {γ : ℝ → MobiusHeisenberg.Heisenberg.Group} (hγ : IsC1Path γ)
    {a b Cx Cy : ℝ} (hCx : 0 ≤ Cx) (_hCy : 0 ≤ Cy)
    (hx : ∀ t ∈ Set.Icc (0 : ℝ) 1, |deriv (fun s => (γ s).x) t| ≤ Cx)
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) 1, |deriv (fun s => (γ s).y) t| ≤ Cy)
    (ha0 : a ∈ Set.Icc (0 : ℝ) 1) (hb0 : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :
    (MobiusHeisenberg.Heisenberg.Group.gauge (γ a) (γ b) : ℝ) ≤
      (∫ t in a..b, l1norm (MobiusHeisenberg.Heisenberg.Group.velocity γ t)) + Cx * Cy * (b - a) ^ 2 / 2 := by
  let x : ℝ → ℝ := fun t => (γ t).x
  let y : ℝ → ℝ := fun t => (γ t).y
  let z : ℝ → ℝ := fun t => (γ t).z
  let v : ℝ → ℝ := fun t => deriv z t - x t * deriv y t
  have hxc : Continuous x := hγ.1.continuous
  have hyc : Continuous y := hγ.2.1.continuous
  have hzc : Continuous z := hγ.2.2.continuous
  have hdxc : Continuous (deriv x) := hγ.1.continuous_deriv (by norm_num)
  have hdyc : Continuous (deriv y) := hγ.2.1.continuous_deriv (by norm_num)
  have hdzc : Continuous (deriv z) := hγ.2.2.continuous_deriv (by norm_num)
  have hxi : IntervalIntegrable (fun t => |deriv x t|) MeasureTheory.volume a b := hdxc.abs.intervalIntegrable a b
  have hyi : IntervalIntegrable (fun t => |deriv y t|) MeasureTheory.volume a b := hdyc.abs.intervalIntegrable a b
  have hxyi : IntervalIntegrable (fun t => x t * deriv y t) MeasureTheory.volume a b :=
    (hxc.mul hdyc).intervalIntegrable a b
  have hvi : IntervalIntegrable v MeasureTheory.volume a b := (hdzc.sub (hxc.mul hdyc)).intervalIntegrable a b
  have hvia : IntervalIntegrable (fun t => |v t|) MeasureTheory.volume a b :=
    (hdzc.sub (hxc.mul hdyc)).abs.intervalIntegrable a b
  have hzFTC : (∫ t in a..b, deriv z t) = z b - z a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f' := deriv z) (fun t ht => (hγ.2.2.differentiable (by norm_num) t).hasDerivAt)
    exact hdzc.intervalIntegrable a b
  have hvFTC : (∫ t in a..b, v t) = (z b - z a) - ∫ t in a..b, x t * deriv y t := by
    calc
      (∫ t in a..b, v t) = ∫ t in a..b, (deriv z t - x t * deriv y t) := rfl
      _ = (∫ t in a..b, deriv z t) - ∫ t in a..b, x t * deriv y t :=
        intervalIntegral.integral_sub (hdzc.intervalIntegrable a b) hxyi
      _ = _ := by rw [hzFTC]
  let E : ℝ → ℝ := fun t => (x a - x t) * deriv y t
  have hyFTC : (∫ t in a..b, deriv y t) = y b - y a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f' := deriv y) (fun t ht => (hγ.2.1.differentiable (by norm_num) t).hasDerivAt)
    exact hdyc.intervalIntegrable a b
  have hEi : IntervalIntegrable E MeasureTheory.volume a b :=
    ((continuous_const.sub hxc).mul hdyc).intervalIntegrable a b
  have hEint : (∫ t in a..b, E t) = x a * (y b - y a) - ∫ t in a..b, x t * deriv y t := by
    calc
      (∫ t in a..b, E t) = ∫ t in a..b, (x a * deriv y t - x t * deriv y t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        dsimp [E]
        ring
      _ = x a * (∫ t in a..b, deriv y t) - ∫ t in a..b, x t * deriv y t := by
        rw [intervalIntegral.integral_sub
          (f := fun t => x a * deriv y t) (g := fun t => x t * deriv y t)
          ((continuous_const.mul hdyc).intervalIntegrable a b) hxyi,
          intervalIntegral.integral_const_mul]
      _ = _ := by rw [hyFTC]
  have hEbound : ∀ t ∈ Set.Icc a b, |E t| ≤ Cx * Cy * (t - a) := by
    intro t ht
    have hat : a ≤ t := ht.1
    have hxt : |x t - x a| ≤ Cx * (t - a) := by
      apply abs_sub_le_const_mul_sub hγ.1 hat hCx
      intro u hu
      apply hx u
      exact ⟨ha0.1.trans hu.1, hu.2.trans (ht.2.trans hb0.2)⟩
    have hyt : |deriv y t| ≤ Cy := by
      apply hy t
      exact ⟨ha0.1.trans ht.1, ht.2.trans hb0.2⟩
    dsimp [E]
    rw [abs_mul]
    calc
      |x a - x t| * |deriv y t| ≤ (Cx * (t - a)) * Cy :=
        mul_le_mul (by simpa [abs_sub_comm] using hxt) hyt (abs_nonneg _) (by positivity)
      _ = Cx * Cy * (t - a) := by ring
  have hEintbound : |∫ t in a..b, E t| ≤ Cx * Cy * (b - a) ^ 2 / 2 := by
    calc
      |∫ t in a..b, E t| ≤ ∫ t in a..b, |E t| := by
        simpa [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_of_norm_le hab
            (f := E) (g := fun t => |E t|)
            (by filter_upwards [] with t ht; simp [Real.norm_eq_abs])
            hEi.abs
      _ ≤ ∫ t in a..b, Cx * Cy * (t - a) := by
        apply intervalIntegral.integral_mono_on hab
          hEi.abs
          ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a b)
        exact hEbound
      _ = Cx * Cy * (b - a) ^ 2 / 2 := by
        rw [intervalIntegral.integral_const_mul]
        have hpoly : (∫ t in a..b, (t - a)) = (b - a) ^ 2 / 2 := by
          rw [intervalIntegral.integral_sub (f := fun t : ℝ => t) (g := fun _ : ℝ => a)
            (continuous_id.intervalIntegrable a b) (continuous_const.intervalIntegrable a b), integral_id]
          simp only [intervalIntegral.integral_const, smul_eq_mul]
          field_simp
          ring
        rw [hpoly]
        ring
  have hcentral : (z b - z a) - x a * (y b - y a) =
      (∫ t in a..b, v t) - ∫ t in a..b, E t := by
    rw [hvFTC, hEint]
    ring
  have hdx := abs_sub_le_integral_abs_deriv hγ.1 hab
  have hdy := abs_sub_le_integral_abs_deriv hγ.2.1 hab
  have hvint : |∫ t in a..b, v t| ≤ ∫ t in a..b, |v t| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le hab
        (f := v) (g := fun t => |v t|)
        (by filter_upwards [] with t ht; simp [Real.norm_eq_abs])
        hvia
  have hsumint : (∫ t in a..b, l1norm (MobiusHeisenberg.Heisenberg.Group.velocity γ t)) =
      (∫ t in a..b, |deriv x t|) + (∫ t in a..b, |deriv y t|) + (∫ t in a..b, |v t|) := by
    change (∫ t in a..b, (|deriv x t| + |deriv y t| + |deriv z t - x t * deriv y t|)) = _
    rw [intervalIntegral.integral_add (hxi.add hyi) hvia,
      intervalIntegral.integral_add hxi hyi]
  have hg0 := MobiusHeisenberg.Heisenberg.Group.gauge_le_nrm (γ a) (γ b)
  have hg : (MobiusHeisenberg.Heisenberg.Group.gauge (γ a) (γ b) : ℝ) ≤ (MobiusHeisenberg.Heisenberg.Group.nrm ((γ a)⁻¹ * γ b) : ℝ) := by
    exact_mod_cast hg0
  rw [MobiusHeisenberg.Heisenberg.Group.coe_nrm] at hg
  have hex : ((γ a)⁻¹ * γ b).x = (γ b).x - (γ a).x := by simp; ring
  have hey : ((γ a)⁻¹ * γ b).y = (γ b).y - (γ a).y := by simp; ring
  have hez : ((γ a)⁻¹ * γ b).z = (γ b).z - (γ a).z - (γ a).x * ((γ b).y - (γ a).y) := by simp; ring
  rw [hex, hey, hez] at hg
  have hcent : |(γ b).z - (γ a).z - (γ a).x * ((γ b).y - (γ a).y)| ≤
      (∫ t in a..b, |v t|) + Cx * Cy * (b - a) ^ 2 / 2 := by
    rw [hcentral]
    exact (abs_sub _ _).trans (add_le_add hvint hEintbound)
  change (MobiusHeisenberg.Heisenberg.Group.gauge (γ a) (γ b) : ℝ) ≤ _
  calc
    (MobiusHeisenberg.Heisenberg.Group.gauge (γ a) (γ b) : ℝ) ≤
        |(γ b).x - (γ a).x| + |(γ b).y - (γ a).y| +
          |(γ b).z - (γ a).z - (γ a).x * ((γ b).y - (γ a).y)| := hg
    _ ≤ ((∫ t in a..b, |deriv x t|) + (∫ t in a..b, |deriv y t|) +
          (∫ t in a..b, |v t|)) + Cx * Cy * (b - a) ^ 2 / 2 := by
      change |x b - x a| + |y b - y a| + _ ≤ _
      nlinarith [hdx, hdy, hcent]
    _ = _ := by rw [hsumint]

lemma continuous_l1_speed_aux {γ : ℝ → MobiusHeisenberg.Heisenberg.Group} (hγ : IsC1Path γ) :
    Continuous (fun t => l1norm (MobiusHeisenberg.Heisenberg.Group.velocity γ t)) :=
  continuous_l1norm.comp (continuous_velocity hγ.1 hγ.2.1 hγ.2.2)

lemma exists_deriv_bounds {γ : ℝ → MobiusHeisenberg.Heisenberg.Group} (hγ : IsC1Path γ) :
    ∃ Cx Cy : ℝ, 0 ≤ Cx ∧ 0 ≤ Cy ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |deriv (fun s => (γ s).x) t| ≤ Cx) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |deriv (fun s => (γ s).y) t| ≤ Cy) := by
  have hx : Continuous (fun t => |deriv (fun s => (γ s).x) t|) :=
    (hγ.1.continuous_deriv (by norm_num)).abs
  have hy : Continuous (fun t => |deriv (fun s => (γ s).y) t|) :=
    (hγ.2.1.continuous_deriv (by norm_num)).abs
  obtain ⟨Cx, hCx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx.continuousOn
  obtain ⟨Cy, hCy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy.continuousOn
  refine ⟨max Cx 0, max Cy 0, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · intro t ht
    simpa [Real.norm_eq_abs] using (hCx t ht).trans (le_max_left Cx 0)
  · intro t ht
    simpa [Real.norm_eq_abs] using (hCy t ht).trans (le_max_left Cy 0)

lemma cdist_le_integral_add_sum_sq {γ : ℝ → MobiusHeisenberg.Heisenberg.Group} (hγ : IsC1Path γ)
    (n : ℕ) (t : ℕ → ℝ) (C : ℝ)
    (hlocal : ∀ i < n, (MobiusHeisenberg.Heisenberg.Group.cdist (γ (t i)) (γ (t (i + 1))) : ℝ) ≤
      (∫ u in t i..t (i + 1), l1norm (MobiusHeisenberg.Heisenberg.Group.velocity γ u)) + C * (t (i + 1) - t i) ^ 2) :
    (MobiusHeisenberg.Heisenberg.Group.cdist (γ (t 0)) (γ (t n)) : ℝ) ≤
      (∫ u in t 0..t n, l1norm (MobiusHeisenberg.Heisenberg.Group.velocity γ u)) +
        C * ∑ i ∈ Finset.range n, (t (i + 1) - t i) ^ 2 := by
  have hcont := continuous_l1_speed_aux hγ
  induction n with
  | zero => simp [MobiusHeisenberg.Heisenberg.Group.cdist_self]
  | succ n ih =>
      have hstep := hlocal n (Nat.lt_succ_self n)
      have htri := MobiusHeisenberg.Heisenberg.Group.cdist_triangle (γ (t 0)) (γ (t n)) (γ (t (n + 1)))
      have hsumint : (∫ u in t 0..t (n + 1), l1norm (MobiusHeisenberg.Heisenberg.Group.velocity γ u)) =
          (∫ u in t 0..t n, l1norm (MobiusHeisenberg.Heisenberg.Group.velocity γ u)) +
            ∫ u in t n..t (n + 1), l1norm (MobiusHeisenberg.Heisenberg.Group.velocity γ u) := by
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
      calc
        (MobiusHeisenberg.Heisenberg.Group.cdist (γ (t 0)) (γ (t (n + 1))) : ℝ) ≤
            (MobiusHeisenberg.Heisenberg.Group.cdist (γ (t 0)) (γ (t n)) : ℝ) +
              (MobiusHeisenberg.Heisenberg.Group.cdist (γ (t n)) (γ (t (n + 1))) : ℝ) := by exact_mod_cast htri
        _ ≤ ((∫ u in t 0..t n, l1norm (MobiusHeisenberg.Heisenberg.Group.velocity γ u)) +
              C * ∑ i ∈ Finset.range n, (t (i + 1) - t i) ^ 2) +
            ((∫ u in t n..t (n + 1), l1norm (MobiusHeisenberg.Heisenberg.Group.velocity γ u)) +
              C * (t (n + 1) - t n) ^ 2) := add_le_add (ih (fun i hi => hlocal i (Nat.lt_trans hi (Nat.lt_succ_self n)))) hstep
        _ = _ := by
          rw [hsumint, Finset.sum_range_succ]
          ring

lemma cdist_le_integral_l1_speed {γ : ℝ → MobiusHeisenberg.Heisenberg.Group} (hγ : IsC1Path γ) {g h : MobiusHeisenberg.Heisenberg.Group}
    (h0 : γ 0 = g) (h1 : γ 1 = h) : (MobiusHeisenberg.Heisenberg.Group.cdist g h : ℝ) ≤
      ∫ u in (0 : ℝ)..1, l1norm (MobiusHeisenberg.Heisenberg.Group.velocity γ u) := by
  obtain ⟨Cx, Cy, hCx0, hCy0, hCx, hCy⟩ := exists_deriv_bounds hγ
  let C : ℝ := Cx * Cy / 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (C / ε)
  have hn0 : 0 < n := by
    have hnr : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (div_nonneg hC hε.le) hn
    exact_mod_cast hnr
  let t : ℕ → ℝ := fun i => (i : ℝ) / (n : ℝ)
  have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn0)
  have ht : Monotone t := by
    intro i j hij
    exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg n)
  have ht0 : t 0 = 0 := by simp [t]
  have htn : t n = 1 := by simp [t, hnne]
  have hlocal : ∀ i < n, (MobiusHeisenberg.Heisenberg.Group.cdist (γ (t i)) (γ (t (i + 1))) : ℝ) ≤
      (∫ u in t i..t (i + 1), l1norm (MobiusHeisenberg.Heisenberg.Group.velocity γ u)) +
        C * (t (i + 1) - t i) ^ 2 := by
    intro i hi
    have hi_le : i ≤ n := Nat.le_of_lt hi
    have ht_i : t i ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · apply (div_le_one (Nat.cast_pos.mpr hn0)).mpr
        exact_mod_cast hi_le
    have ht_succ : t (i + 1) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · apply (div_le_one (Nat.cast_pos.mpr hn0)).mpr
        exact_mod_cast Nat.succ_le_of_lt hi
    have hg := gauge_le_integral_l1_speed_add hγ hCx0 hCy0 hCx hCy ht_i ht_succ (ht (Nat.le_succ i))
    have hcd : (MobiusHeisenberg.Heisenberg.Group.cdist (γ (t i)) (γ (t (i + 1))) : ℝ) ≤
        (MobiusHeisenberg.Heisenberg.Group.gauge (γ (t i)) (γ (t (i + 1))) : ℝ) := by
      exact_mod_cast MobiusHeisenberg.Heisenberg.Group.cdist_le_gauge _ _
    exact hcd.trans (by
      convert hg using 1; dsimp [C]; ring)
  have hmain := cdist_le_integral_add_sum_sq hγ n t C hlocal
  have hwidth : ∑ i ∈ Finset.range n, (t (i + 1) - t i) ^ 2 = (n : ℝ) * ((n : ℝ)⁻¹) ^ 2 := by
    calc
      (∑ i ∈ Finset.range n, (t (i + 1) - t i) ^ 2) =
          ∑ _i ∈ Finset.range n, ((n : ℝ)⁻¹) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [t]
        push_cast
        field_simp
        ring
      _ = (n : ℝ) * ((n : ℝ)⁻¹) ^ 2 := by simp
  rw [ht0, htn, h0, h1, hwidth] at hmain
  have hCn : C / (n : ℝ) < ε := by
    apply (div_lt_iff₀ (Nat.cast_pos.mpr hn0)).mpr
    have hh := (div_lt_iff₀ hε).mp hn
    nlinarith
  have hnan : (n : ℝ) * ((n : ℝ)⁻¹) ^ 2 = (n : ℝ)⁻¹ := by
    field_simp
  rw [hnan, ← div_eq_mul_inv] at hmain
  exact hmain.trans (by linarith)

lemma metric_bounds_kappa_pos (hB : MobiusHeisenberg.Heisenberg.Group.MetricBounds B κ M) : 0 < κ := by
  by_contra hnot
  have hκ : κ = 0 := le_antisymm (le_of_not_gt hnot) hB.κ_nonneg
  have hl := hB.lower (Pi.single (0 : Fin 3) (1 : ℝ))
  rw [hκ, zero_mul] at hl
  norm_num [Pi.single_apply] at hl

lemma cdist_le_mul_rdist (hB : MobiusHeisenberg.Heisenberg.Group.MetricBounds B κ M) (g h : MobiusHeisenberg.Heisenberg.Group) :
    (MobiusHeisenberg.Heisenberg.Group.cdist g h : ℝ) ≤ κ * MobiusHeisenberg.Heisenberg.Group.riemannian_distance B g h := by
  have hκ : 0 < κ := metric_bounds_kappa_pos hB
  have hC : (MobiusHeisenberg.Heisenberg.Group.cdist g h : ℝ) / κ ≤ MobiusHeisenberg.Heisenberg.Group.riemannian_distance B g h := by
    apply le_csInf (path_lengths_nonempty g h)
    intro r hr
    rcases hr with ⟨γ, hγx, hγy, hγz, hγ0, hγ1, rfl⟩
    have hγ : IsC1Path γ := ⟨hγx, hγy, hγz⟩
    have hpath := cdist_le_integral_l1_speed hγ hγ0 hγ1
    have hpoint : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        l1norm (MobiusHeisenberg.Heisenberg.Group.velocity γ t) ≤ κ * MobiusHeisenberg.Heisenberg.Group.speed B γ t := by
      intro t ht
      exact hB.lower (MobiusHeisenberg.Heisenberg.Group.velocity γ t)
    have hint : (∫ t in (0 : ℝ)..1, l1norm (MobiusHeisenberg.Heisenberg.Group.velocity γ t)) ≤
        κ * MobiusHeisenberg.Heisenberg.Group.path_length B γ := by
      have hc := continuous_l1_speed_aux hγ
      have hs := continuous_speed (B := B) hγx hγy hγz
      calc
        (∫ t in (0 : ℝ)..1, l1norm (MobiusHeisenberg.Heisenberg.Group.velocity γ t)) ≤
            ∫ t in (0 : ℝ)..1, κ * MobiusHeisenberg.Heisenberg.Group.speed B γ t := by
          apply intervalIntegral.integral_mono_on (by norm_num)
            (hc.intervalIntegrable _ _) ((continuous_const.mul hs).intervalIntegrable _ _)
          intro t ht
          exact hB.lower (MobiusHeisenberg.Heisenberg.Group.velocity γ t)
        _ = κ * MobiusHeisenberg.Heisenberg.Group.path_length B γ := by
          rw [intervalIntegral.integral_const_mul]
          rfl
    exact (div_le_iff₀ hκ).mpr (by simpa [mul_comm] using hpath.trans hint)
  have hm := mul_le_mul_of_nonneg_left hC hκ.le
  simpa only [mul_div_cancel₀ _ hκ.ne'] using hm

lemma quotient_rdist_nonneg (p q : MobiusHeisenberg.Heisenberg.Nilmanifold) : 0 ≤ MobiusHeisenberg.Heisenberg.Nilmanifold.riemannian_distance B p q := by
  apply Real.sInf_nonneg
  intro r hr
  rcases hr with ⟨g, h, hg, hh, rfl⟩
  exact rdist_nonneg g h

lemma quotient_dist_le_mul_rdist (hB : MobiusHeisenberg.Heisenberg.Group.MetricBounds B κ M) (p q : MobiusHeisenberg.Heisenberg.Nilmanifold) :
    dist p q ≤ max 1 κ * MobiusHeisenberg.Heisenberg.Nilmanifold.riemannian_distance B p q := by
  let C : ℝ := max 1 κ
  have hκC : κ ≤ C := le_max_right _ _
  have hκ : 0 < κ := metric_bounds_kappa_pos hB
  induction p using MobiusHeisenberg.Heisenberg.Nilmanifold.ind_mk with
  | h g =>
    induction q using MobiusHeisenberg.Heisenberg.Nilmanifold.ind_mk with
    | h h' =>
      change dist (MobiusHeisenberg.Heisenberg.Nilmanifold.mk g) (MobiusHeisenberg.Heisenberg.Nilmanifold.mk h') ≤ C * MobiusHeisenberg.Heisenberg.Nilmanifold.riemannian_distance B (MobiusHeisenberg.Heisenberg.Nilmanifold.mk g) (MobiusHeisenberg.Heisenberg.Nilmanifold.mk h')
      rw [MobiusHeisenberg.Heisenberg.Metric.dist_heis_nil, MobiusHeisenberg.Heisenberg.Nilmanifold.ndist_mk]
      have hne : (MobiusHeisenberg.Heisenberg.Nilmanifold.rep_dists B (MobiusHeisenberg.Heisenberg.Nilmanifold.mk g) (MobiusHeisenberg.Heisenberg.Nilmanifold.mk h')).Nonempty := by
        exact ⟨MobiusHeisenberg.Heisenberg.Group.riemannian_distance B g h', g, h', rfl, rfl, rfl⟩
      have hdiv : (MobiusHeisenberg.Heisenberg.Group.qdist g h' : ℝ) / κ ≤
          MobiusHeisenberg.Heisenberg.Nilmanifold.riemannian_distance B (MobiusHeisenberg.Heisenberg.Nilmanifold.mk g) (MobiusHeisenberg.Heisenberg.Nilmanifold.mk h') := by
        apply le_csInf hne
        intro r hr
        rcases hr with ⟨a, b, ha, hb, rfl⟩
        have heq : MobiusHeisenberg.Heisenberg.Group.qdist g h' = MobiusHeisenberg.Heisenberg.Group.qdist a b := by
          calc
            MobiusHeisenberg.Heisenberg.Group.qdist g h' = MobiusHeisenberg.Heisenberg.Nilmanifold.ndist (MobiusHeisenberg.Heisenberg.Nilmanifold.mk g) (MobiusHeisenberg.Heisenberg.Nilmanifold.mk h') := rfl
            _ = MobiusHeisenberg.Heisenberg.Nilmanifold.ndist (MobiusHeisenberg.Heisenberg.Nilmanifold.mk a) (MobiusHeisenberg.Heisenberg.Nilmanifold.mk b) := by rw [ha, hb]
            _ = MobiusHeisenberg.Heisenberg.Group.qdist a b := rfl
        have hq : (MobiusHeisenberg.Heisenberg.Group.qdist g h' : ℝ) ≤ (MobiusHeisenberg.Heisenberg.Group.qdist a b : ℝ) := by exact_mod_cast heq.le
        have hqc : (MobiusHeisenberg.Heisenberg.Group.qdist a b : ℝ) ≤ (MobiusHeisenberg.Heisenberg.Group.cdist a b : ℝ) := by
          exact_mod_cast MobiusHeisenberg.Heisenberg.Group.qdist_le_cdist a b
        have hlow := cdist_le_mul_rdist hB a b
        exact (div_le_iff₀ hκ).mpr (by simpa [mul_comm] using hq.trans (hqc.trans hlow))
      have hm := mul_le_mul_of_nonneg_left hdiv hκ.le
      have hqm : (MobiusHeisenberg.Heisenberg.Group.qdist g h' : ℝ) ≤ κ * MobiusHeisenberg.Heisenberg.Nilmanifold.riemannian_distance B (MobiusHeisenberg.Heisenberg.Nilmanifold.mk g) (MobiusHeisenberg.Heisenberg.Nilmanifold.mk h') := by
        simpa only [mul_div_cancel₀ _ hκ.ne'] using hm
      exact hqm.trans (mul_le_mul_of_nonneg_right hκC (quotient_rdist_nonneg _ _))

lemma dist_le_mul_dist_ty_aux (hB : MobiusHeisenberg.Heisenberg.Group.MetricBounds B κ M)
    (p q : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold) : dist p q ≤ max 1 κ * MobiusHeisenberg.Heisenberg.Metric.circle_nilmanifold_distance B p q := by
  rcases p with ⟨t, y⟩
  rcases q with ⟨t', y'⟩
  let C : ℝ := max 1 κ
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC : 0 ≤ C := by linarith
  have hy := quotient_dist_le_mul_rdist hB y y'
  have ht : dist t t' ≤ C * dist t t' := by
    nlinarith [mul_nonneg hC (dist_nonneg : 0 ≤ dist t t')]
  change max (dist t t') (dist y y') ≤ C * max (dist t t') (MobiusHeisenberg.Heisenberg.Nilmanifold.riemannian_distance B y y')
  apply max_le
  · exact ht.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hC)
  · exact hy.trans (by
      change C * MobiusHeisenberg.Heisenberg.Nilmanifold.riemannian_distance B y y' ≤ C * max (dist t t') (MobiusHeisenberg.Heisenberg.Nilmanifold.riemannian_distance B y y')
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hC)

lemma max_le_mul_dist_ytt_aux (hB : MobiusHeisenberg.Heisenberg.Group.MetricBounds B κ M) (y y' : MobiusHeisenberg.Heisenberg.Nilmanifold)
    (s s' t t' : UnitAddCircle) :
    max (dist y y') (max (dist s s') (dist t t')) ≤
      max 1 κ * MobiusHeisenberg.Heisenberg.Metric.nilmanifold_circle_sq_distance B (y, s, t) (y', s', t') := by
  let C : ℝ := max 1 κ
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC : 0 ≤ C := by linarith
  have hy := quotient_dist_le_mul_rdist hB y y'
  have hs : dist s s' ≤ C * dist s s' := by
    nlinarith [mul_nonneg hC (dist_nonneg : 0 ≤ dist s s')]
  have ht : dist t t' ≤ C * dist t t' := by
    nlinarith [mul_nonneg hC (dist_nonneg : 0 ≤ dist t t')]
  change max (dist y y') (max (dist s s') (dist t t')) ≤
    C * max (MobiusHeisenberg.Heisenberg.Nilmanifold.riemannian_distance B y y') (max (dist s s') (dist t t'))
  apply max_le
  · exact hy.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hC)
  · apply max_le
    · exact hs.trans (mul_le_mul_of_nonneg_left (by
        exact (le_max_left _ _).trans (le_max_right _ _)) hC)
    · exact ht.trans (mul_le_mul_of_nonneg_left (by
        exact (le_max_right _ _).trans (le_max_right _ _)) hC)

end MobiusHeisenberg.Heisenberg.Riemannian
