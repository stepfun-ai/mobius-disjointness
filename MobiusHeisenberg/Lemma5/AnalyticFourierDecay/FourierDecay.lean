import Mathlib

open scoped Topology NNReal ENNReal
open Set Metric Filter

namespace MobiusHeisenberg.Heisenberg.Fourier.Decay

lemma mem_eball_coe_iff_norm_lt {E : Type*} [NormedAddCommGroup E] {x : E} {r : ℝ≥0} :
    x ∈ Metric.eball (0 : E) (r : ℝ≥0∞) ↔ ‖x‖ < (r : ℝ) := by
  rw [mem_eball_zero_iff, enorm_eq_nnnorm]
  exact ENNReal.coe_lt_coe

noncomputable def complex_power_series (p : FormalMultilinearSeries ℝ ℝ ℝ) :
    FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n => (p.coeff n : ℂ))

noncomputable def complex_power_sum (p : FormalMultilinearSeries ℝ ℝ ℝ) : ℂ → ℂ :=
  (complex_power_series p).sum

lemma complex_power_series_norm (p : FormalMultilinearSeries ℝ ℝ ℝ) (n : ℕ) :
    ‖complex_power_series p n‖ = ‖p n‖ := by
  rw [complex_power_series, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real]
  exact (FormalMultilinearSeries.norm_apply_eq_norm_coef (p := p) (n := n)).symm

lemma complex_power_series_radius (p : FormalMultilinearSeries ℝ ℝ ℝ) :
    (complex_power_series p).radius = p.radius := by
  apply le_antisymm
  · apply ENNReal.le_of_forall_nnreal_lt
    intro r hr
    apply p.le_radius_of_summable_norm
    simpa only [complex_power_series_norm] using
      (complex_power_series p).summable_norm_mul_pow hr
  · apply ENNReal.le_of_forall_nnreal_lt
    intro r hr
    apply (complex_power_series p).le_radius_of_summable_norm
    simpa only [complex_power_series_norm] using p.summable_norm_mul_pow hr

lemma complex_power_series_apply (p : FormalMultilinearSeries ℝ ℝ ℝ) (z : ℂ) (n : ℕ) :
    complex_power_series p n (fun _ : Fin n => z) = (p.coeff n : ℂ) * z ^ n := by
  rw [complex_power_series, FormalMultilinearSeries.ofScalars_apply_eq]
  simp

lemma complex_power_series_of_real_apply (p : FormalMultilinearSeries ℝ ℝ ℝ) (y : ℝ) (n : ℕ) :
    complex_power_series p n (fun _ : Fin n => (y : ℂ)) =
      (p n (fun _ : Fin n => y) : ℂ) := by
  rw [complex_power_series_apply]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul]
  congr 1
  rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff]
  simp [mul_comm]

lemma exists_complex_power_series_of_real {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ}
    {r : ℝ≥0} (hr : 0 < r) (hrp : (r : ℝ≥0∞) ≤ p.radius)
    (hp : HasFPowerSeriesOnBall f p 0 (r : ℝ≥0∞)) :
    HasFPowerSeriesOnBall (complex_power_sum p) (complex_power_series p) 0 (r : ℝ≥0∞) ∧
      ∀ y : ℝ, ‖y‖ < (r : ℝ) → f y = (complex_power_sum p (y : ℂ)).re := by
  let q := complex_power_series p
  have hqrad : q.radius = p.radius := complex_power_series_radius p
  have hqmem {z : ℂ} (hz : z ∈ Metric.eball (0 : ℂ) (r : ℝ≥0∞)) :
      z ∈ Metric.eball (0 : ℂ) q.radius := by
    rw [hqrad]
    exact Metric.eball_subset_eball hrp hz
  have hcomplex : HasFPowerSeriesOnBall (q.sum) q 0 (r : ℝ≥0∞) := by
    refine ⟨?_, by exact_mod_cast hr, ?_⟩
    · rw [hqrad]
      exact hrp
    · intro z hz
      simpa using q.hasSum (hqmem hz)
  refine ⟨hcomplex, ?_⟩
  intro y hy
  have hy' : (y : ℂ) ∈ Metric.eball (0 : ℂ) (r : ℝ≥0∞) := by
    apply mem_eball_coe_iff_norm_lt.mpr
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hy
  have hcast : HasSum (fun n => (p n (fun _ : Fin n => y) : ℂ)) (f y : ℂ) := by
    have hyreal : y ∈ Metric.eball (0 : ℝ) (r : ℝ≥0∞) :=
      mem_eball_coe_iff_norm_lt.mpr hy
    convert (hp.hasSum hyreal).map Complex.ofRealCLM.toAddMonoidHom
      Complex.ofRealCLM.continuous using 1
    · ext n
      simp []
    · simp
  have hqsum := q.hasSum (hqmem hy')
  have heq : complex_power_sum p (y : ℂ) = (f y : ℂ) := by
    apply hqsum.unique
    simpa only [q, complex_power_series_of_real_apply] using hcast
  rw [heq]
  simp

lemma exists_complex_extension_at {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ}
    {x : ℝ} {r : ℝ≥0} (hr : 0 < r) (hrp : (r : ℝ≥0∞) ≤ p.radius)
    (hp : HasFPowerSeriesOnBall f p x (r : ℝ≥0∞)) :
    HasFPowerSeriesOnBall (fun z : ℂ => complex_power_sum p (z - (x : ℂ)))
      (complex_power_series p) (x : ℂ) (r : ℝ≥0∞) ∧
      ∀ y : ℝ, |y - x| < (r : ℝ) → (f y : ℂ) = complex_power_sum p ((y : ℂ) - (x : ℂ)) := by
  let q := complex_power_series p
  have hqrad : q.radius = p.radius := complex_power_series_radius p
  have hcomplex : HasFPowerSeriesOnBall (q.sum) q 0 (r : ℝ≥0∞) := by
    refine ⟨?_, by exact_mod_cast hr, ?_⟩
    · rw [hqrad]
      exact hrp
    · intro z hz
      simpa using q.hasSum (Metric.eball_subset_eball (by rw [hqrad]; exact hrp) hz)
  have hshift := hcomplex.comp_sub (x : ℂ)
  refine ⟨by simpa only [q, complex_power_sum, zero_add] using hshift, ?_⟩
  intro y hy
  have hy' : (y : ℂ) - (x : ℂ) ∈ Metric.eball (0 : ℂ) (r : ℝ≥0∞) := by
    apply mem_eball_coe_iff_norm_lt.mpr
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hy
  have hcast : HasSum (fun n => (p n (fun _ : Fin n => y - x) : ℂ)) (f y : ℂ) := by
    have hyreal : y ∈ Metric.eball (x : ℝ) (r : ℝ≥0∞) := by
      rw [Metric.mem_eball, edist_dist, ENNReal.ofReal_lt_coe_iff dist_nonneg]
      simpa only [Real.dist_eq] using hy
    convert (hp.hasSum_sub hyreal).map Complex.ofRealCLM.toAddMonoidHom
      Complex.ofRealCLM.continuous using 1
    · ext n
      simp []
    · simp
  have hqsum : HasSum (fun n => q n (fun _ : Fin n => (y : ℂ) - (x : ℂ)))
      (complex_power_sum p ((y : ℂ) - (x : ℂ))) :=
    q.hasSum (Metric.eball_subset_eball (by rw [hqrad]; exact hrp) hy')
  have heq : complex_power_sum p ((y : ℂ) - (x : ℂ)) = (f y : ℂ) := by
    apply hqsum.unique
    simpa only [q, ← Complex.ofReal_sub, complex_power_series_of_real_apply] using hcast
  exact heq.symm

lemma real_ball_subset_radius_le {x y d r : ℝ} (hd : 0 < d)
    (h : Metric.ball y d ⊆ Metric.ball x r) : d + |x - y| ≤ r := by
  by_contra hn
  have hlt : r - |x - y| < d := by linarith
  let a := max (r - |x - y|) 0
  have ha0 : 0 ≤ a := le_max_right _ _
  have had : a < d := max_lt hlt hd
  let t := (a + d) / 2
  have ht0 : 0 < t := by dsimp [t]; linarith
  have htd : t < d := by dsimp [t]; linarith
  have hat : a ≤ t := by dsimp [t]; linarith
  let u : ℝ := if x ≤ y then 1 else -1
  have hu : |u| = 1 := by dsimp [u]; split_ifs <;> norm_num
  have hout : |(y + u * t) - x| = |x - y| + t := by
    dsimp [u]
    split_ifs with hxy
    · simp only [one_mul]
      have h1 : 0 ≤ y + t - x := by linarith
      rw [abs_of_nonneg h1, abs_of_nonpos (sub_nonpos.mpr hxy)]
      ring
    · have hyx : y < x := lt_of_not_ge hxy
      have h1 : 0 ≤ x - (y + (-1) * t) := by linarith
      rw [show y + (-1) * t - x = -(x - (y + (-1) * t)) by ring, abs_neg,
        abs_of_nonneg h1, abs_of_pos (sub_pos.mpr hyx)]
      ring
  have hmem : y + u * t ∈ Metric.ball y d := by
    rw [Metric.mem_ball, Real.dist_eq]
    have : |(y + u * t) - y| = t := by
      rw [show y + u * t - y = u * t by ring, abs_mul, hu, one_mul,
        abs_of_pos ht0]
    rw [this]
    exact htd
  have hh := h hmem
  rw [Metric.mem_ball, Real.dist_eq, hout] at hh
  have h2 : |x - y| + a ≥ r := by
    have := le_max_left (r - |x - y|) 0
    dsimp [a]
    linarith
  linarith

structure GoodExtension (f : ℝ → ℝ) (x r : ℝ) (g : ℂ → ℂ) : Prop where
  pos : 0 < r
  analytic : AnalyticOnNhd ℂ g (Metric.ball (x : ℂ) r)
  eq_real : ∀ y : ℝ, |y - x| < r → (f y : ℂ) = g (y : ℂ)

lemma exists_good_extension {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ)
    (x : ℝ) : ∃ r : ℝ, 0 < r ∧ ∃ g : ℂ → ℂ, GoodExtension f x r g := by
  rcases hf x (Set.mem_univ x) with ⟨p, ρ, hp⟩
  obtain ⟨r, hr0, hrρ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hp' : HasFPowerSeriesOnBall f p x (r : ℝ≥0∞) :=
    hp.mono (by exact_mod_cast hr0) hrρ.le
  have hr0' : 0 < r := by exact_mod_cast hr0
  obtain ⟨hpow, heq⟩ := exists_complex_extension_at hr0'
    (hrρ.le.trans hp.r_le) hp'
  refine ⟨r, by exact_mod_cast hr0, fun z : ℂ => complex_power_sum p (z - (x : ℂ)), ?_⟩
  refine ⟨?_, ?_, heq⟩
  · exact_mod_cast hr0
  · rw [← Metric.eball_coe]
    exact hpow.analyticOnNhd

lemma exists_uniform_good_extension {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ)
    {I : Set ℝ} (hI : IsCompact I) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ I, ∃ g : ℂ → ℂ, GoodExtension f y ε g := by
  choose r hr g hgood using fun x : ℝ => exists_good_extension hf x
  let U : ℝ → Set ℝ := fun x => Metric.ball x (r x / 2)
  have hUopen : ∀ x, IsOpen (U x) := fun x => Metric.isOpen_ball
  have hcover : I ⊆ ⋃ x, U x := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self (half_pos (hr y))⟩
  obtain ⟨δ, hδ, hδprop⟩ := lebesgue_number_lemma_of_metric hI hUopen hcover
  refine ⟨δ, hδ, ?_⟩
  intro y hy
  obtain ⟨x, hsub⟩ := hδprop y hy
  have hmargin : δ + |x - y| ≤ r x / 2 := real_ball_subset_radius_le hδ hsub
  refine ⟨g x, hδ, ?_, ?_⟩
  · intro z hz
    apply (hgood x).analytic
    have hz' : dist (z : ℂ) (y : ℂ) < δ := hz
    have hre : |z.re - y| ≤ dist (z : ℂ) (y : ℂ) := by
      simpa [Real.dist_eq, Complex.dist_eq] using Complex.abs_re_le_norm (z - (y : ℂ))
    have hzre : z.re ∈ Metric.ball y δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact hre.trans_lt hz'
    have hxre : dist (x : ℂ) (z.re : ℂ) < r x / 2 := by
      have hh := hsub hzre
      change z.re ∈ Metric.ball x (r x / 2) at hh
      rw [Metric.mem_ball] at hh
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      simpa [Real.dist_eq, abs_sub_comm] using hh
    have him : dist ((z.re : ℝ) : ℂ) z < δ := by
      have hnorm : ‖((z.re : ℝ) : ℂ) - z‖ = |z.im| := by
        simp only [Complex.norm_def, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, sub_self]
        convert Real.sqrt_sq_eq_abs z.im using 1 ; ring_nf
      rw [Complex.dist_eq, hnorm]
      have hh : |z.im| ≤ dist (z : ℂ) (y : ℂ) := by
        simpa [Complex.dist_eq] using Complex.abs_im_le_norm (z - (y : ℂ))
      exact hh.trans_lt hz'
    rw [Metric.mem_ball, dist_comm z (x : ℂ)]
    calc
      dist (x : ℂ) z ≤ dist (x : ℂ) (z.re : ℂ) + dist ((z.re : ℝ) : ℂ) z :=
        dist_triangle _ _ _
      _ < r x / 2 + δ := add_lt_add_of_lt_of_le hxre (le_of_lt him)
      _ ≤ r x := by
        have := abs_nonneg (x - y)
        linarith
  · intro w hw
    apply (hgood x).eq_real
    have hwball : w ∈ Metric.ball y δ := by
      simpa [Metric.mem_ball, Real.dist_eq] using hw
    have hh := hsub hwball
    change w ∈ Metric.ball x (r x / 2) at hh
    rw [Metric.mem_ball, Real.dist_eq] at hh
    exact hh.trans (half_lt_self (hgood x).pos)

lemma GoodExtension.eq_on_inter {f : ℝ → ℝ} {x y r : ℝ} {g h : ℂ → ℂ}
    (hg : GoodExtension f x r g) (hh : GoodExtension f y r h)
    (hxy : |x - y| < r) :
    Set.EqOn g h (Metric.ball (x : ℂ) r ∩ Metric.ball (y : ℂ) r) := by
  let U := Metric.ball (x : ℂ) r ∩ Metric.ball (y : ℂ) r
  let m := (x + y) / 2
  let L := (r - |x - y|) / 2
  have hL : 0 < L := by dsimp [L]; linarith
  have hrpos : 0 < r := lt_of_le_of_lt (abs_nonneg (x - y)) hxy
  have hLeq : L + |x - y| / 2 = r / 2 := by
    dsimp [L]
    field_simp
    ring
  have hgU : AnalyticOnNhd ℂ g U := fun z hz => hg.analytic z hz.1
  have hhU : AnalyticOnNhd ℂ h U := fun z hz => hh.analytic z hz.2
  have hU : IsPreconnected U := (convex_ball (x : ℂ) r |>.inter (convex_ball (y : ℂ) r)).isPreconnected
  have hmx : |m - x| = |x - y| / 2 := by
    dsimp [m]
    rw [show (x + y) / 2 - x = (y - x) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_sub_comm y x]
  have hmy : |m - y| = |x - y| / 2 := by
    dsimp [m]
    rw [show (x + y) / 2 - y = (x - y) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hmU : (m : ℂ) ∈ U := by
    constructor <;> rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    · linarith
    · linarith
  have hreal {t : ℝ} (ht : |t - m| < L) : g (t : ℂ) = h (t : ℂ) := by
    have htx : |t - x| < r := by
      have := abs_sub_le t m x
      linarith [hLeq, hrpos]
    have hty : |t - y| < r := by
      have := abs_sub_le t m y
      linarith [hLeq, hrpos]
    exact (hg.eq_real t htx).symm.trans (hh.eq_real t hty)
  have hclosure : (m : ℂ) ∈ closure ({z : ℂ | g z - h z = 0} \ {(m : ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ := min (ε / 2) (L / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hL)
    let t := m + δ
    have hδt : |t - m| < L := by
      dsimp [t]
      rw [add_sub_cancel_left, abs_of_pos hδ]
      dsimp [δ]
      linarith [min_le_right (ε / 2) (L / 2)]
    have hz : (t : ℂ) ∈ {z : ℂ | g z - h z = 0} := by
      change g (t : ℂ) - h (t : ℂ) = 0
      rw [hreal hδt, sub_self]
    have hne : (t : ℂ) ≠ (m : ℂ) := by
      have htne : t ≠ m := by dsimp [t]; linarith
      exact_mod_cast htne
    refine ⟨(t : ℂ), ⟨hz, hne⟩, ?_⟩
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    dsimp [t]
    rw [show m - (m + δ) = -δ by ring, abs_neg, abs_of_pos hδ]
    dsimp [δ]
    linarith [min_le_left (ε / 2) (L / 2)]
  intro z hz
  have hz0 := (hgU.sub hhU).eqOn_zero_of_preconnected_of_mem_closure hU hmU hclosure hz
  exact sub_eq_zero.mp hz0

lemma periodic_add_int {f : ℝ → ℝ} (hf : ∀ x, f (x + 1) = f x)
    (m : ℤ) (x : ℝ) : f (x + (m : ℝ)) = f x := by
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
      rw [Int.cast_add, Int.cast_one, ← add_assoc, hf, ih]
  | pred m ih =>
      have hdec : ∀ x, f (x - 1) = f x := by
        intro x
        simpa using (hf (x - 1)).symm
      rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg, ← add_assoc]
      have ih' : f (x - (m : ℝ)) = f x := by simpa [sub_eq_add_neg] using ih
      convert (hdec (x - (m : ℝ))).trans ih' using 1 ; push_cast ; ring_nf

lemma round_near_candidate {X Y : ℝ} (h : |X - Y| < 1 / 2) :
    round X - 1 ≤ round Y ∧ round Y ≤ round X + 1 := by
  have hY := abs_sub_round Y
  have hX := abs_sub_round X
  have h' : |Y - X| < 1 / 2 := by simpa [abs_sub_comm] using h
  have hcast : |((round Y - round X : ℤ) : ℝ)| < (2 : ℝ) := by
    rw [Int.cast_sub]
    have htri : |(round Y : ℝ) - (round X : ℝ)| ≤
        |((round Y : ℝ) - Y) + (Y - X)| + |X - (round X : ℝ)| := by
      rw [show (round Y : ℝ) - (round X : ℝ) =
        (((round Y : ℝ) - Y) + (Y - X)) + (X - (round X : ℝ)) by ring]
      exact abs_add_le _ _
    have hle : |(round Y : ℝ) - (round X : ℝ)| ≤
        (|(round Y : ℝ) - Y| + |Y - X|) + |X - (round X : ℝ)| :=
      htri.trans (add_le_add (abs_add_le _ _) le_rfl)
    have hle' : |(round Y : ℝ) - (round X : ℝ)| ≤ 1 / 2 + 1 / 2 + 1 / 2 := by
      have hY' : |(round Y : ℝ) - Y| ≤ 1 / 2 := by simpa [abs_sub_comm] using hY
      exact hle.trans (add_le_add (add_le_add hY' h'.le) hX)
    exact hle'.trans_lt (by norm_num)
  have hs := abs_lt.mp hcast
  have hdInt : (-1 : ℤ) ≤ round Y - round X := by
    by_contra hh
    have hz : round Y - round X ≤ -2 := by omega
    have hr : ((round Y - round X : ℤ) : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hz
    linarith
  have huInt : round Y - round X ≤ (1 : ℤ) := by
    by_contra hh
    have hz : 2 ≤ round Y - round X := by omega
    have hr : (2 : ℝ) ≤ ((round Y - round X : ℤ) : ℝ) := by exact_mod_cast hz
    linarith
  constructor <;> omega

lemma exists_strip_extension {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ)
    (hfper : ∀ x, f (x + 1) = f x) :
    ∃ b : ℝ, 0 < b ∧ ∃ F : ℂ → ℂ,
      AnalyticOnNhd ℂ F {z : ℂ | |z.im| < b} ∧
      (∀ x : ℝ, F (x : ℂ) = (f x : ℂ)) ∧
      (∀ z : ℂ, |z.im| < b → F (z + 1) = F z) := by
  obtain ⟨ε, hε, hunif⟩ := exists_uniform_good_extension hf (I := Set.Icc (-1 / 2) (1 / 2)) isCompact_Icc
  choose G hG using hunif
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 4 by positivity)
  let N : ℕ := N₀ + 1
  have hNpos : 0 < N := Nat.succ_pos _
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  let h : ℝ := 1 / (N : ℝ)
  have hh : 0 < h := one_div_pos.mpr hNR
  have hhε : h < ε / 4 := by simpa [h, N] using hN₀
  let m : ℤ → ℤ := fun n => round ((n : ℝ) / (N : ℝ))
  let c : ℤ → ℝ := fun n => (n : ℝ) / (N : ℝ) - (m n : ℝ)
  have hc (n : ℤ) : c n ∈ Set.Icc (-1 / 2) (1 / 2) := by
    have ha : |c n| ≤ (1 / 2 : ℝ) := by
      simpa [c] using abs_sub_round ((n : ℝ) / (N : ℝ))
    rw [abs_le] at ha
    convert ha using 1 ; norm_num
  have hcentR (n : ℤ) : (n : ℝ) / (N : ℝ) = c n + (m n : ℝ) := by dsimp [c]; ring
  have hcent (n : ℤ) : (((n : ℝ) / (N : ℝ) : ℝ) : ℂ) = (c n : ℂ) + (m n : ℂ) := by
    exact_mod_cast hcentR n
  let g : ℤ → ℂ → ℂ := fun n z => G (c n) (hc n) (z - (m n : ℂ))
  have hg (n : ℤ) : GoodExtension f ((n : ℝ) / (N : ℝ)) ε (g n) := by
    refine ⟨hε, ?_, ?_⟩
    · intro z hz
      have hz' : dist (z : ℂ) ((((n : ℝ) / (N : ℝ) : ℝ) : ℂ)) < ε := hz
      rw [hcent n, Complex.dist_eq] at hz'
      have hz'' : z - (m n : ℂ) ∈ Metric.ball (c n : ℂ) ε := by
        rw [Metric.mem_ball, Complex.dist_eq]
        convert hz' using 1 ; ring_nf
      change AnalyticAt ℂ (fun w : ℂ => G (c n) (hc n) (w - (m n : ℂ))) z
      have hinner : AnalyticAt ℂ (fun w : ℂ => w - (m n : ℂ)) z := by fun_prop
      exact AnalyticAt.comp (f := fun w : ℂ => w - (m n : ℂ))
        ((hG (c n) (hc n)).analytic (z - (m n : ℂ)) hz'') hinner
    · intro y hy
      have hmem : |(y - (m n : ℝ)) - c n| < ε := by
        rw [show (y - (m n : ℝ)) - c n = y - (n : ℝ) / (N : ℝ) by rw [hcentR]; ring]
        exact hy
      have hb := (hG (c n) (hc n)).eq_real (y - (m n : ℝ)) hmem
      have hp : f (y - (m n : ℝ)) = f y := by
        have hp' := periodic_add_int hfper (-m n) y
        simpa [sub_eq_add_neg] using hp'
      change (f y : ℂ) = G (c n) (hc n) ((y : ℂ) - (m n : ℂ))
      rw [hp] at hb
      convert hb using 1 ; norm_cast
  let idx : ℂ → ℤ := fun z => round ((N : ℝ) * z.re)
  let F : ℂ → ℂ := fun z => g (idx z) z
  let Cand : ℤ → ℤ → Prop := fun n j => n - 1 ≤ j ∧ j ≤ n + 1
  have cand_bounds {n j : ℤ} (hj : Cand n j) : |n - j| ≤ 1 := by
    rw [abs_le]
    dsimp [Cand] at hj
    omega
  have cand_dist {n j k : ℤ} (hj : Cand n j) (hk : Cand n k) : |j - k| ≤ 2 := by
    have h1 := cand_bounds hj
    have h2 := cand_bounds hk
    rw [abs_le] at h1 h2 ⊢
    omega
  have hrnd (x : ℝ) : |x - (idx (x : ℂ) : ℝ) / (N : ℝ)| ≤ h / 2 := by
    have hr := abs_sub_round ((N : ℝ) * x)
    have heq : x - (idx (x : ℂ) : ℝ) / (N : ℝ) =
        ((N : ℝ) * x - (idx (x : ℂ) : ℝ)) / (N : ℝ) := by
      dsimp [idx]
      field_simp
    rw [heq, abs_div, abs_of_pos hNR]
    have hb := div_le_div_of_nonneg_right hr hNR.le
    have he : (1 / 2 : ℝ) / (N : ℝ) = h / 2 := by dsimp [h]; ring
    rw [he] at hb
    exact hb
  have hzball {z : ℂ} {n j : ℤ} (hn : n = idx (z.re : ℂ)) (hj : Cand n j) (hz : |z.im| < h) :
      z ∈ Metric.ball (((j : ℝ) / (N : ℝ) : ℝ) : ℂ) ε := by
    have hnj : |(n : ℝ) - (j : ℝ)| ≤ 1 := by exact_mod_cast cand_bounds hj
    have hdiff : |(n : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ)| ≤ h := by
      have heq : (n : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ) = ((n : ℝ) - (j : ℝ)) / (N : ℝ) := by ring
      rw [heq, abs_div, abs_of_pos hNR]
      have hb := div_le_div_of_nonneg_right hnj hNR.le
      simpa [h] using hb
    have hre : |z.re - (j : ℝ) / (N : ℝ)| ≤ h / 2 + h := by
      calc
        |z.re - (j : ℝ) / (N : ℝ)| ≤ |z.re - (n : ℝ) / (N : ℝ)| +
            |(n : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ)| := abs_sub_le _ _ _
        _ ≤ h / 2 + h := add_le_add (by simpa [hn] using hrnd z.re) hdiff
    have hnorm : dist z (((j : ℝ) / (N : ℝ) : ℝ) : ℂ) ≤
        |z.re - (j : ℝ) / (N : ℝ)| + |z.im| := by
      rw [Complex.dist_eq]
      simpa using Complex.norm_le_abs_re_add_abs_im (z - (((j : ℝ) / (N : ℝ) : ℝ) : ℂ))
    rw [Metric.mem_ball]
    have hlt : |z.re - (j : ℝ) / (N : ℝ)| + |z.im| < (h / 2 + h) + h :=
      add_lt_add_of_le_of_lt hre hz
    exact hnorm.trans_lt (hlt.trans_le (by linarith))
  have hpair {n j k : ℤ} (hj : Cand n j) (hk : Cand n k) :
      |(j : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ)| < ε := by
    have hjk : |(j : ℝ) - (k : ℝ)| ≤ 2 := by exact_mod_cast cand_dist hj hk
    have heq : (j : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = ((j : ℝ) - (k : ℝ)) / (N : ℝ) := by ring
    rw [heq, abs_div, abs_of_pos hNR]
    have hb := div_le_div_of_nonneg_right hjk hNR.le
    have hsmall : (2 : ℝ) / (N : ℝ) < ε := by
      have he : (2 : ℝ) / (N : ℝ) = 2 * h := by dsimp [h]; ring
      rw [he]
      linarith [hhε, hε]
    exact hb.trans_lt hsmall
  have hFanalytic : AnalyticOnNhd ℂ F {z : ℂ | |z.im| < h} := by
    intro z0 hz0
    let n0 := idx z0
    have hn0 : idx (z0.re : ℂ) = n0 := rfl
    have hz0ball : z0 ∈ Metric.ball (((n0 : ℝ) / (N : ℝ) : ℝ) : ℂ) ε :=
      hzball (by rw [hn0]) (n := n0) (j := n0) (by simp [Cand]) hz0
    have hround_ev : ∀ᶠ w in 𝓝 z0, Cand n0 (idx w) := by
      have hmem : Metric.ball z0 (1 / (2 * (N : ℝ))) ∈ 𝓝 z0 :=
        Metric.ball_mem_nhds z0 (by positivity)
      filter_upwards [hmem] with w hw
      have hw' : dist w z0 < 1 / (2 * (N : ℝ)) := hw
      have hre : |w.re - z0.re| ≤ dist w z0 := by
        simpa [Complex.dist_eq] using Complex.abs_re_le_norm (w - z0)
      have hnorm : |(N : ℝ) * w.re - (N : ℝ) * z0.re| < 1 / 2 := by
        calc
          |(N : ℝ) * w.re - (N : ℝ) * z0.re| = (N : ℝ) * |w.re - z0.re| := by
            rw [← mul_sub, abs_mul, abs_of_pos hNR]
          _ ≤ (N : ℝ) * dist w z0 := mul_le_mul_of_nonneg_left hre hNR.le
          _ < (N : ℝ) * (1 / (2 * (N : ℝ))) := mul_lt_mul_of_pos_left hw' hNR
          _ = 1 / 2 := by field_simp
      have hnorm' : |(N : ℝ) * z0.re - (N : ℝ) * w.re| < 1 / 2 := by
        simpa [abs_sub_comm] using hnorm
      have hc := round_near_candidate (X := (N : ℝ) * z0.re) (Y := (N : ℝ) * w.re) hnorm'
      change round ((N : ℝ) * z0.re) - 1 ≤ idx w ∧ idx w ≤ round ((N : ℝ) * z0.re) + 1
      simpa only [idx, Complex.ofReal_re] using hc
    have hm1 : ∀ᶠ w in 𝓝 z0, w ∈ Metric.ball ((((n0 - 1 : ℤ) : ℝ) / (N : ℝ) : ℝ) : ℂ) ε :=
      Metric.isOpen_ball.mem_nhds
        (hzball (by rw [hn0]) (n := n0) (j := n0 - 1) (by dsimp [Cand]; omega) hz0)
    have hm0 : ∀ᶠ w in 𝓝 z0, w ∈ Metric.ball (((n0 : ℝ) / (N : ℝ) : ℝ) : ℂ) ε :=
      Metric.isOpen_ball.mem_nhds hz0ball
    have hmp : ∀ᶠ w in 𝓝 z0, w ∈ Metric.ball ((((n0 + 1 : ℤ) : ℝ) / (N : ℝ) : ℝ) : ℂ) ε :=
      Metric.isOpen_ball.mem_nhds
        (hzball (by rw [hn0]) (n := n0) (j := n0 + 1) (by dsimp [Cand]; omega) hz0)
    have hlocal : F =ᶠ[𝓝 z0] g n0 := by
      filter_upwards [hm1, hm0, hmp, hround_ev] with w hwm1 hwm0 hwmp hwr
      change g (idx w) w = g n0 w
      have heq {j : ℤ} (hj : Cand n0 j)
          (hmj : w ∈ Metric.ball (((j : ℝ) / (N : ℝ) : ℝ) : ℂ) ε) : g j w = g n0 w :=
        ((hg j).eq_on_inter (hg n0) (hpair (n := n0) hj (by simp [Cand]))) ⟨hmj, hwm0⟩
      have hdis : idx w = n0 - 1 ∨ idx w = n0 ∨ idx w = n0 + 1 := by
        dsimp [Cand] at hwr
        omega
      rcases hdis with h | h | h
      · rw [h]
        exact heq (by dsimp [Cand]; omega) hwm1
      · rw [h]
      · rw [h]
        exact heq (by dsimp [Cand]; omega) hwmp
    exact ((hg n0).analytic z0 hz0ball).congr hlocal.symm
  refine ⟨h, hh, F, hFanalytic, ?_, ?_⟩
  · intro x
    have hnear : |x - (idx (x : ℂ) : ℝ) / (N : ℝ)| < ε := by
      have hr := abs_sub_round ((N : ℝ) * x)
      have heq : x - (idx (x : ℂ) : ℝ) / (N : ℝ) = ((N : ℝ) * x - (idx (x : ℂ) : ℝ)) / (N : ℝ) := by
        dsimp [idx]
        field_simp
      rw [heq, abs_div, abs_of_pos hNR]
      have hb := div_le_div_of_nonneg_right hr hNR.le
      have hsmall : (1 / 2 : ℝ) / (N : ℝ) < ε := by
        have he : (1 / 2 : ℝ) / (N : ℝ) = (1 / (N : ℝ)) / 2 := by ring
        rw [he]
        have he' : 1 / (N : ℝ) < ε / 4 := by simpa [h] using hhε
        calc
          (1 / (N : ℝ)) / 2 < (ε / 4) / 2 :=
            (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr he'
          _ < ε := by linarith
      exact hb.trans_lt hsmall
    exact ((hg (idx (x : ℂ))).eq_real x hnear).symm
  · intro z hz
    have hA : GoodExtension f 0 ε (g 0) := by simpa using hg 0
    have hB : GoodExtension f 0 ε (fun w : ℂ => g N (w + 1)) := by
      refine ⟨hε, ?_, ?_⟩
      · intro w hw
        have hwN : w + 1 ∈ Metric.ball ((((N : ℝ) / (N : ℝ) : ℝ) : ℂ)) ε := by
          simpa [Metric.mem_ball, Complex.dist_eq, div_self hNR.ne', Complex.ofReal_one] using hw
        have hi : AnalyticAt ℂ (fun u : ℂ => u + 1) w := by fun_prop
        exact AnalyticAt.comp (f := fun u : ℂ => u + 1) ((hg N).analytic (w + 1) hwN) hi
      · intro x hx
        have hb := (hg N).eq_real (x + 1) (by simpa using hx)
        change (f x : ℂ) = g N ((x : ℂ) + 1)
        rw [← hfper x]
        simpa [div_self hNR.ne'] using hb
    have hAB : EqOn (g 0) (fun w : ℂ => g N (w + 1)) (Metric.ball (0 : ℂ) ε) := by
      have he := hA.eq_on_inter hB (by simpa using hε)
      simpa only [Set.inter_self, Complex.ofReal_zero] using he
    have hround0 : ∀ᶠ w in 𝓝 (0 : ℂ), idx w = 0 := by
      have hmem : Metric.ball (0 : ℂ) (1 / (2 * (N : ℝ))) ∈ 𝓝 (0 : ℂ) :=
        Metric.ball_mem_nhds 0 (by positivity)
      filter_upwards [hmem] with w hw
      have hw' : dist w (0 : ℂ) < 1 / (2 * (N : ℝ)) := hw
      have hre : |w.re| ≤ dist w (0 : ℂ) := by
        simpa [Complex.dist_eq] using Complex.abs_re_le_norm w
      have hmul : |(N : ℝ) * w.re| < 1 / 2 := by
        calc
          |(N : ℝ) * w.re| = (N : ℝ) * |w.re| := by rw [abs_mul, abs_of_pos hNR]
          _ ≤ (N : ℝ) * dist w (0 : ℂ) := mul_le_mul_of_nonneg_left hre hNR.le
          _ < (N : ℝ) * (1 / (2 * (N : ℝ))) := mul_lt_mul_of_pos_left hw' hNR
          _ = 1 / 2 := by field_simp
      have ha := abs_lt.mp hmul
      dsimp [idx]
      rw [round_eq_zero_iff]
      exact ⟨ha.1.le, ha.2⟩
    have hidx_add (w : ℂ) : idx (w + 1) = idx w + N := by
      dsimp [idx]
      rw [show (N : ℝ) * (w.re + 1) = (N : ℝ) * w.re + (N : ℝ) by ring]
      simp
    have hlocA : F =ᶠ[𝓝 0] g 0 := by
      filter_upwards [hround0] with w hw
      change g (idx w) w = g 0 w
      rw [hw]
    have hlocB : (fun w : ℂ => F (w + 1)) =ᶠ[𝓝 0] (fun w : ℂ => g N (w + 1)) := by
      filter_upwards [hround0] with w hw
      change g (idx (w + 1)) (w + 1) = g N (w + 1)
      rw [hidx_add, hw]
      simp
    have hABnev : g 0 =ᶠ[𝓝 0] (fun w : ℂ => g N (w + 1)) :=
      eventually_of_mem (Metric.ball_mem_nhds 0 hε) (fun w hw => hAB hw)
    have hper0 : F =ᶠ[𝓝 0] (fun w : ℂ => F (w + 1)) := hlocA.trans (hABnev.trans hlocB.symm)
    have hS : IsPreconnected {w : ℂ | |w.im| < h} := by
      apply Convex.isPreconnected
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      simp only [Complex.smul_im, Complex.add_im, smul_eq_mul]
      rw [abs_lt]
      have hx' := abs_lt.mp hx
      have hy' := abs_lt.mp hy
      constructor
      · have hfx : 0 < x.im + h := by linarith [hx'.1]
        have hfy : 0 < y.im + h := by linarith [hy'.1]
        have hδ : 0 < min (x.im + h) (y.im + h) := lt_min hfx hfy
        have hp : 0 < a * (x.im + h) + b * (y.im + h) := by
          have hle : (a + b) * min (x.im + h) (y.im + h) ≤
              a * (x.im + h) + b * (y.im + h) := by
            rw [add_mul]
            exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
              (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
          have hpos : 0 < (a + b) * min (x.im + h) (y.im + h) := by
            rw [hab, one_mul]
            exact hδ
          exact hpos.trans_le hle
        have heq : a * x.im + b * y.im + h = a * (x.im + h) + b * (y.im + h) := by
          nlinarith [hab]
        linarith
      · have hfx : 0 < h - x.im := by linarith [hx'.2]
        have hfy : 0 < h - y.im := by linarith [hy'.2]
        have hδ : 0 < min (h - x.im) (h - y.im) := lt_min hfx hfy
        have hp : 0 < a * (h - x.im) + b * (h - y.im) := by
          have hle : (a + b) * min (h - x.im) (h - y.im) ≤
              a * (h - x.im) + b * (h - y.im) := by
            rw [add_mul]
            exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
              (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
          have hpos : 0 < (a + b) * min (h - x.im) (h - y.im) := by
            rw [hab, one_mul]
            exact hδ
          exact hpos.trans_le hle
        have heq : h - (a * x.im + b * y.im) = a * (h - x.im) + b * (h - y.im) := by
          nlinarith [hab]
        linarith
    have hFs : AnalyticOnNhd ℂ (fun w : ℂ => F (w + 1)) {w : ℂ | |w.im| < h} := by
      intro w hw
      have hwS : w + 1 ∈ {w : ℂ | |w.im| < h} := by simpa using hw
      have hi : AnalyticAt ℂ (fun u : ℂ => u + 1) w := by fun_prop
      exact AnalyticAt.comp (f := fun u : ℂ => u + 1) (hFanalytic (w + 1) hwS) hi
    have heq := hFanalytic.eqOn_of_preconnected_of_eventuallyEq hFs hS
      (show (0 : ℂ) ∈ {w : ℂ | |w.im| < h} by simpa using hh) hper0
    exact (heq hz).symm

end MobiusHeisenberg.Heisenberg.Fourier.Decay
