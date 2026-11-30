import MobiusHeisenberg.Lemma5.AnalyticFourierDecay.FourierDecay

open scoped Topology NNReal ENNReal
open Set Metric Filter

namespace MobiusHeisenberg.Heisenberg.Fourier.Decay

lemma fourier_coefficient_unit_eq_integral (f : UnitAddCircle → ℂ) (k : ℤ) :
    fourierCoeff f k =
      ∫ x : ℝ in (0 : ℝ)..1,
        Complex.exp (2 * Real.pi * Complex.I * (-k : ℤ) * (x : ℂ)) * f (x : UnitAddCircle) := by
  have h := @fourierCoeff_eq_intervalIntegral 1 inferInstance ℂ inferInstance inferInstance f k 0
  rw [h]
  simp only [div_one, one_smul, fourier_coe_apply, smul_eq_mul, zero_add]
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  congr 1 ; norm_num

lemma fourier_coefficient_norm_exp_bound (a : UnitAddCircle → ℝ) {f : ℝ → ℝ}
    (b : ℝ) (hb : 0 < b) (F : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F {z : ℂ | |z.im| < b})
    (hper : ∀ z : ℂ, |z.im| < b → F (z + 1) = F z)
    (hreal : ∀ x : ℝ, F (x : ℂ) = (f x : ℂ))
    (hf_lift : ∀ x : ℝ, f x = a (x : UnitAddCircle)) :
    ∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∀ k : ℤ,
      ‖fourierCoeff (fun t : UnitAddCircle => (a t : ℂ)) k‖ ≤
        M * Real.exp (-c * |(k : ℝ)| ^ (1 : ℝ)) := by
  let y₀ := b / 2
  have hy₀ : 0 < y₀ := half_pos hb
  let K : Set ℂ := Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-y₀) y₀
  have hK : IsCompact K := by
    exact (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).reProdIm isCompact_Icc
  have hKS : K ⊆ {z : ℂ | |z.im| < b} := by
    intro z hz
    change |z.im| < b
    have hi : z.im ∈ Set.Icc (-y₀) y₀ := hz.2
    dsimp [y₀] at hi ⊢
    rw [abs_lt]
    constructor <;> linarith [hi.1, hi.2]
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn (hF.mono hKS).continuousOn
  let M := max M₀ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨M, Real.pi * b, hM, mul_pos Real.pi_pos hb, ?_⟩
  intro k
  let y : ℝ := if 0 ≤ (k : ℝ) then -y₀ else y₀
  have hyabs : |y| = y₀ := by
    dsimp [y]
    split_ifs <;> simp [abs_of_pos hy₀]
  have hyi : -y₀ ≤ y ∧ y ≤ y₀ := abs_le.mp hyabs.le
  have hky : (k : ℝ) * y = -(|(k : ℝ)| * y₀) := by
    dsimp [y]
    split_ifs with hk
    · rw [abs_of_nonneg hk]
      ring
    · rw [abs_of_neg (lt_of_not_ge hk)]
      ring
  let A : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
  let φ : ℂ → ℂ := fun z => F z * Complex.exp (-A * z)
  have hφ : AnalyticOnNhd ℂ φ {z : ℂ | |z.im| < b} := by
    apply hF.mul
    intro z hz
    have hd : Differentiable ℂ (fun u : ℂ => Complex.exp (-A * u)) :=
      Complex.differentiable_exp.comp (by fun_prop)
    exact hd.analyticAt z
  have hexp_period : Complex.exp (-A) = 1 := by
    have he : -A = ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [A]
      push_cast
      ring
    rw [he]
    exact Complex.exp_int_mul_two_pi_mul_I (-k)
  have hφperiod : ∀ z : ℂ, |z.im| < b → φ (z + 1) = φ z := by
    intro z hz
    dsimp [φ]
    rw [hper z hz, mul_add, Complex.exp_add, mul_one, hexp_period, mul_one, mul_comm]
  have hφdiff : DifferentiableOn ℂ φ
      (Set.uIcc (0 : ℂ).re (1 + (y : ℂ) * Complex.I).re ×ℂ
        Set.uIcc (0 : ℂ).im (1 + (y : ℂ) * Complex.I).im) := by
    apply (hφ.mono ?_).differentiableOn
    intro z hz
    have hi : |z.im| ≤ |y| := by
      rcases Set.mem_uIcc.mp hz.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simpa using abs_le_max_abs_abs h1 h2
      · simpa using abs_le_max_abs_abs h1 h2
    have hyb : |y| < b := by rw [hyabs]; exact half_lt_self hb
    exact hi.trans_lt hyb
  have hbound := Complex.integral_boundary_rect_eq_zero_of_differentiableOn φ 0
    (1 + (y : ℂ) * Complex.I) hφdiff
  have hvert : (∫ t : ℝ in (0 : ℝ)..y, φ ((1 : ℂ) + (t : ℂ) * Complex.I)) =
      ∫ t : ℝ in (0 : ℝ)..y, φ ((0 : ℂ) + (t : ℂ) * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have htS : |((t : ℂ) * Complex.I).im| < b := by
      have hi : |(t : ℝ)| ≤ |y| := by
        rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simpa using abs_le_max_abs_abs h1 h2
        · simpa using abs_le_max_abs_abs h1 h2
      have hyb : |y| < b := by rw [hyabs]; exact half_lt_self hb
      have him : ((t : ℂ) * Complex.I).im = (t : ℝ) := by simp
      rw [him]
      exact hi.trans_lt hyb
    have hp := hφperiod ((t : ℂ) * Complex.I) htS
    simpa [add_comm] using hp
  simp only [Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im, Complex.ofReal_one,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im,
    Complex.ofReal_im, Complex.ofReal_zero, Complex.mul_im, zero_mul, mul_zero, add_zero, sub_zero,
    zero_add, mul_one] at hbound
  rw [hvert] at hbound
  have hEq : (∫ x : ℝ in (0 : ℝ)..1, φ (x : ℂ)) =
      ∫ x : ℝ in (0 : ℝ)..1, φ ((x : ℂ) + (y : ℂ) * Complex.I) := by
    have hh := hbound
    simp only [                              zero_add ] at hh
    linear_combination hh
  have hcoeff : fourierCoeff (fun t : UnitAddCircle => (a t : ℂ)) k =
      ∫ x : ℝ in (0 : ℝ)..1, φ (x : ℂ) := by
    rw [fourier_coefficient_unit_eq_integral]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp [φ]
    rw [hreal, ← hf_lift]
    have hE : -A * (x : ℂ) = 2 * Real.pi * Complex.I * (-k : ℤ) * (x : ℂ) := by
      dsimp [A]
      push_cast
      ring
    rw [hE, mul_comm]
  rw [hcoeff, hEq]
  have hnorm : ‖∫ x : ℝ in (0 : ℝ)..1, φ ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      M * Real.exp (-(Real.pi * b) * |(k : ℝ)| ^ (1 : ℝ)) := by
    rw [Real.rpow_one]
    have hbnd : ∀ x ∈ Set.uIoc (0 : ℝ) 1,
        ‖φ ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M * Real.exp (-(Real.pi * b) * |(k : ℝ)|) := by
      intro x hx
      have hxI : x ∈ Set.Icc (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le zero_le_one] at hx
        exact ⟨hx.1.le, hx.2⟩
      have hzK : (x : ℂ) + (y : ℂ) * Complex.I ∈ K := by
        constructor
        · simpa using hxI
        · simpa using hyi
      have hFM : ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M :=
        (hM₀ _ hzK).trans (le_max_left _ _)
      have hnorm_exp : ‖Complex.exp (-A * ((x : ℂ) + (y : ℂ) * Complex.I))‖ =
          Real.exp (2 * Real.pi * (k : ℝ) * y) := by
        rw [Complex.norm_exp]
        congr 1
        dsimp [A]
        push_cast
        simp [Complex.mul_re, Complex.mul_im]
      calc
        ‖φ ((x : ℂ) + (y : ℂ) * Complex.I)‖ =
            ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ * ‖Complex.exp (-A * ((x : ℂ) + (y : ℂ) * Complex.I))‖ := by
          dsimp [φ]
          rw [norm_mul]
        _ ≤ M * Real.exp (2 * Real.pi * (k : ℝ) * y) :=
          mul_le_mul hFM hnorm_exp.le (norm_nonneg _) (le_trans (norm_nonneg _) hFM)
        _ = M * Real.exp (-(Real.pi * b) * |(k : ℝ)|) := by
          have harg : 2 * Real.pi * (k : ℝ) * y = -(Real.pi * b) * |(k : ℝ)| := by
            rw [show 2 * Real.pi * (k : ℝ) * y = 2 * Real.pi * ((k : ℝ) * y) by ring, hky]
            dsimp [y₀]
            ring
          rw [harg]
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
    norm_num at hh
    simpa only [neg_mul] using hh
  exact hnorm

end MobiusHeisenberg.Heisenberg.Fourier.Decay
