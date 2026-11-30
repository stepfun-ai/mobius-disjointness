import MobiusHeisenberg.Defs
import Mathlib

namespace MobiusHeisenberg.Heisenberg.Skew.Gevrey

open Real MeasureTheory
open scoped ContDiff

lemma periodic_lift (a : UnitAddCircle → ℝ) :
    Function.Periodic (fun s : ℝ => (a (s : UnitAddCircle) : ℂ)) 1 := by
  intro x
  simp only [AddCircle.coe_add_period]

lemma cont_diff_lift (a : UnitAddCircle → ℝ)
    (ha : ContDiff ℝ ∞ (fun s : ℝ => a (s : UnitAddCircle))) :
    ContDiff ℝ ∞ (fun s : ℝ => (a (s : UnitAddCircle) : ℂ)) := by
  exact Complex.ofRealCLM.contDiff.comp ha

lemma periodic_iterated_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Function.Periodic f 1) (n : ℕ) :
    Function.Periodic (iteratedDeriv n f) 1 := by
  intro x
  have h := congrArg (iteratedDeriv n) (funext hf)
  simpa only [iteratedDeriv_comp_add_const] using congrFun h x

lemma cont_diff_iterated_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℝ → E} {n : ℕ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (iteratedDeriv n f) := by
  simpa only [iteratedDeriv_eq_iterate] using hf.iterate_deriv n

lemma fourier_coefficient_on_mul_freq {f : ℝ → ℂ} {n : ℕ} {k : ℤ}
    (hf : ContDiff ℝ ∞ f) (hper : Function.Periodic f 1) (hk : k ≠ 0) :
    (2 * Real.pi * Complex.I * k) *
        fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
          (iteratedDeriv n f) k =
      fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
        (iteratedDeriv (n + 1) f) k := by
  let hab : (0 : ℝ) < 1 := by norm_num
  have hcont : Continuous (iteratedDeriv n f) :=
    (cont_diff_iterated_deriv hf).continuous
  have hcont' : Continuous (iteratedDeriv (n + 1) f) :=
    hf.continuous_iteratedDeriv (n + 1) (by simp)
  have hdiff : Differentiable ℝ (iteratedDeriv n f) :=
    (cont_diff_iterated_deriv hf).differentiable (by simp)
  have hderiv : ∀ x, HasDerivAt (iteratedDeriv n f)
      (iteratedDeriv (n + 1) f x) x := by
    intro x
    rw [iteratedDeriv_succ]
    exact (hdiff x).hasDerivAt
  have hrec := fourierCoeffOn_of_hasDerivAt hab hk
    (fun x _ => hderiv x) (hcont'.intervalIntegrable 0 1)
  have hpern : iteratedDeriv n f 1 - iteratedDeriv n f 0 = 0 := by
    rw [sub_eq_zero]
    simpa using periodic_iterated_deriv hper n 0
  simp only [hpern, mul_zero, zero_sub, Complex.ofReal_one, Complex.ofReal_zero,
    sub_zero, one_mul] at hrec
  rw [hrec, ← one_mul ((1 : ℂ) / (-2 * Real.pi * Complex.I * k)),
    ← mul_assoc]
  have hne : (-2 * (Real.pi : ℂ) * Complex.I * k) ≠ 0 := by
    simp [hk]
  field_simp

lemma fourier_coefficient_on_pow_freq {f : ℝ → ℂ} {n : ℕ} {k : ℤ}
    (hf : ContDiff ℝ ∞ f) (hper : Function.Periodic f 1) (hk : k ≠ 0) :
    (2 * Real.pi * Complex.I * k) ^ n *
        fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) f k =
      fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
        (iteratedDeriv n f) k := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        (2 * Real.pi * Complex.I * k) ^ (n + 1) *
            fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) f k =
          (2 * Real.pi * Complex.I * k) *
            ((2 * Real.pi * Complex.I * k) ^ n *
              fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) f k) := by ring
        _ = (2 * Real.pi * Complex.I * k) *
            fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
              (iteratedDeriv n f) k := by rw [ih]
        _ = fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
            (iteratedDeriv (n + 1) f) k :=
          fourier_coefficient_on_mul_freq hf hper hk

lemma fourier_coefficient_eq_fourier_coefficient_on (a : UnitAddCircle → ℝ) (k : ℤ) :
    fourierCoeff (fun t => (a t : ℂ)) k =
      fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
        (fun s : ℝ => (a (s : UnitAddCircle) : ℂ)) k := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, fourierCoeffOn_eq_integral]
  simp only [zero_add, sub_zero, div_one, one_smul, smul_eq_mul]
  norm_num

lemma iterated_deriv_complex_of_real {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    iteratedDeriv n (fun x => (f x : ℂ)) =
      fun x => ((iteratedDeriv (𝕜 := ℝ) n f x : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
      funext x
      exact ((hf.differentiable_iteratedDeriv n (by exact_mod_cast ENat.natCast_lt_top n) x).hasDerivAt.ofReal_comp).deriv

lemma norm_fourier_coefficient_on_le (f : ℝ → ℂ) (C : ℝ)
    (hbound : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ‖f x‖ ≤ C) (k : ℤ) :
    ‖fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) f k‖ ≤ C := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul]
  calc
    ‖∫ x in (0 : ℝ)..1, (fourier (-k)) (x : AddCircle ((1 : ℝ) - 0)) • f x‖ ≤
        C * |1 - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [norm_smul]
      have hnorm : ‖(fourier (-k)) (x : AddCircle ((1 : ℝ) - 0))‖ = 1 := by
        simp [fourier_apply, Complex.norm_exp]
      rw [hnorm, one_mul]
      exact hbound x hx
    _ = C := by norm_num

lemma fourier_coefficient_norm_le_value (a : UnitAddCircle → ℝ) (C : ℝ)
    (hbound : ∀ t : ℝ, |a (t : UnitAddCircle)| ≤ C) (k : ℤ) :
    ‖fourierCoeff (fun t => (a t : ℂ)) k‖ ≤ C := by
  rw [fourier_coefficient_eq_fourier_coefficient_on]
  apply norm_fourier_coefficient_on_le (fun t : ℝ => (a (t : UnitAddCircle) : ℂ))
  intro x hx
  simpa using hbound x

lemma fourier_coefficient_norm_le_deriv (a : UnitAddCircle → ℝ)
    (ha : ContDiff ℝ ∞ (fun s : ℝ => a (s : UnitAddCircle)))
    {σ : ℝ} (C R : ℝ) (_hC : 0 ≤ C) (_hR : 0 ≤ R)
    (hbound : ∀ (n : ℕ) (t : ℝ),
      |iteratedDeriv n (fun s : ℝ => a (s : UnitAddCircle)) t| ≤
        C * R ^ n * (n.factorial : ℝ) ^ σ)
    (n : ℕ) {k : ℤ} (hk : k ≠ 0) :
    ‖fourierCoeff (fun t => (a t : ℂ)) k‖ ≤
      C * R ^ n * (n.factorial : ℝ) ^ σ / (2 * Real.pi * |(k : ℝ)|) ^ n := by
  let f : ℝ → ℂ := fun s => (a (s : UnitAddCircle) : ℂ)
  have hid : (2 * Real.pi * Complex.I * k : ℂ) ^ n *
        fourierCoeff (fun t => (a t : ℂ)) k =
      fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
        (fun t : ℝ =>
          (iteratedDeriv n (fun s : ℝ => a (s : UnitAddCircle)) t : ℂ)) k := by
    rw [fourier_coefficient_eq_fourier_coefficient_on]
    exact fourier_coefficient_on_pow_freq (cont_diff_lift a ha) (periodic_lift a) hk
  have hnorm : ‖(2 * Real.pi * Complex.I * k : ℂ) ^ n *
        fourierCoeff (fun t => (a t : ℂ)) k‖ =
      ‖fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
        (fun t : ℝ => (iteratedDeriv n (fun s : ℝ => a (s : UnitAddCircle)) t : ℂ)) k‖ := by
    exact congrArg norm hid
  rw [norm_mul, norm_pow,
    show ‖(2 * Real.pi * Complex.I * k : ℂ)‖ = 2 * Real.pi * |(k : ℝ)| by
      rw [norm_mul, norm_mul, norm_mul]
      simp [abs_of_pos Real.pi_pos]] at hnorm
  have hcoeff : ‖fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
        (fun t : ℝ =>
          (iteratedDeriv n (fun s : ℝ => a (s : UnitAddCircle)) t : ℂ)) k‖ ≤
      C * R ^ n * (n.factorial : ℝ) ^ σ := by
    apply norm_fourier_coefficient_on_le (fun t : ℝ =>
      (iteratedDeriv n (fun s : ℝ => a (s : UnitAddCircle)) t : ℂ))
    intro x hx
    have hcast := congrFun
      (iterated_deriv_complex_of_real ha n) x
    rw [hcast]
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hbound n x
  rw [← hnorm] at hcoeff
  apply (le_div_iff₀ (by positivity : 0 < (2 * Real.pi * |(k : ℝ)|) ^ n)).mpr
  simpa only [mul_comm] using hcoeff

lemma fourier_coefficient_pow_freq (a : UnitAddCircle → ℝ)
    (ha : ContDiff ℝ ∞ (fun s : ℝ => a (s : UnitAddCircle)))
    (n : ℕ) {k : ℤ} (hk : k ≠ 0) :
    (2 * Real.pi * Complex.I * k) ^ n *
        fourierCoeff (fun t => (a t : ℂ)) k =
      fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
        (fun t : ℝ =>
          (iteratedDeriv n (fun s : ℝ => a (s : UnitAddCircle)) t : ℂ)) k := by
  rw [fourier_coefficient_eq_fourier_coefficient_on]
  exact fourier_coefficient_on_pow_freq (cont_diff_lift a ha) (periodic_lift a) hk

lemma factorial_rpow_le (n : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) :
    (n.factorial : ℝ) ^ σ ≤ ((n : ℝ) ^ σ) ^ n := by
  calc
    (n.factorial : ℝ) ^ σ ≤ ((n : ℝ) ^ n) ^ σ := by
      apply Real.rpow_le_rpow (by positivity) _ hσ
      exact_mod_cast Nat.factorial_le_pow n
    _ = ((n : ℝ) ^ σ) ^ n := by
      calc
        ((n : ℝ) ^ n) ^ σ = (n : ℝ) ^ ((n : ℝ) * σ) := by
          simpa only [Real.rpow_natCast] using
            (Real.rpow_mul (x := (n : ℝ)) (by positivity) (n : ℝ) σ).symm
        _ = (n : ℝ) ^ (σ * (n : ℝ)) := by rw [mul_comm]
        _ = ((n : ℝ) ^ σ) ^ n := by
          simpa only [Real.rpow_natCast] using
            (Real.rpow_mul (x := (n : ℝ)) (by positivity) σ (n : ℝ))

lemma large_rpow_floor_bound {σ C R : ℝ} (_hσ : 0 < σ) (hC : 0 ≤ C) (_hR : 0 ≤ R) :
    ∃ K : ℝ, 0 < K ∧ ∀ q : ℝ, K ≤ q →
      C * (max |R| 1 / (2 * Real.pi * Real.sqrt q)) ^
          Nat.floor (q ^ (1 / (2 * σ))) ≤
        C * Real.exp (-(Nat.floor (q ^ (1 / (2 * σ))) : ℝ)) := by
  let ρ : ℝ := max |R| 1
  let γ : ℝ := 1 / (2 * σ)
  let K : ℝ := (ρ * Real.exp 1 / Real.pi) ^ 2
  have hρ : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hK : 0 < K := sq_pos_of_pos (div_pos (mul_pos hρ (Real.exp_pos 1)) Real.pi_pos)
  refine ⟨K, hK, ?_⟩
  intro q hq
  change C * (ρ / (2 * Real.pi * Real.sqrt q)) ^ Nat.floor (q ^ γ) ≤
    C * Real.exp (-(Nat.floor (q ^ γ) : ℝ))
  have hqpos : 0 < q := lt_of_lt_of_le hK hq
  have hsqrt : ρ * Real.exp 1 / Real.pi ≤ Real.sqrt q := by
    have h := Real.sqrt_le_sqrt hq
    dsimp [K] at hq
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg
      (div_nonneg (mul_nonneg hρ.le (Real.exp_pos 1).le) Real.pi_pos.le)] at h
    exact h
  have hexp : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hbase : ρ / (2 * Real.pi * Real.sqrt q) ≤ Real.exp (-1) := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * Real.pi * Real.sqrt q)]
    have hmul := mul_le_mul_of_nonneg_left hsqrt
      (show 0 ≤ 2 * Real.pi * Real.exp (-1) by positivity)
    have hcancel : 2 * Real.pi * Real.exp (-1) *
        (ρ * Real.exp 1 / Real.pi) = 2 * ρ := by
      calc
        _ = 2 * ρ * (Real.exp 1 * Real.exp (-1)) := by
          field_simp
        _ = 2 * ρ := by rw [hexp]; ring
    rw [hcancel] at hmul
    nlinarith [hmul]
  have hbase_nonneg : 0 ≤ ρ / (2 * Real.pi * Real.sqrt q) := by positivity
  have hpow := pow_le_pow_left₀ hbase_nonneg hbase
    (Nat.floor (q ^ γ))
  rw [← Real.exp_nat_mul] at hpow
  calc
    C * (ρ / (2 * Real.pi * Real.sqrt q)) ^ Nat.floor (q ^ γ) ≤
        C * Real.exp ((Nat.floor (q ^ γ) : ℝ) * -1) :=
      mul_le_mul_of_nonneg_left hpow hC
    _ = C * Real.exp (-(Nat.floor (q ^ γ) : ℝ)) := by
      congr 2
      ring

lemma fourier_coefficient_eventual_gevrey (a : UnitAddCircle → ℝ)
    (ha : ContDiff ℝ ∞ (fun s : ℝ => a (s : UnitAddCircle)))
    {σ C R : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hbound : ∀ (n : ℕ) (t : ℝ),
      |iteratedDeriv n (fun s : ℝ => a (s : UnitAddCircle)) t| ≤
        C * R ^ n * (n.factorial : ℝ) ^ σ) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℤ, K ≤ |(k : ℝ)| →
      ‖fourierCoeff (fun t => (a t : ℂ)) k‖ ≤
        C * Real.exp 1 * Real.exp (-|(k : ℝ)| ^ (1 / (2 * σ))) := by
  let ρ : ℝ := max |R| 1
  let γ : ℝ := 1 / (2 * σ)
  have hγ : γ * σ = 1 / 2 := by
    dsimp [γ]
    field_simp
  obtain ⟨K, hK, hlarge⟩ := large_rpow_floor_bound (R := R) hσ hC hR
  refine ⟨K, hK, ?_⟩
  intro k hkK
  have hqpos : 0 < |(k : ℝ)| := lt_of_lt_of_le hK hkK
  have hk : k ≠ 0 := by
    intro h
    subst k
    simp at hqpos
  let q : ℝ := |(k : ℝ)|
  let n : ℕ := Nat.floor (q ^ γ)
  have hq : 0 ≤ q := hqpos.le
  have hqne : q ≠ 0 := ne_of_gt hqpos
  have hn : (n : ℝ) ≤ q ^ γ := Nat.floor_le (Real.rpow_nonneg hq γ)
  have hnσ : (n : ℝ) ^ σ ≤ Real.sqrt q := by
    calc
      (n : ℝ) ^ σ ≤ (q ^ γ) ^ σ :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) hn hσ.le
      _ = q ^ (γ * σ) := (Real.rpow_mul hq γ σ).symm
      _ = q ^ (1 / 2 : ℝ) := by rw [hγ]
      _ = Real.sqrt q := (Real.sqrt_eq_rpow q).symm
  have hRn : R ^ n ≤ ρ ^ n :=
    pow_le_pow_left₀ hR ((le_abs_self R).trans (le_max_left |R| 1)) n
  have hfac := factorial_rpow_le n hσ.le
  have hderiv := fourier_coefficient_norm_le_deriv a ha (σ := σ) C R hC hR hbound n hk
  have hlarge' := hlarge q hkK
  change C * (ρ / (2 * Real.pi * Real.sqrt q)) ^ n ≤ C * Real.exp (-(n : ℝ)) at hlarge'
  calc
    ‖fourierCoeff (fun t => (a t : ℂ)) k‖ ≤
        C * R ^ n * (n.factorial : ℝ) ^ σ / (2 * Real.pi * q) ^ n := hderiv
    _ ≤ C * ρ ^ n * ((n : ℝ) ^ σ) ^ n / (2 * Real.pi * q) ^ n := by
      gcongr
    _ = C * (ρ * (n : ℝ) ^ σ / (2 * Real.pi * q)) ^ n := by
      rw [div_pow, mul_pow, mul_pow]
      ring
    _ ≤ C * (ρ * Real.sqrt q / (2 * Real.pi * q)) ^ n := by
      gcongr
    _ = C * (ρ / (2 * Real.pi * Real.sqrt q)) ^ n := by
      congr 2
      field_simp [hqne, ne_of_gt (Real.sqrt_pos.mpr hqpos)]
      rw [Real.sq_sqrt hq]
    _ ≤ C * Real.exp (-(n : ℝ)) := hlarge'
    _ ≤ C * Real.exp 1 * Real.exp (-q ^ γ) := by
      have hfloor := Nat.lt_floor_add_one (q ^ γ)
      have hexp : Real.exp (-(n : ℝ)) ≤ Real.exp 1 * Real.exp (-q ^ γ) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        dsimp [n] at *
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hexp hC]

lemma gevrey_fourier_decay (a b c : UnitAddCircle → ℝ)
    (ha : ContDiff ℝ ∞ (fun s : ℝ => a (s : UnitAddCircle)))
    (hb : ContDiff ℝ ∞ (fun s : ℝ => b (s : UnitAddCircle)))
    (hc : ContDiff ℝ ∞ (fun s : ℝ => c (s : UnitAddCircle)))
    {σ C₀ R : ℝ} (hσ : 0 < σ) (hC₀ : 0 ≤ C₀) (hR : 0 ≤ R)
    (ha' : ∀ (n : ℕ) (t : ℝ),
      |iteratedDeriv n (fun s : ℝ => a (s : UnitAddCircle)) t| ≤
        C₀ * R ^ n * (n.factorial : ℝ) ^ σ)
    (hb' : ∀ (n : ℕ) (t : ℝ),
      |iteratedDeriv n (fun s : ℝ => b (s : UnitAddCircle)) t| ≤
        C₀ * R ^ n * (n.factorial : ℝ) ^ σ)
    (hc' : ∀ (n : ℕ) (t : ℝ),
      |iteratedDeriv n (fun s : ℝ => c (s : UnitAddCircle)) t| ≤
        C₀ * R ^ n * (n.factorial : ℝ) ^ σ) :
    ∃ β c₀ C : ℝ, 0 < β ∧ 0 < c₀ ∧ 0 < C ∧
      ∀ k : ℤ,
        ‖fourierCoeff (fun t => (a t : ℂ)) k‖ +
          ‖fourierCoeff (fun t => (b t : ℂ)) k‖ +
          ‖fourierCoeff (fun t => (c t : ℂ)) k‖ ≤
        C * Real.exp (-c₀ * |(k : ℝ)| ^ β) := by
  let β : ℝ := 1 / (2 * σ)
  have hβ : 0 < β := by dsimp [β]; positivity
  obtain ⟨Ka, hKa, haK⟩ :=
    fourier_coefficient_eventual_gevrey a ha hσ hC₀ hR ha'
  obtain ⟨Kb, hKb, hbK⟩ :=
    fourier_coefficient_eventual_gevrey b hb hσ hC₀ hR hb'
  obtain ⟨Kc, hKc, hcK⟩ :=
    fourier_coefficient_eventual_gevrey c hc hσ hC₀ hR hc'
  let K : ℝ := max Ka (max Kb Kc)
  let M : ℕ := Nat.ceil K
  let S : ℝ :=
    ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
      (‖fourierCoeff (fun t => (a t : ℂ)) k‖ +
        ‖fourierCoeff (fun t => (b t : ℂ)) k‖ +
        ‖fourierCoeff (fun t => (c t : ℂ)) k‖)
  let C : ℝ := max 1 (3 * C₀ * Real.exp 1) + S * Real.exp ((M : ℝ) ^ β)
  have hS : 0 ≤ S := by
    dsimp [S]
    positivity
  have hC : 0 < C := by
    dsimp [C]
    have : 0 < max 1 (3 * C₀ * Real.exp 1) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    positivity
  refine ⟨β, 1, C, hβ, by norm_num, hC, ?_⟩
  intro k
  let q : ℝ := |(k : ℝ)|
  have hq : 0 ≤ q := abs_nonneg _
  by_cases hqM : q ≤ (M : ℝ)
  · have hmem : k ∈ Finset.Icc (-(M : ℤ)) M := by
      rw [Finset.mem_Icc]
      have hint : |k| ≤ (M : ℤ) := by
        exact_mod_cast (show |(k : ℝ)| ≤ (M : ℝ) from hqM)
      exact abs_le.mp hint
    have hleS : ‖fourierCoeff (fun t => (a t : ℂ)) k‖ +
          ‖fourierCoeff (fun t => (b t : ℂ)) k‖ +
          ‖fourierCoeff (fun t => (c t : ℂ)) k‖ ≤ S := by
      dsimp [S]
      exact Finset.single_le_sum
        (f := fun i =>
          ‖fourierCoeff (fun t => (a t : ℂ)) i‖ +
            ‖fourierCoeff (fun t => (b t : ℂ)) i‖ +
            ‖fourierCoeff (fun t => (c t : ℂ)) i‖)
        (fun i hi => by positivity) hmem
    have hSC : S * Real.exp ((M : ℝ) ^ β) ≤ C := by
      dsimp [C]
      exact le_add_of_nonneg_left
        (a := S * Real.exp ((M : ℝ) ^ β)) (b := max 1 (3 * C₀ * Real.exp 1))
        (by positivity)
    have hrpow : q ^ β ≤ (M : ℝ) ^ β :=
      Real.rpow_le_rpow hq hqM hβ.le
    have hexp : Real.exp (-(M : ℝ) ^ β) ≤ Real.exp (-q ^ β) :=
      Real.exp_le_exp.mpr (neg_le_neg hrpow)
    have hid : S = (S * Real.exp ((M : ℝ) ^ β)) * Real.exp (-(M : ℝ) ^ β) := by
      rw [mul_assoc, ← Real.exp_add]
      simp
    change ‖fourierCoeff (fun t => (a t : ℂ)) k‖ +
        ‖fourierCoeff (fun t => (b t : ℂ)) k‖ +
        ‖fourierCoeff (fun t => (c t : ℂ)) k‖ ≤ C * Real.exp (-1 * q ^ β)
    calc
      _ ≤ S := hleS
      _ = (S * Real.exp ((M : ℝ) ^ β)) * Real.exp (-(M : ℝ) ^ β) := hid
      _ ≤ C * Real.exp (-(M : ℝ) ^ β) :=
        mul_le_mul_of_nonneg_right hSC (Real.exp_pos _).le
      _ ≤ C * Real.exp (-q ^ β) :=
        mul_le_mul_of_nonneg_left hexp hC.le
      _ = C * Real.exp (-1 * q ^ β) := by congr 2; ring
  · have hMq : (M : ℝ) ≤ q := le_of_not_ge hqM
    have hKq : K ≤ q := (Nat.le_ceil K).trans hMq
    have haK' : ‖fourierCoeff (fun t => (a t : ℂ)) k‖ ≤
        C₀ * Real.exp 1 * Real.exp (-q ^ β) :=
      haK k (by simpa [β] using (le_max_left Ka (max Kb Kc)).trans hKq)
    have hbK' : ‖fourierCoeff (fun t => (b t : ℂ)) k‖ ≤
        C₀ * Real.exp 1 * Real.exp (-q ^ β) :=
      hbK k (by simpa [β] using ((le_max_left Kb Kc).trans (le_max_right Ka _)).trans hKq)
    have hcK' : ‖fourierCoeff (fun t => (c t : ℂ)) k‖ ≤
        C₀ * Real.exp 1 * Real.exp (-q ^ β) :=
      hcK k (by simpa [β] using ((le_max_right Kb Kc).trans (le_max_right Ka _)).trans hKq)
    have hsum : ‖fourierCoeff (fun t => (a t : ℂ)) k‖ +
          ‖fourierCoeff (fun t => (b t : ℂ)) k‖ +
          ‖fourierCoeff (fun t => (c t : ℂ)) k‖ ≤
        3 * C₀ * Real.exp 1 * Real.exp (-q ^ β) := by
      linarith
    have h3C : 3 * C₀ * Real.exp 1 ≤ C := by
      dsimp [C]
      exact (le_max_right _ _).trans (le_add_of_nonneg_right (mul_nonneg hS (Real.exp_pos _).le))
    change ‖fourierCoeff (fun t => (a t : ℂ)) k‖ +
        ‖fourierCoeff (fun t => (b t : ℂ)) k‖ +
        ‖fourierCoeff (fun t => (c t : ℂ)) k‖ ≤ C * Real.exp (-1 * q ^ β)
    calc
      _ ≤ 3 * C₀ * Real.exp 1 * Real.exp (-q ^ β) := hsum
      _ ≤ C * Real.exp (-q ^ β) :=
        mul_le_mul_of_nonneg_right h3C (Real.exp_pos _).le
      _ = C * Real.exp (-1 * q ^ β) := by congr 2; ring

lemma continuous_lift (a : UnitAddCircle → ℝ)
    (ha : ContDiff ℝ ∞ (fun s : ℝ => a (s : UnitAddCircle))) : Continuous a := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  change Continuous (fun s : ℝ => a (s : UnitAddCircle))
  exact ha.continuous

end MobiusHeisenberg.Heisenberg.Skew.Gevrey
