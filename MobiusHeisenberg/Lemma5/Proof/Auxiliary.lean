import MobiusHeisenberg.Lemma5.Main

open scoped NNReal
open scoped MobiusHeisenberg.Heisenberg.Metric

namespace MobiusHeisenberg.Heisenberg.Fourier.Construction

open MobiusHeisenberg

@[simp] lemma rmul_one (y : MobiusHeisenberg.Heisenberg.Nilmanifold) : y.rmul 1 = y := by
  induction y using MobiusHeisenberg.Heisenberg.Nilmanifold.ind_mk with
  | h g =>
    change Quotient.map' (fun x : MobiusHeisenberg.Heisenberg.Group => x * 1) _ (Quotient.mk _ g) = Quotient.mk _ g
    rw [Quotient.map'_mk, mul_one]

@[simp] lemma rmul_mul (y : MobiusHeisenberg.Heisenberg.Nilmanifold) (a b : MobiusHeisenberg.Heisenberg.Group) :
    y.rmul (a * b) = (y.rmul a).rmul b := by
  induction y using MobiusHeisenberg.Heisenberg.Nilmanifold.ind_mk with
  | h g =>
    change Quotient.map' (fun x : MobiusHeisenberg.Heisenberg.Group => x * (a * b)) _ (Quotient.mk _ g) =
      Quotient.map' (fun x : MobiusHeisenberg.Heisenberg.Group => x * b) _
        (Quotient.map' (fun x : MobiusHeisenberg.Heisenberg.Group => x * a) _ (Quotient.mk _ g))
    rw [Quotient.map'_mk, Quotient.map'_mk, Quotient.map'_mk, mul_assoc]

lemma rmul_cancel {y : MobiusHeisenberg.Heisenberg.Nilmanifold} {a b : MobiusHeisenberg.Heisenberg.Group} (h : a * b = 1) :
    (y.rmul a).rmul b = y := by
  rw [← rmul_mul, h, rmul_one]

lemma iter_skew {φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group} {α : ℝ} (m : ℕ)
    (t : UnitAddCircle) (y : MobiusHeisenberg.Heisenberg.Nilmanifold) :
    (MobiusHeisenberg.Heisenberg.Skew.skew_product φ α)^[m] (t, y) =
      (t + m • (α : UnitAddCircle), y.rmul (MobiusHeisenberg.Heisenberg.Fourier.cocycle_product φ α m t)) := by
  induction m generalizing t y with
  | zero => simp [MobiusHeisenberg.Heisenberg.Fourier.cocycle_product]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [MobiusHeisenberg.Heisenberg.Skew.skew_product, add_nsmul, one_nsmul]
    rw [← rmul_mul, MobiusHeisenberg.Heisenberg.Fourier.coc_prod_succ]
    congr 1
    exact add_assoc _ _ _

lemma coc_prod_mul_b {φ B : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group} {α : ℝ} {C : MobiusHeisenberg.Heisenberg.Group}
    (h : ∀ t, φ t * B (t + (α : UnitAddCircle)) = B t * C)
    (m : ℕ) (t : UnitAddCircle) :
    MobiusHeisenberg.Heisenberg.Fourier.cocycle_product φ α m t * B (t + m • (α : UnitAddCircle)) =
      B t * C ^ m := by
  induction m generalizing t with
  | zero => simp [MobiusHeisenberg.Heisenberg.Fourier.cocycle_product]
  | succ m ih =>
    rw [MobiusHeisenberg.Heisenberg.Fourier.coc_prod_succ, pow_succ]
    calc
      _ = (MobiusHeisenberg.Heisenberg.Fourier.cocycle_product φ α m t *
            φ (t + m • (α : UnitAddCircle))) *
          B ((t + m • (α : UnitAddCircle)) + (α : UnitAddCircle)) := by
            congr 2
            simp [add_assoc, succ_nsmul]
      _ = B t * C ^ m * C := by
        rw [mul_assoc, h, ← mul_assoc, ih]
      _ = B t * (C ^ m * C) := mul_assoc _ _ _

namespace Fourier

open Complex Filter Topology
open scoped Real

lemma cont_diff_fourier (k : ℤ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => fourier k (s : UnitAddCircle)) := by
  simp_rw [fourier_coe_apply]
  have h := (Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞))).const_smul
    (2 * Real.pi * Complex.I * (k : ℂ))
  convert h.cexp using 1
  ext x
  dsimp [Complex.ofRealCLM]
  congr 1
  ring

lemma iterated_deriv_mul_fourier (k : ℤ) (z : ℂ) (m : ℕ) :
    iteratedDeriv m (fun s : ℝ => z * fourier k (s : UnitAddCircle)) =
      fun s : ℝ => z * (2 * Real.pi * Complex.I * (k : ℂ)) ^ m * fourier k (s : UnitAddCircle) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    ext s
    rw [(hasDerivAt_fourier 1 k s).const_mul (z * (2 * Real.pi * Complex.I * (k : ℂ)) ^ m) |>.deriv]
    rw [pow_succ]
    simp only [Complex.ofReal_one  ]
    ring

lemma norm_freq_pow_le (k : ℤ) (m : ℕ) :
    ‖(2 * Real.pi * Complex.I * (k : ℂ)) ^ m‖ ≤
      (2 * Real.pi) ^ m * (1 + |(k : ℝ)|) ^ m := by
  rw [norm_pow, ← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _) _ m
  simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, norm_ofNat, Complex.norm_intCast, mul_one]
  exact mul_le_mul_of_nonneg_left (by linarith : |(k : ℝ)| ≤ 1 + |(k : ℝ)|)
    (by positivity)

/-- Polynomial factors times the geometric Fourier majorant. -/
noncomputable def weight (m : ℕ) (C c : ℝ) (k : ℤ) : ℝ :=
  |C| * (2 * Real.pi) ^ m * (1 + |(k : ℝ)|) ^ m * Real.exp (-|(k : ℝ)|)

lemma summable_weight (m : ℕ) (C c : ℝ) :
    Summable (weight m C c) := by
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ m * Real.exp (-(n : ℝ))) := by
    simpa only [neg_one_mul] using Real.summable_pow_mul_exp_neg_nat_mul m zero_lt_one
  have hpos := hbase.mul_left (|C| * (2 * Real.pi) ^ m * 2 ^ m)
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · apply hpos.of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [weight, Real.norm_of_nonneg (by positivity), Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hp : (1 + (n : ℝ)) ^ m ≤ (2 * (n : ℝ)) ^ m := by
      apply pow_le_pow_left₀ (by positivity) _ m
      linarith
    calc
      _ ≤ |C| * (2 * Real.pi) ^ m * (2 * (n : ℝ)) ^ m * Real.exp (-(n : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)
      _ = (|C| * (2 * Real.pi) ^ m * 2 ^ m) *
          ((n : ℝ) ^ m * Real.exp (-(n : ℝ))) := by rw [mul_pow]; ring
  · apply hpos.of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [weight, Real.norm_of_nonneg (by positivity), Int.cast_neg, Int.cast_natCast,
      abs_neg, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hp : (1 + (n : ℝ)) ^ m ≤ (2 * (n : ℝ)) ^ m := by
      apply pow_le_pow_left₀ (by positivity) _ m
      linarith
    calc
      _ ≤ |C| * (2 * Real.pi) ^ m * (2 * (n : ℝ)) ^ m * Real.exp (-(n : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)
      _ = (|C| * (2 * Real.pi) ^ m * 2 ^ m) *
          ((n : ℝ) ^ m * Real.exp (-(n : ℝ))) := by rw [mul_pow]; ring

lemma eventually_abs_int_ge (N : ℝ) :
    ∀ᶠ k : ℤ in Filter.cofinite, N ≤ |(k : ℝ)| := by
  rw [Filter.eventually_cofinite]
  apply Set.Finite.subset (Set.finite_Icc (-⌈N⌉ - 1) (⌈N⌉ + 1))
  intro k hk
  have hlt : |(k : ℝ)| < N := lt_of_not_ge hk
  have hle : |(k : ℝ)| ≤ (⌈N⌉ : ℝ) := hlt.le.trans (Int.le_ceil N)
  have hle' := abs_le.mp hle
  constructor
  · have hh : -(⌈N⌉ : ℤ) ≤ k := by exact_mod_cast hle'.1
    omega
  · have hh : k ≤ (⌈N⌉ : ℤ) := by exact_mod_cast hle'.2
    omega

lemma exp_neg_le_factorial_rpow {x c β : ℝ} (hx : 0 < x) (hc : 0 < c) (n : ℕ) :
    Real.exp (-c * x ^ β) ≤ (n.factorial : ℝ) * c⁻¹ ^ n * x ^ (-(n : ℝ) * β) := by
  have hxb : 0 < x ^ β := Real.rpow_pos_of_pos hx β
  have h := Real.pow_div_factorial_le_exp (x := c * x ^ β) (by positivity) n
  have hn : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hpos : 0 < (c * x ^ β) ^ n / (n.factorial : ℝ) := by positivity
  have hi := (inv_le_inv₀ (Real.exp_pos _) hpos).2 h
  rw [← Real.exp_neg, inv_div] at hi
  have hdiv : (n.factorial : ℝ) / (c * x ^ β) ^ n =
      (n.factorial : ℝ) * c⁻¹ ^ n * x ^ (-(n : ℝ) * β) := by
    rw [div_eq_mul_inv, ← inv_pow, mul_inv_rev, mul_pow, ← Real.rpow_neg hx.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    simp only [inv_pow]
    have hexp : -(β * (n : ℝ)) = -(n : ℝ) * β := by ring
    rw [neg_mul, hexp]
    ring
  simpa only [neg_mul, hdiv] using hi

noncomputable def majorant_weight (m : ℕ) (C c β : ℝ) (n : ℕ) (k : ℤ) : ℝ :=
  |C| * (2 * Real.pi) ^ m * 2 ^ m * (n.factorial : ℝ) * c⁻¹ ^ n *
    |(k : ℝ)| ^ ((m : ℝ) - (n : ℝ) * β)

lemma summable_majorant_weight (m n : ℕ) {C c β : ℝ}
    (hb : 1 < (n : ℝ) * β - (m : ℝ)) : Summable (majorant_weight m C c β n) := by
  have hs := (Real.summable_abs_int_rpow hb).mul_left
    (|C| * (2 * Real.pi) ^ m * 2 ^ m * (n.factorial : ℝ) * c⁻¹ ^ n)
  convert hs using 1
  ext k
  simp only [majorant_weight]
  congr 2
  ring

noncomputable def decay_weight (m : ℕ) (C c β : ℝ) (k : ℤ) : ℝ :=
  |C| * (2 * Real.pi) ^ m * (1 + |(k : ℝ)|) ^ m * Real.exp (-c * |(k : ℝ)| ^ β)

lemma summable_decay_weight (m : ℕ) {C c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    Summable (decay_weight m C c β) := by
  let n := ⌈((m : ℝ) + 2) / β⌉₊
  have hn : (m : ℝ) + 2 ≤ (n : ℝ) * β := by
    apply (div_le_iff₀ hβ).1
    exact Nat.le_ceil _
  apply (summable_majorant_weight m n (C := C) (c := c) (β := β) (by dsimp [n]; linarith)).of_norm_bounded_eventually
  filter_upwards [eventually_abs_int_ge 1] with k hk
  have hkpos : 0 < |(k : ℝ)| := lt_of_lt_of_le zero_lt_one hk
  have hkne : k ≠ 0 := by
    intro h
    subst k
    norm_num at hk
  rw [decay_weight, Real.norm_of_nonneg (by positivity)]
  have hp : (1 + |(k : ℝ)|) ^ m ≤ (2 : ℝ) ^ m * |(k : ℝ)| ^ m := by
    calc
      _ ≤ (2 * |(k : ℝ)|) ^ m := by
        apply pow_le_pow_left₀ (by positivity) _ m
        have := abs_nonneg (k : ℝ)
        linarith
      _ = _ := mul_pow _ _ _
  have he := exp_neg_le_factorial_rpow (β := β) hkpos hc n
  calc
    _ ≤ |C| * (2 * Real.pi) ^ m * ((2 : ℝ) ^ m * |(k : ℝ)| ^ m) *
        ((n.factorial : ℝ) * c⁻¹ ^ n * |(k : ℝ)| ^ (-(n : ℝ) * β)) := by
      gcongr
    _ = majorant_weight m C c β n k := by
      unfold majorant_weight
      have hr : |(k : ℝ)| ^ m * |(k : ℝ)| ^ (-(n : ℝ) * β) =
          |(k : ℝ)| ^ ((m : ℝ) - (n : ℝ) * β) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hkpos]
        congr 1
        push_cast
        ring
      calc
        _ = |C| * (2 * Real.pi) ^ m * 2 ^ m * (n.factorial : ℝ) * c⁻¹ ^ n *
            (|(k : ℝ)| ^ m * |(k : ℝ)| ^ (-(n : ℝ) * β)) := by ring
        _ = _ := by rw [hr]

lemma summable_coefficient_of_decay {a : UnitAddCircle → ℝ} {C c β : ℝ} (hc : 0 < c)
    (hβ : 0 < β)
    (hdec : ∀ k : ℤ, ‖fourierCoeff (fun t => (a t : ℂ)) k‖ ≤
      C * Real.exp (-c * |(k : ℝ)| ^ β)) :
    Summable (fourierCoeff (fun t => (a t : ℂ))) := by
  have hC : 0 ≤ C := by
    have hz : (0 : ℝ) ^ β = 0 := Real.zero_rpow hβ.ne'
    have h := hdec 0
    simp only [Int.cast_zero, abs_zero, hz, mul_zero, Real.exp_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  apply (summable_decay_weight 0 hc hβ).of_norm_bounded_eventually
  filter_upwards [] with k
  simp only [decay_weight, pow_zero, mul_one]
  rw [abs_of_nonneg hC]
  simpa only [pow_zero, mul_one] using hdec k

lemma cont_diff_series_of_decay {a : UnitAddCircle → ℝ} {C c β : ℝ} (hc : 0 < c)
    (hβ : 0 < β)
    (hdec : ∀ k : ℤ, ‖fourierCoeff (fun t => (a t : ℂ)) k‖ ≤
      C * Real.exp (-c * |(k : ℝ)| ^ β)) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun s : ℝ => ∑' k : ℤ, fourierCoeff (fun t => (a t : ℂ)) k * fourier k (s : UnitAddCircle)) := by
  have hC : 0 ≤ C := by
    have hz : (0 : ℝ) ^ β = 0 := Real.zero_rpow hβ.ne'
    have h := hdec 0
    simp only [Int.cast_zero, abs_zero, hz, mul_zero, Real.exp_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  apply contDiff_tsum (v := fun m k => decay_weight m C c β k)
  · intro k
    exact ContDiff.const_smul (fourierCoeff (fun t => (a t : ℂ)) k) (cont_diff_fourier k)
  · intro m hm
    exact summable_decay_weight m hc hβ
  · intro m k s hm
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iterated_deriv_mul_fourier,
      norm_mul, norm_mul]
    have hknorm : ‖fourier k (s : UnitAddCircle)‖ = 1 := by
      rw [fourier_coe_apply, Complex.norm_exp]
      simp
    rw [hknorm, mul_one]
    calc
      _ ≤ (C * Real.exp (-c * |(k : ℝ)| ^ β)) *
          ((2 * Real.pi) ^ m * (1 + |(k : ℝ)|) ^ m) := by
        exact mul_le_mul (hdec k) (norm_freq_pow_le k m) (norm_nonneg _) (by positivity)
      _ = decay_weight m C c β k := by simp only [decay_weight, abs_of_nonneg hC]; ring

end Fourier

end MobiusHeisenberg.Heisenberg.Fourier.Construction
