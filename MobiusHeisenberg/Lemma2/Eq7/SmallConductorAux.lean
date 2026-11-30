import MobiusHeisenberg.Defs
import MobiusHeisenberg.External

namespace MobiusHeisenberg.PeriodicModel.SmallConductor

open scoped ArithmeticFunction.Moebius

lemma prod_ratio_le_card_add_one (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    (∏ p ∈ s, (p : ℝ) / ((p : ℝ) - 1)) ≤ (s.card : ℝ) + 1 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
      have ha2 : 2 ≤ a := hs a (by simp)
      have hs2 : ∀ p ∈ s, 2 ≤ p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
      have has : a ∉ s := by
        intro hmem
        exact (lt_irrefl a) (ha a hmem)
      have hcard : s.card ≤ a - 2 := by
        have hsub : s ⊆ Finset.Ico 2 a := by
          intro p hp
          exact Finset.mem_Ico.mpr ⟨hs2 p hp, ha p hp⟩
        simpa using Finset.card_le_card hsub
      have hacard : s.card + 2 ≤ a := by omega
      have hacardR : (s.card : ℝ) + 2 ≤ (a : ℝ) := by exact_mod_cast hacard
      have hdena : 0 < (a : ℝ) - 1 := by
        have : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by omega)
        linarith
      have hdenc : 0 < (s.card : ℝ) + 1 := by positivity
      have hf : (a : ℝ) / ((a : ℝ) - 1) ≤
          ((s.card : ℝ) + 2) / ((s.card : ℝ) + 1) := by
        rw [div_le_div_iff₀ hdena hdenc]
        nlinarith
      have hfa0 : 0 ≤ (a : ℝ) / ((a : ℝ) - 1) := by positivity
      calc
        (∏ p ∈ insert a s, (p : ℝ) / ((p : ℝ) - 1)) =
            (a : ℝ) / ((a : ℝ) - 1) * ∏ p ∈ s, (p : ℝ) / ((p : ℝ) - 1) := by
              rw [Finset.prod_insert has]
        _ ≤ (a : ℝ) / ((a : ℝ) - 1) * ((s.card : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (ih hs2) hfa0
        _ ≤ ((s.card : ℝ) + 2) / ((s.card : ℝ) + 1) * ((s.card : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hf hdenc.le
        _ = (s.card : ℝ) + 2 := div_mul_cancel₀ _ hdenc.ne'
        _ = ((insert a s).card : ℝ) + 1 := by simp [has]; ring

lemma prime_factors_ratio_le (n : ℕ) :
    (∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) ≤
      (n.primeFactors.card : ℝ) + 1 := by
  apply prod_ratio_le_card_add_one
  intro p hp
  have := (Nat.prime_of_mem_primeFactors hp).two_le
  exact this

lemma totient_ratio_le_card_add_one (n : ℕ) (hn : 0 < n) :
    (n : ℝ) / (n.totient : ℝ) ≤ (n.primeFactors.card : ℝ) + 1 := by
  let S := n.primeFactors
  let P : ℕ := ∏ p ∈ S, p
  let D : ℕ := ∏ p ∈ S, (p - 1)
  have hP : (0 : ℝ) < P := by
    dsimp [P, S]
    exact_mod_cast Finset.prod_pos (fun p hp => Nat.pos_of_mem_primeFactors hp)
  have hD : (0 : ℝ) < D := by
    dsimp [D, S]
    exact_mod_cast Finset.prod_pos (fun p hp =>
      Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt)
  have hφ : (0 : ℝ) < n.totient := by exact_mod_cast (Nat.totient_pos.mpr hn)
  have hPdvd : P ∣ n := Nat.prod_primeFactors_dvd n
  have heq : n.totient * P = n * D := by
    rw [Nat.totient_eq_div_primeFactors_mul]
    change ((n / P) * D) * P = n * D
    calc
      ((n / P) * D) * P = (P * (n / P)) * D := by ring
      _ = n * D := by rw [Nat.mul_div_cancel' hPdvd]
  have hDcast : (D : ℝ) = ∏ p ∈ S, ((p : ℝ) - 1) := by
    dsimp [D, S]
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (by have := (Nat.prime_of_mem_primeFactors hp).pos; omega)]
    norm_num
  have hratio : (P : ℝ) / (D : ℝ) ≤ (S.card : ℝ) + 1 := by
    dsimp [P]
    rw [Nat.cast_prod]
    change (∏ p ∈ S, (p : ℝ)) / (D : ℝ) ≤ (S.card : ℝ) + 1
    rw [hDcast, ← Finset.prod_div_distrib]
    exact prime_factors_ratio_le n
  have hPbound : (P : ℝ) ≤ ((S.card : ℝ) + 1) * (D : ℝ) :=
    (div_le_iff₀ hD).mp hratio
  have heqR : (n.totient : ℝ) * (P : ℝ) = (n : ℝ) * (D : ℝ) := by
    exact_mod_cast heq
  have hmain : (n : ℝ) ≤ (n.totient : ℝ) * ((S.card : ℝ) + 1) := by
    have hle : (n : ℝ) * (D : ℝ) <=
        ((n.totient : ℝ) * ((S.card : ℝ) + 1)) * (D : ℝ) := by
      calc
        (n : ℝ) * (D : ℝ) = (n.totient : ℝ) * (P : ℝ) := heqR.symm
        _ ≤ (n.totient : ℝ) * (((S.card : ℝ) + 1) * (D : ℝ)) :=
          mul_le_mul_of_nonneg_left hPbound hφ.le
        _ = ((n.totient : ℝ) * ((S.card : ℝ) + 1)) * (D : ℝ) := by ring
    exact (mul_le_mul_iff_left₀ hD).mp hle
  rw [div_le_iff₀ hφ]
  nlinarith

lemma two_pow_card_prime_factors_le (n : ℕ) (hn : 0 < n) :
    (2 : ℝ) ^ n.primeFactors.card ≤ (n : ℝ) := by
  calc
    (2 : ℝ) ^ n.primeFactors.card = ∏ p ∈ n.primeFactors, (2 : ℝ) := by simp
      _ ≤ ∏ p ∈ n.primeFactors, (p : ℝ) := by
        apply Finset.prod_le_prod₀
        · intro p hp
          positivity
        · intro p hp
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ (n : ℝ) := by
        have hle : (∏ p ∈ n.primeFactors, p) ≤ n :=
          Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
        simpa using (Nat.cast_le.mpr hle :
          ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) ≤ (n : ℝ))

lemma totient_ratio_le_log (n : ℕ) (hn : 0 < n) :
    (n : ℝ) / (n.totient : ℝ) ≤ 2 * (Real.log n + 1) := by
  have hcard : (n.primeFactors.card : ℝ) ≤ 2 * Real.log n := by
    have hlog : Real.log ((2 : ℝ) ^ n.primeFactors.card) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) (two_pow_card_prime_factors_le n hn)
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hhalf : (n.primeFactors.card : ℝ) / 2 ≤ Real.log n := by
      nlinarith [mul_nonneg (Nat.cast_nonneg n.primeFactors.card) (sub_nonneg.mpr hlog2)]
    linarith
  calc
    (n : ℝ) / (n.totient : ℝ) ≤ (n.primeFactors.card : ℝ) + 1 :=
      totient_ratio_le_card_add_one n hn
    _ ≤ 2 * Real.log n + 1 := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))]
    _ ≤ 2 * (Real.log n + 1) := by nlinarith

noncomputable def to_complex {n : ℕ} (χ : DirichletCharacter ℝ n) :
    DirichletCharacter ℂ n :=
  χ.ringHomComp Complex.ofRealHom

@[simp] lemma to_complex_apply {n : ℕ} (χ : DirichletCharacter ℝ n) (a : ZMod n) :
    to_complex χ a = (χ a : ℂ) := rfl

lemma to_complex_change_level {n m : ℕ} [NeZero m] (h : n ∣ m)
    (χ : DirichletCharacter ℝ n) :
    to_complex (DirichletCharacter.changeLevel h χ) =
      DirichletCharacter.changeLevel h (to_complex χ) := by
  apply MulChar.ext
  intro u
  simp [to_complex_apply, DirichletCharacter.changeLevel_def, ZMod.unitsMap_val]

lemma conductor_to_complex_le {n : ℕ} [NeZero n] (χ : DirichletCharacter ℝ n) :
    (to_complex χ).conductor ≤ χ.conductor := by
  apply Nat.sInf_le
  refine ⟨χ.conductor_dvd_level, to_complex χ.primitiveCharacter, ?_⟩
  rw [← to_complex_change_level]
  exact congrArg to_complex χ.changeLevel_primitiveCharacter.symm

lemma real_character_sq_eq_one {n : ℕ} (χ : DirichletCharacter ℝ n) :
    χ ^ 2 = 1 := by
  apply MulChar.ext
  intro u
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
  have hn : ‖χ (u : ZMod n)‖ = 1 := χ.unit_norm_eq_one u
  rw [Real.norm_eq_abs] at hn
  have hs : (χ (u : ZMod n)) ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) hn
    simpa only [one_pow, sq_abs] using h
  exact hs

lemma to_complex_sq_eq_one {n : ℕ} (χ : DirichletCharacter ℝ n) :
    (to_complex χ) ^ 2 = 1 := by
  change (χ.ringHomComp Complex.ofRealHom) ^ 2 = 1
  rw [MulChar.ringHomComp_pow, real_character_sq_eq_one, MulChar.ringHomComp_one]

lemma primitive_character_to_complex_sq_eq_one {n : ℕ} [NeZero n]
    (χ : DirichletCharacter ℝ n) :
    ((to_complex χ).primitiveCharacter) ^ 2 = 1 := by
  let χC := to_complex χ
  apply MulChar.ext
  intro u
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
  obtain ⟨v, hv⟩ := (ZMod.unitsMap_surjective (n := χC.conductor) (m := n)
    χC.conductor_dvd_level) u
  rw [← hv]
  have hcop : IsCoprime (((v : ZMod n).val : ℕ) : ℤ) (n : ℤ) := by
    exact_mod_cast ZMod.val_coe_unit_coprime v
  have heq := DirichletCharacter.primitiveCharacter_apply_of_isCoprime χC
    (a := (((v : ZMod n).val : ℕ) : ℤ)) (by exact_mod_cast hcop)
  have heq' : χC.primitiveCharacter (ZMod.unitsMap χC.conductor_dvd_level v : ZMod χC.conductor) =
      χC (v : ZMod n) := by
    simpa [ZMod.unitsMap_val] using heq
  rw [heq']
  have hsq : (χC (v : ZMod n)) ^ 2 = 1 := by
    have h := congrArg (fun ρ : DirichletCharacter ℂ n => ρ (v : ZMod n))
      (to_complex_sq_eq_one χ)
    rwa [MulChar.pow_apply' χC two_ne_zero (v : ZMod n),
      MulChar.one_apply v.isUnit] at h
  exact hsq

lemma sum_moebius_primitive_to_complex {n Y : ℕ} [NeZero n]
    (χ : DirichletCharacter ℝ n) :
    (∑ m ∈ (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m n),
      ((μ m : ℤ) : ℂ) * (to_complex χ).primitiveCharacter (m : ZMod (to_complex χ).conductor)) =
    ((∑ m ∈ (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m n),
      ((μ m : ℤ) : ℝ) * χ (m : ZMod n) : ℝ) : ℂ) := by
  have hterm : ∀ m ∈ (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m n),
      ((μ m : ℤ) : ℂ) * (to_complex χ).primitiveCharacter (m : ZMod (to_complex χ).conductor) =
        ((((μ m : ℤ) : ℝ) * χ (m : ZMod n) : ℝ) : ℂ) := by
    intro m hm
    have hcop : Nat.Coprime m n := (Finset.mem_filter.mp hm).2
    have hcopZ : IsCoprime (m : ℤ) (n : ℤ) := by exact_mod_cast hcop
    have hprim := DirichletCharacter.primitiveCharacter_apply_of_isCoprime (to_complex χ)
      (a := (m : ℤ)) hcopZ
    have hprim' : (to_complex χ).primitiveCharacter (m : ZMod (to_complex χ).conductor) =
        to_complex χ (m : ZMod n) := by
      simpa using hprim
    rw [hprim', to_complex_apply, Complex.ofReal_mul, Complex.ofReal_intCast]
  calc
    (∑ m ∈ (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m n),
      ((μ m : ℤ) : ℂ) * (to_complex χ).primitiveCharacter
        (m : ZMod (to_complex χ).conductor)) =
      ∑ m ∈ (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m n),
        ((((μ m : ℤ) : ℝ) * χ (m : ZMod n) : ℝ) : ℂ) :=
      Finset.sum_congr rfl hterm
    _ = ((∑ m ∈ (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m n),
      ((μ m : ℤ) : ℝ) * χ (m : ZMod n) : ℝ) : ℂ) :=
      (Complex.ofReal_sum _ _).symm

lemma norm_sum_moebius_primitive_to_complex {n Y : ℕ} [NeZero n]
    (χ : DirichletCharacter ℝ n) :
    ‖∑ m ∈ (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m n),
      ((μ m : ℤ) : ℂ) * (to_complex χ).primitiveCharacter
        (m : ZMod (to_complex χ).conductor)‖ =
    |∑ m ∈ (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m n),
      ((μ m : ℤ) : ℝ) * χ (m : ZMod n)| := by
  rw [sum_moebius_primitive_to_complex, Complex.norm_real, Real.norm_eq_abs]

lemma norm_sum_moebius_primitive_to_complex_of_dvd {n q Y : ℕ} [NeZero n]
    (hnq : n ∣ q) (χ : DirichletCharacter ℝ n) :
    ‖∑ m ∈ (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m q),
      ((μ m : ℤ) : ℂ) * (to_complex χ).primitiveCharacter
        (m : ZMod (to_complex χ).conductor)‖ =
    |∑ m ∈ (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m q),
      ((μ m : ℤ) : ℝ) * χ (m : ZMod n)| := by
  have hterm : ∀ m ∈ (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m q),
      ((μ m : ℤ) : ℂ) * (to_complex χ).primitiveCharacter
          (m : ZMod (to_complex χ).conductor) =
        ((((μ m : ℤ) : ℝ) * χ (m : ZMod n) : ℝ) : ℂ) := by
    intro m hm
    have hcop : Nat.Coprime m n := Nat.Coprime.of_dvd_right hnq (Finset.mem_filter.mp hm).2
    have hcopZ : IsCoprime (m : ℤ) (n : ℤ) := by exact_mod_cast hcop
    have hprim := DirichletCharacter.primitiveCharacter_apply_of_isCoprime (to_complex χ)
      (a := (m : ℤ)) hcopZ
    have hprim' : (to_complex χ).primitiveCharacter (m : ZMod (to_complex χ).conductor) =
        to_complex χ (m : ZMod n) := by
      simpa using hprim
    rw [hprim', to_complex_apply, Complex.ofReal_mul, Complex.ofReal_intCast]
  calc
    ‖∑ m ∈ (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m q),
      ((μ m : ℤ) : ℂ) * (to_complex χ).primitiveCharacter
        (m : ZMod (to_complex χ).conductor)‖ =
      ‖∑ m ∈ (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m q),
        ((((μ m : ℤ) : ℝ) * χ (m : ZMod n) : ℝ) : ℂ)‖ :=
      congrArg norm (Finset.sum_congr rfl hterm)
    _ = ‖((∑ m ∈ (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m q),
      ((μ m : ℤ) : ℝ) * χ (m : ZMod n) : ℝ) : ℂ)‖ :=
      congrArg norm (Complex.ofReal_sum _ _).symm
    _ = |∑ m ∈ (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m q),
      ((μ m : ℤ) : ℝ) * χ (m : ZMod n)| := by
      rw [Complex.norm_real, Real.norm_eq_abs]

lemma kappa_sum_eq_filter_q {N q d : ℕ} (hd : d ∣ q)
    (χ : DirichletCharacter ℝ (q / d)) :
    (∑ m ∈ Finset.Icc 1 (3 * N / d),
      if Nat.Coprime m d then ((μ m : ℤ) : ℝ) * χ (m : ZMod (q / d)) else 0) =
    ∑ m ∈ (Finset.Icc 1 (3 * N / d)).filter (fun m => Nat.Coprime m q),
      ((μ m : ℤ) : ℝ) * χ (m : ZMod (q / d)) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases hq : Nat.Coprime m q
  · have hmd : Nat.Coprime m d := Nat.Coprime.of_dvd_right hd hq
    rw [ite_eq_left hmd, ite_eq_left hq]
  · by_cases hmd : Nat.Coprime m d
    · have hqn : ¬ Nat.Coprime m (q / d) := by
        intro hmn
        apply hq
        have hqeq := Nat.mul_div_cancel' hd
        rw [← hqeq]
        exact hmd.mul_right hmn
      have hz : ¬ IsCoprime (m : ℤ) ((q / d : ℕ) : ℤ) := by exact_mod_cast hqn
      have hχ : χ (m : ZMod (q / d)) = 0 := by
        simpa using (DirichletCharacter.apply_eq_zero_iff χ (m : ℤ)).mpr hz
      rw [ite_eq_right hq, ite_eq_left hmd, hχ, mul_zero]
    · rw [ite_eq_right hmd, ite_eq_right hq]

lemma abs_sum_moebius_character_le_card {n : ℕ} (χ : DirichletCharacter ℝ n)
    (d Y : ℕ) :
    |∑ m ∈ Finset.Icc 1 Y,
      if Nat.Coprime m d then ((μ m : ℤ) : ℝ) * χ (m : ZMod n) else 0| ≤ Y := by
  calc
    |∑ m ∈ Finset.Icc 1 Y,
      if Nat.Coprime m d then ((μ m : ℤ) : ℝ) * χ (m : ZMod n) else 0| ≤
      ∑ m ∈ Finset.Icc 1 Y,
        |if Nat.Coprime m d then ((μ m : ℤ) : ℝ) * χ (m : ZMod n) else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 Y, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro m hm
      by_cases hmd : Nat.Coprime m d
      · rw [ite_eq_left hmd, abs_mul]
        have hμ : |((μ m : ℤ) : ℝ)| ≤ 1 := by
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := m))
        have hχ : |χ (m : ZMod n)| ≤ 1 := by
          simpa only [Real.norm_eq_abs] using χ.norm_le_one (m : ZMod n)
        nlinarith [abs_nonneg (((μ m : ℤ) : ℝ)), abs_nonneg (χ (m : ZMod n))]
      · rw [ite_eq_right hmd, abs_zero]
        exact zero_le_one
    _ = (Finset.Icc 1 Y).card := by simp
    _ = Y := by simp

lemma abs_kappa_le_totient_ratio {N q d : ℕ} (hN : 0 < N) (hd : 0 < d)
    (χ : DirichletCharacter ℝ (q / d)) :
    |MobiusHeisenberg.PeriodicModel.coefficient N q d χ| ≤ ((q / d : ℕ) : ℝ) / (Nat.totient (q / d) : ℝ) := by
  have hS := abs_sum_moebius_character_le_card χ d (3 * N / d)
  have hY : ((3 * N / d : ℕ) : ℝ) ≤ (3 * (N : ℝ)) / (d : ℝ) := by
    simpa using (Nat.cast_div_le (m := 3 * N) (n := d) :
      ((3 * N / d : ℕ) : ℝ) ≤ ((3 * N : ℕ) : ℝ) / (d : ℝ))
  have hratio : 0 ≤ ((q / d : ℕ) : ℝ) / (Nat.totient (q / d) : ℝ) := by positivity
  have hp : 0 ≤ (d : ℝ) / (3 * (N : ℝ)) := by positivity
  rw [MobiusHeisenberg.PeriodicModel.coefficient, abs_mul, abs_mul, abs_of_nonneg hratio, abs_of_nonneg hp]
  calc
    ((q / d : ℕ) : ℝ) / (Nat.totient (q / d) : ℝ) *
        ((d : ℝ) / (3 * (N : ℝ))) *
      |∑ m ∈ Finset.Icc 1 (3 * N / d),
        if Nat.Coprime m d then ((μ m : ℤ) : ℝ) * χ (m : ZMod (q / d)) else 0| ≤
      ((q / d : ℕ) : ℝ) / (Nat.totient (q / d) : ℝ) *
        ((d : ℝ) / (3 * (N : ℝ))) * ((3 * N / d : ℕ) : ℝ) := by
      exact mul_le_mul_of_nonneg_left hS (mul_nonneg hratio hp)
    _ ≤ ((q / d : ℕ) : ℝ) / (Nat.totient (q / d) : ℝ) *
        ((d : ℝ) / (3 * (N : ℝ))) * ((3 * (N : ℝ)) / (d : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hY (mul_nonneg hratio hp)
    _ = ((q / d : ℕ) : ℝ) / (Nat.totient (q / d) : ℝ) := by
      field_simp

end MobiusHeisenberg.PeriodicModel.SmallConductor
