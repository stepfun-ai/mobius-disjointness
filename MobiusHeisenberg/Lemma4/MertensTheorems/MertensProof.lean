import MobiusHeisenberg.Lemma4.Mertens

/-! Elementary explicit bounds used for Mertens' second theorem. -/

namespace MobiusHeisenberg.ShortInterval.Mertens

open Finset Real Set MeasureTheory
open scoped Nat

/-- The sum of `Λ(d)/d` up to `n`. -/
noncomputable def w (n : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d / (d : ℝ)

/-- The contribution of non-prime prime powers to `w`. -/
noncomputable def t (n : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 n with ¬d.Prime, ArithmeticFunction.vonMangoldt d / (d : ℝ)

lemma sum_log_eq_sum_von_mangoldt (n : ℕ) :
    (∑ k ∈ Ioc 0 n, Real.log (k : ℝ)) =
      ∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d * (n / d : ℕ) := by
  calc
    (∑ k ∈ Ioc 0 n, Real.log (k : ℝ)) =
        ∑ k ∈ Ioc 0 n, ∑ d ∈ k.divisors, ArithmeticFunction.vonMangoldt d := by
      apply Finset.sum_congr rfl
      intro k hk
      exact (ArithmeticFunction.vonMangoldt_sum).symm
    _ = ∑ k ∈ Ioc 0 n, ∑ d ∈ Ioc 0 n,
          if d ∈ k.divisors then ArithmeticFunction.vonMangoldt d else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [← Finset.sum_filter]
      apply Finset.sum_subset
      · intro d hd
        have hdk : d ≤ k := Nat.divisor_le hd
        have hkn : k ≤ n := (Finset.mem_Ioc.mp hk).2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨(Nat.pos_of_mem_divisors hd), hdk.trans hkn⟩, hd⟩
      · intro d hd hnot
        exact False.elim (hnot (Finset.mem_filter.mp hd).2)
    _ = ∑ d ∈ Ioc 0 n, ∑ k ∈ Ioc 0 n,
          if d ∈ k.divisors then ArithmeticFunction.vonMangoldt d else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ d ∈ Ioc 0 n, ∑ k ∈ Ioc 0 n with d ∣ k,
          ArithmeticFunction.vonMangoldt d := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k hk
      have hk0 : k ≠ 0 := Nat.ne_of_gt (Finset.mem_Ioc.mp hk).1
      simp [Nat.mem_divisors, hk0]
    _ = ∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d * (n / d : ℕ) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
      ring

lemma log_le_sqrt (n : ℕ) (hn : 2 ≤ n) : Real.log (n : ℝ) ≤ Real.sqrt n := by
  by_cases hn8 : 8 ≤ n
  · have hexp : Real.exp 2 < 8 := by
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have hne : Real.exp 2 ≤ (n : ℝ) := by exact_mod_cast (le_of_lt (hexp.trans_le (by exact_mod_cast hn8)))
    have hanti := Real.log_div_sqrt_antitoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr hne) hne
    have hratio : Real.log (n : ℝ) / Real.sqrt n ≤ 2 / Real.exp 1 := by
      calc
        Real.log (n : ℝ) / Real.sqrt n =
            (fun x => Real.log x / Real.sqrt x) (n : ℝ) := rfl
        _ ≤ (fun x => Real.log x / Real.sqrt x) (Real.exp 2) := hanti
        _ = 2 / Real.exp 1 := by
          change Real.log (Real.exp 2) / Real.sqrt (Real.exp 2) = 2 / Real.exp 1
          rw [Real.log_exp]
          have hs : Real.exp 1 = Real.sqrt (Real.exp 2) := by
            simpa using Real.exp_half (2 : ℝ)
          rw [← hs]
    have hsmall : 2 / Real.exp 1 ≤ 1 := by
      rw [div_le_iff₀ (Real.exp_pos 1)]
      linarith [Real.exp_one_gt_two]
    have hpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
    simpa using (div_le_iff₀ hpos).mp (hratio.trans hsmall)
  · have hn7 : n ≤ 7 := by omega
    by_cases hn5 : n ≤ 4
    · have hn' : (n : ℝ) ≤ 4 := by exact_mod_cast hn5
      have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hlog : Real.log (n : ℝ) ≤ Real.log 4 := Real.log_le_log (by positivity) hn'
      have hsqrt : Real.sqrt 2 ≤ Real.sqrt n := Real.sqrt_le_sqrt h2n
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      have hsqrt2 : (7 / 5 : ℝ) < Real.sqrt 2 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      rw [hlog4] at hlog
      linarith [Real.log_two_lt_d9]
    · have hn5' : (5 : ℝ) ≤ n := by exact_mod_cast (show 5 ≤ n by omega)
      have hn7' : (n : ℝ) ≤ 8 := by exact_mod_cast (show n ≤ 8 by omega)
      have hlog : Real.log (n : ℝ) ≤ Real.log 8 := Real.log_le_log (by positivity) hn7'
      have hsqrt : Real.sqrt 5 ≤ Real.sqrt n := Real.sqrt_le_sqrt hn5'
      have hlog8 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
        norm_num
      have hsqrt5 : (11 / 5 : ℝ) < Real.sqrt 5 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      rw [hlog8] at hlog
      linarith [Real.log_two_lt_d9]

lemma mul_w_eq_sum (n : ℕ) :
    (n : ℝ) * w n =
      ∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d * ((n : ℝ) / (d : ℝ)) := by
  rw [w, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 : (d : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Finset.mem_Ioc.mp hd).1)
  field_simp

lemma sum_log_le_mul_w (n : ℕ) :
    (∑ k ∈ Ioc 0 n, Real.log (k : ℝ)) ≤ (n : ℝ) * w n := by
  rw [sum_log_eq_sum_von_mangoldt, mul_w_eq_sum]
  apply Finset.sum_le_sum
  intro d hd
  gcongr
  exact Nat.cast_div_le

lemma mul_w_sub_sum_log_le_psi (n : ℕ) :
    (n : ℝ) * w n - (∑ k ∈ Ioc 0 n, Real.log (k : ℝ)) ≤ Chebyshev.psi n := by
  rw [mul_w_eq_sum, sum_log_eq_sum_von_mangoldt, ← Finset.sum_sub_distrib]
  calc
    (∑ d ∈ Ioc 0 n, (ArithmeticFunction.vonMangoldt d * ((n : ℝ) / (d : ℝ)) -
        ArithmeticFunction.vonMangoldt d * (n / d : ℕ))) =
        ∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d *
          (((n : ℝ) / (d : ℝ)) - (n / d : ℕ)) := by
      apply Finset.sum_congr rfl
      intro d hd
      ring
    _ ≤ ∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d * 1 := by
      apply Finset.sum_le_sum
      intro d hd
      apply mul_le_mul_of_nonneg_left _ (ArithmeticFunction.vonMangoldt_nonneg)
      have hd0 : (d : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (Finset.mem_Ioc.mp hd).1)
      have hdpos : (0 : ℝ) < d := by
        exact_mod_cast (Finset.mem_Ioc.mp hd).1
      have hfloor : ⌊(n : ℝ) / (d : ℝ)⌋₊ = n / d := Nat.floor_div_eq_div n d
      rw [← hfloor]
      linarith [Nat.lt_floor_add_one ((n : ℝ) / (d : ℝ))]
    _ = Chebyshev.psi n := by simp [Chebyshev.psi]

lemma w_lower {n : ℕ} (hn : 2 ≤ n) : Real.log (n : ℝ) - 1 ≤ w n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsum := Real.le_sum_log_nat n
  have hW := sum_log_le_mul_w n
  refine le_of_mul_le_mul_right ?_ hnpos
  calc
    (Real.log (n : ℝ) - 1) * (n : ℝ) ≤ ∑ k ∈ Ioc 0 n, Real.log (k : ℝ) := by
      nlinarith
    _ ≤ (n : ℝ) * w n := hW
    _ = w n * (n : ℝ) := mul_comm _ _

lemma w_upper {n : ℕ} (hn : 2 ≤ n) : w n - Real.log (n : ℝ) ≤ 7 / 2 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hfac : (∑ k ∈ Ioc 0 n, Real.log (k : ℝ)) ≤
      (n : ℝ) * Real.log (n : ℝ) - n + Real.log (n : ℝ) + 1 := by
    simpa using Real.sum_log_le hn1
  have hres := mul_w_sub_sum_log_le_psi n
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) :=
    Real.sqrt_le_left hnpos.le |>.mpr (by
      have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith)
  have hpsi : Chebyshev.psi n ≤ (Real.log 4 + 2) * (n : ℝ) := by
    calc
      Chebyshev.psi n ≤ Real.log 4 * (n : ℝ) +
          2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := Chebyshev.psi_le hn1
      _ ≤ Real.log 4 * (n : ℝ) + 2 * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by
        gcongr
        exact log_le_sqrt n hn
      _ = (Real.log 4 + 2) * (n : ℝ) := by
        rw [show Real.log 4 * (n : ℝ) + 2 * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) =
          Real.log 4 * (n : ℝ) + 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) by ring,
          Real.mul_self_sqrt (Nat.cast_nonneg n)]
        ring
  have hlog4 : Real.log 4 < 3 / 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hlogn : Real.log (n : ℝ) + 1 ≤ (n : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hnpos]
  refine le_of_mul_le_mul_right ?_ hnpos
  have hmain : (w n - Real.log (n : ℝ)) * (n : ℝ) ≤
      Real.log (n : ℝ) + 1 + Chebyshev.psi n := by
    nlinarith
  nlinarith

lemma t_nonneg (n : ℕ) : 0 ≤ t n := by
  unfold t
  apply Finset.sum_nonneg
  intro d hd
  exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)

lemma sum_log_div_pow_le_tail {p K : ℕ} (hp : p.Prime) (hK : 1 ≤ K) :
    (∑ k ∈ Finset.Ioc 1 K, Real.log (p : ℝ) / (p : ℝ) ^ k) ≤
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
  rcases lt_or_ge K 2 with hK2 | hK2
  · have : Finset.Ioc 1 K = ∅ := Finset.Ioc_eq_empty_of_le (by omega)
    simp [this]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    positivity
  · let r : ℝ := (p : ℝ)⁻¹
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := by dsimp [r]; exact inv_lt_one_of_one_lt₀ hp1
    have hs : Summable (fun j : ℕ => (Real.log (p : ℝ) / (p : ℝ) ^ 2) * r ^ j) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left _
    have hgeom : (∑ j ∈ Finset.range (K - 1), (Real.log (p : ℝ) / (p : ℝ) ^ 2) * r ^ j) ≤
        ∑' j : ℕ, (Real.log (p : ℝ) / (p : ℝ) ^ 2) * r ^ j :=
      hs.sum_le_tsum (Finset.range (K - 1)) (fun j hj => by positivity)
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1] at hgeom
    have hshift : (∑ k ∈ Ioc 1 K, Real.log (p : ℝ) / (p : ℝ) ^ k) =
        ∑ j ∈ Finset.range (K - 1), (Real.log (p : ℝ) / (p : ℝ) ^ 2) * r ^ j := by
      rw [show Finset.Ioc 1 K = Finset.Ico 2 (K + 1) by ext; simp; omega,
        Finset.sum_Ico_eq_sum_range _ 2 (K + 1)]
      have hlen : K + 1 - 2 = K - 1 := by omega
      rw [hlen]
      apply Finset.sum_congr rfl
      intro j hj
      dsimp [r]
      rw [show (2 + j : ℕ) = j + 2 by omega, pow_add, pow_two]
      simp only [ inv_pow]
      field_simp
    rw [hshift]
    calc
      _ ≤ (Real.log (p : ℝ) / (p : ℝ) ^ 2) * (1 - r)⁻¹ := hgeom
      _ = Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        dsimp [r]
        field_simp

lemma sum_log_div_pow_le_five_quarters_rpow {p K : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hK : 1 ≤ K) :
    (∑ k ∈ Finset.Ioc 1 K, Real.log (p : ℝ) / (p : ℝ) ^ k) ≤
      (5 / 4 : ℝ) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
  apply (sum_log_div_pow_le_tail hp hK).trans
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hp5R : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hp0 : (0 : ℝ) < p := by positivity
  have hsub : 0 < (p : ℝ) - 1 := by linarith
  have hgeom : 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ (5 / 4 : ℝ) / (p : ℝ) ^ 2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
  calc
    Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) =
        Real.log (p : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
    _ ≤ Real.log (p : ℝ) * ((5 / 4 : ℝ) / (p : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hgeom hlog
    _ = (5 / 4 : ℝ) * (Real.log (p : ℝ) / (p : ℝ) ^ 2) := by ring
    _ ≤ (5 / 4 : ℝ) * (Real.sqrt (p : ℝ) / (p : ℝ) ^ 2) := by
      gcongr
      exact log_le_sqrt p (by omega)
    _ = (5 / 4 : ℝ) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
      congr 1
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_natCast,
        ← Real.rpow_neg hp0.le, ← Real.rpow_add hp0]
      norm_num

lemma t_eq_prime_pow_sum (n : ℕ) :
    t n = ∑ k ∈ Icc 1 ⌊Real.log (n : ℝ) / Real.log 2⌋₊,
      ∑ p ∈ Ioc 0 ⌊(n : ℝ) ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
        if ¬(p ^ k).Prime then ArithmeticFunction.vonMangoldt (p ^ k) / (p ^ k : ℕ) else 0 := by
  unfold t
  rw [Finset.sum_filter]
  calc
    (∑ d ∈ Ioc 0 n, if ¬d.Prime then ArithmeticFunction.vonMangoldt d / (d : ℝ) else 0) =
        ∑ d ∈ Ioc 0 n with IsPrimePow d,
          if ¬d.Prime then ArithmeticFunction.vonMangoldt d / (d : ℝ) else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hd : IsPrimePow d
      · simp [hd]
      · rw [ite_eq_right hd, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hd]
        simp
    _ = _ := by
      simpa using Chebyshev.sum_PrimePow_eq_sum_sum
        (fun d : ℕ => if ¬d.Prime then ArithmeticFunction.vonMangoldt d / (d : ℝ) else 0)
        (x := (n : ℝ)) (Nat.cast_nonneg n)

lemma t_le_two {n : ℕ} (hn : 2 ≤ n) : t n ≤ 2 := by
  by_cases hn2 : n = 2
  · subst n
    have hT : t 2 = 0 := by
      unfold t
      apply Finset.sum_eq_zero
      intro d hd
      have hd' := Finset.mem_filter.mp hd
      have hd1 : d = 1 := by
        have hle := (Finset.mem_Ioc.mp hd'.1).2
        have hpos := (Finset.mem_Ioc.mp hd'.1).1
        have hd2 : d ≠ 2 := by
          intro h
          apply hd'.2
          simpa [h] using Nat.prime_two
        omega
      simp [hd1, ArithmeticFunction.vonMangoldt_apply_one]
    simp [hT]
  have hn3 : 3 ≤ n := by omega
  let K := ⌊Real.log (n : ℝ) / Real.log 2⌋₊
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : Real.log (2 : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hn)
  have hK : 1 ≤ K := by
    dsimp [K]
    exact Nat.le_floor ((le_div_iff₀ hlog2).2 (by simpa using hlogn))
  let P : Finset ℕ := (Finset.Ioc 0 n).filter Nat.Prime
  have hPprime {p : ℕ} (hp : p ∈ P) : p.Prime := by
    have hp' : p ∈ (Finset.Ioc 0 n).filter Nat.Prime := hp
    exact (Finset.mem_filter.mp hp').2
  have hPbounds {p : ℕ} (hp : p ∈ P) : 0 < p ∧ p ≤ n := by
    have hp' : p ∈ Finset.Ioc 0 n := (Finset.mem_filter.mp hp).1
    exact Finset.mem_Ioc.mp hp'
  have hdouble : t n ≤ ∑ k ∈ Icc 1 K, ∑ p ∈ P,
      if ¬(p ^ k).Prime then ArithmeticFunction.vonMangoldt (p ^ k) / (p ^ k : ℕ) else 0 := by
    rw [t_eq_prime_pow_sum]
    apply Finset.sum_le_sum
    intro k hk
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hpow : (n : ℝ) ^ ((1 : ℝ) / k) ≤ (n : ℝ) :=
        Real.rpow_le_self_of_one_le (by exact_mod_cast (show 1 ≤ n by omega))
          ((div_le_one (by positivity)).2 hk1)
      have hpfloor : p ≤ ⌊(n : ℝ) ^ ((1 : ℝ) / k)⌋₊ := (Finset.mem_Ioc.mp hp'.1).2
      have hle : p ≤ n := by
        have hr : (p : ℝ) ≤ (n : ℝ) := by
          calc
            (p : ℝ) ≤ ⌊(n : ℝ) ^ ((1 : ℝ) / k)⌋₊ := by exact_mod_cast hpfloor
            _ ≤ (n : ℝ) ^ ((1 : ℝ) / k) := Nat.floor_le (by positivity)
            _ ≤ (n : ℝ) := hpow
        exact_mod_cast hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp'.2.pos, hle⟩, hp'.2⟩
    · intro p hp hnot
      split_ifs <;> positivity
  have hdrop : (∑ k ∈ Icc 1 K, ∑ p ∈ P,
      if ¬(p ^ k).Prime then ArithmeticFunction.vonMangoldt (p ^ k) / (p ^ k : ℕ) else 0) =
      ∑ k ∈ Ioc 1 K, ∑ p ∈ P,
        if ¬(p ^ k).Prime then ArithmeticFunction.vonMangoldt (p ^ k) / (p ^ k : ℕ) else 0 := by
    rw [Finset.Icc_eq_cons_Ioc hK, Finset.sum_cons]
    have hz : (∑ p ∈ P, if ¬(p ^ (1 : ℕ)).Prime then
        ArithmeticFunction.vonMangoldt (p ^ (1 : ℕ)) / (p ^ (1 : ℕ) : ℕ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have hp' := hPprime hp
      simp [hp']
    rw [hz, zero_add]
  have hcomm : (∑ k ∈ Ioc 1 K, ∑ p ∈ P,
      if ¬(p ^ k).Prime then ArithmeticFunction.vonMangoldt (p ^ k) / (p ^ k : ℕ) else 0) =
      ∑ p ∈ P, ∑ k ∈ Ioc 1 K,
        if ¬(p ^ k).Prime then ArithmeticFunction.vonMangoldt (p ^ k) / (p ^ k : ℕ) else 0 := by
    exact Finset.sum_comm
  have hterms (p : ℕ) (hp : p ∈ P) (k : ℕ) (hk : k ∈ Finset.Ioc 1 K) :
      (if ¬(p ^ k).Prime then ArithmeticFunction.vonMangoldt (p ^ k) / (p ^ k : ℕ) else 0) =
        Real.log (p : ℝ) / (p : ℝ) ^ k := by
    have hpprime := hPprime hp
    have hk2 : 2 ≤ k := by have := Finset.mem_Ioc.mp hk; omega
    rw [ite_eq_left (Nat.Prime.not_prime_pow hk2),
      ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime hpprime, Nat.cast_pow]
  have hP2 : (2 : ℕ) ∈ P := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by omega⟩, Nat.prime_two⟩
  have hP3 : (3 : ℕ) ∈ P := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by omega⟩, Nat.prime_three⟩
  have htwo : (∑ k ∈ Finset.Ioc 1 K,
      if ¬((2 : ℕ) ^ k).Prime then
        ArithmeticFunction.vonMangoldt ((2 : ℕ) ^ k) / ((2 : ℕ) ^ k : ℕ) else 0) ≤ 1 / 2 := by
    calc
      _ = ∑ k ∈ Finset.Ioc 1 K, Real.log (2 : ℝ) / (2 : ℝ) ^ k := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk2 : 2 ≤ k := by have := Finset.mem_Ioc.mp hk; omega
        rw [ite_eq_left (Nat.Prime.not_prime_pow hk2),
          ArithmeticFunction.vonMangoldt_apply_pow (by omega),
          ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two, Nat.cast_pow]
        norm_num
      _ ≤ Real.log (2 : ℝ) / ((2 : ℝ) * ((2 : ℝ) - 1)) :=
        sum_log_div_pow_le_tail Nat.prime_two hK
      _ ≤ 1 / 2 := by norm_num; linarith [Real.log_two_lt_d9]
  have hthree : (∑ k ∈ Finset.Ioc 1 K,
      if ¬((3 : ℕ) ^ k).Prime then
        ArithmeticFunction.vonMangoldt ((3 : ℕ) ^ k) / ((3 : ℕ) ^ k : ℕ) else 0) ≤ 1 / 5 := by
    calc
      _ = ∑ k ∈ Finset.Ioc 1 K, Real.log (3 : ℝ) / (3 : ℝ) ^ k := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk2 : 2 ≤ k := by have := Finset.mem_Ioc.mp hk; omega
        rw [ite_eq_left (Nat.Prime.not_prime_pow hk2),
          ArithmeticFunction.vonMangoldt_apply_pow (by omega),
          ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three, Nat.cast_pow]
        norm_num
      _ ≤ Real.log (3 : ℝ) / ((3 : ℝ) * ((3 : ℝ) - 1)) :=
        sum_log_div_pow_le_tail Nat.prime_three hK
      _ ≤ 1 / 5 := by norm_num; linarith [Real.log_three_lt_d9]
  let Q : Finset ℕ := (P.erase 2).erase 3
  have hQsub : Q ⊆ Finset.Ioc 4 n := by
    intro p hp
    have hp' := Finset.mem_erase.mp hp
    have hp'' := Finset.mem_erase.mp hp'.2
    have hpp := hPprime (Finset.mem_of_mem_erase hp'.2)
    have htwo := hpp.two_le
    have h3lt : 3 < p := by
      by_contra! h
      have hcases : p = 2 ∨ p = 3 := by omega
      exact hcases.elim hp''.1 hp'.1
    have h4ne : p ≠ 4 := by
      intro h
      rw [h] at hpp
      norm_num at hpp
    exact Finset.mem_Ioc.mpr ⟨by omega,
      (hPbounds (Finset.mem_of_mem_erase hp'.2)).2⟩
  let f : ℝ → ℝ := fun x => x ^ (-(3 / 2 : ℝ))
  have hf (p : ℕ) : (p : ℝ) ^ (-(3 / 2 : ℝ)) = f p := rfl
  have hsq : (5 / 4 : ℝ) * (∑ p ∈ Q, f p) ≤ 5 / 4 := by
    by_cases hn4 : 4 ≤ n
    · have hanti : AntitoneOn f (Set.Icc (4 : ℝ) (n : ℝ)) :=
        (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num : (-(3 / 2 : ℝ)) ≤ 0)).mono
          (fun x hx => by exact Set.mem_Ioi.mpr (by linarith [hx.1]))
      have hint : IntegrableOn f (Set.Ioi (4 : ℝ)) volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
      have hnonneg : ∀ x ∈ Set.Ioi (4 : ℝ), 0 ≤ f x := by
        intro x hx
        have hx4 : (4 : ℝ) ≤ x := le_of_lt hx
        exact Real.rpow_nonneg (by linarith) _
      have hsumshift : (∑ p ∈ Finset.Ioc 4 n, f p) =
          ∑ k ∈ Finset.Ico 4 n, f (k + 1 : ℕ) := by
        symm
        rw [Finset.sum_Ico_add' (fun k : ℕ => f (k : ℝ)) 4 n 1]
        congr 1
      calc
        (5 / 4 : ℝ) * (∑ p ∈ Q, f p) ≤ (5 / 4 : ℝ) * ∑ p ∈ Finset.Ioc 4 n, f p := by
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hQsub (fun p hp hnot =>
              Real.rpow_nonneg (by positivity) _)) (by norm_num)
        _ = (5 / 4 : ℝ) * ∑ k ∈ Finset.Ico 4 n, f (k + 1 : ℕ) := by rw [hsumshift]
        _ ≤ (5 / 4 : ℝ) * ∫ x in Set.Ioi (4 : ℝ), f x :=
          mul_le_mul_of_nonneg_left (hanti.sum_Ico_le_integral hint hnonneg) (by norm_num)
        _ = 5 / 4 := by
          rw [integral_Ioi_rpow_of_lt (by norm_num : (-(3 / 2 : ℝ)) < -1) (by norm_num : (0 : ℝ) < 4)]
          norm_num
    · have hQempty : Q = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        have := hQsub hp
        rw [Finset.mem_Ioc] at this
        omega
      simp [hQempty]
      norm_num
  have hfive : (∑ p ∈ Q, ∑ k ∈ Finset.Ioc 1 K,
      if ¬(p ^ k).Prime then ArithmeticFunction.vonMangoldt (p ^ k) / (p ^ k : ℕ) else 0) ≤
      (5 / 4 : ℝ) * ∑ p ∈ Q, (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
    calc
      _ = ∑ p ∈ Q, ∑ k ∈ Finset.Ioc 1 K, Real.log (p : ℝ) / (p : ℝ) ^ k := by
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro k hk
        exact hterms p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)) k hk
      _ ≤ ∑ p ∈ Q, (5 / 4 : ℝ) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp3 : 5 ≤ p := by
          have hp' := Finset.mem_erase.mp hp
          have hp'' := Finset.mem_erase.mp hp'.2
          have hpp := hPprime (Finset.mem_of_mem_erase hp'.2)
          have htwo := hpp.two_le
          have h3lt : 3 < p := by
            by_contra! h
            have hcases : p = 2 ∨ p = 3 := by omega
            exact hcases.elim hp''.1 hp'.1
          have h4ne : p ≠ 4 := by
            intro h
            rw [h] at hpp
            norm_num at hpp
          omega
        exact sum_log_div_pow_le_five_quarters_rpow (hPprime (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))) hp3 hK
      _ = (5 / 4 : ℝ) * ∑ p ∈ Q, (p : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [Finset.mul_sum]
  have hthree_erase : (3 : ℕ) ∈ P.erase 2 := Finset.mem_erase.mpr ⟨by decide, hP3⟩
  have hsplit : (∑ p ∈ P, ∑ k ∈ Finset.Ioc 1 K,
      if ¬(p ^ k).Prime then ArithmeticFunction.vonMangoldt (p ^ k) / (p ^ k : ℕ) else 0) =
      (∑ k ∈ Finset.Ioc 1 K,
        if ¬((2 : ℕ) ^ k).Prime then
          ArithmeticFunction.vonMangoldt ((2 : ℕ) ^ k) / ((2 : ℕ) ^ k : ℕ) else 0) +
      (∑ k ∈ Finset.Ioc 1 K,
        if ¬((3 : ℕ) ^ k).Prime then
          ArithmeticFunction.vonMangoldt ((3 : ℕ) ^ k) / ((3 : ℕ) ^ k : ℕ) else 0) +
      ∑ p ∈ Q, ∑ k ∈ Finset.Ioc 1 K,
        if ¬(p ^ k).Prime then ArithmeticFunction.vonMangoldt (p ^ k) / (p ^ k : ℕ) else 0 := by
    rw [← Finset.sum_erase_add P _ hP2, ← Finset.sum_erase_add (P.erase 2) _ hthree_erase]
    dsimp [Q]
    ac_rfl
  have hgeomsum : (∑ p ∈ P, ∑ k ∈ Finset.Ioc 1 K,
      if ¬(p ^ k).Prime then ArithmeticFunction.vonMangoldt (p ^ k) / (p ^ k : ℕ) else 0) ≤ 2 := by
    rw [hsplit]
    have hfive' : (∑ p ∈ Q, ∑ k ∈ Finset.Ioc 1 K,
        if ¬(p ^ k).Prime then ArithmeticFunction.vonMangoldt (p ^ k) / (p ^ k : ℕ) else 0) ≤ 5 / 4 :=
      hfive.trans hsq
    linarith
  calc
    t n ≤ ∑ k ∈ Icc 1 K, ∑ p ∈ P,
        if ¬(p ^ k).Prime then ArithmeticFunction.vonMangoldt (p ^ k) / (p ^ k : ℕ) else 0 := hdouble
    _ = ∑ k ∈ Finset.Ioc 1 K, ∑ p ∈ P,
        if ¬(p ^ k).Prime then ArithmeticFunction.vonMangoldt (p ^ k) / (p ^ k : ℕ) else 0 := hdrop
    _ = ∑ p ∈ P, ∑ k ∈ Finset.Ioc 1 K,
        if ¬(p ^ k).Prime then ArithmeticFunction.vonMangoldt (p ^ k) / (p ^ k : ℕ) else 0 := hcomm
    _ ≤ 2 := hgeomsum

lemma w_eq_a_add_t (n : ℕ) : w n = a n + t n := by
  unfold w t a
  rw [← Finset.sum_filter_add_sum_filter_not (Ioc 0 n) Nat.Prime
    (fun d => ArithmeticFunction.vonMangoldt d / (d : ℝ))]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  have hp : d.Prime := (Finset.mem_filter.mp hd).2
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp]

lemma a_bounds {n : ℕ} (hn : 2 ≤ n) :
    Real.log (n : ℝ) - 3 ≤ a n ∧ a n ≤ Real.log (n : ℝ) + 7 / 2 := by
  have hl := w_lower hn
  have hu := w_upper hn
  have ht := t_le_two hn
  have ht0 := t_nonneg n
  rw [w_eq_a_add_t] at hl hu
  constructor <;> linarith

/-- The prime sum `A`, extended to real arguments by taking the floor. -/
noncomputable def ar (x : ℝ) : ℝ := a ⌊x⌋₊

lemma ar_bounds {x : ℝ} (hx : 2 ≤ x) :
    -(7 / 2 : ℝ) ≤ ar x - Real.log x ∧ ar x - Real.log x ≤ 7 / 2 := by
  let k := ⌊x⌋₊
  have hk : 2 ≤ k := Nat.le_floor hx
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by positivity
  have hkx : k ≤ x := Nat.floor_le (by positivity)
  have hxk : x < k + 1 := Nat.lt_floor_add_one x
  have hdiv : x / k < 1 + 1 / k := by
    rw [div_lt_iff₀ hkpos]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hkpos.ne']
    exact hxk
  have hloggap : Real.log (x / k) ≤ 1 / 2 := by
    calc
      Real.log (x / k) ≤ x / k - 1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) hkpos)
      _ ≤ 1 / k := by linarith
      _ ≤ 1 / 2 := by
        apply one_div_le_one_div_of_le (by norm_num) hkR
  have hlogeq : Real.log (x / k) = Real.log x - Real.log k :=
    Real.log_div (by linarith) hkpos.ne'
  have hb := a_bounds hk
  change -(7 / 2 : ℝ) ≤ a k - Real.log x ∧ a k - Real.log x ≤ 7 / 2
  constructor
  · linarith [hb.1]
  · have hlogkx : Real.log (k : ℝ) ≤ Real.log x := Real.log_le_log hkpos hkx
    linarith [hb.2]

lemma prefix_prime_log (n : ℕ) :
    (∑ k ∈ Icc 0 n, if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0) = a n := by
  rw [← Finset.add_sum_Ioc_eq_sum_Icc
    (f := fun k : ℕ => if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0) (Nat.zero_le n)]
  simp [a, Finset.sum_filter]

lemma s_eq_abel {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    s m n = a n / Real.log (n : ℝ) - a m / Real.log (m : ℝ) +
      ∫ t in (m : ℝ)..(n : ℝ), ar t / (t * Real.log t ^ 2) := by
  let c : ℕ → ℝ := fun k => if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0
  let f : ℝ → ℝ := fun x => (Real.log x)⁻¹
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hleft : s m n = ∑ k ∈ Ioc m n, f (k : ℝ) * c k := by
    unfold s
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hp : k.Prime
    · have hkR : (2 : ℝ) ≤ k := by exact_mod_cast (hm.trans (Finset.mem_Ioc.mp hk).1.le)
      simp [c, f, hp]
      have hlog : Real.log (k : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
      field_simp
    · simp [c, f, hp]
  have hf_diff : ∀ t ∈ Set.Icc (m : ℝ) (n : ℝ), DifferentiableAt ℝ f t := by
    intro t ht
    apply Real.differentiableOn_inv_log.differentiableAt
    have ht1 : (2 : ℝ) ≤ t := hmR.trans (Set.mem_Icc.mp ht).1
    exact Ioi_mem_nhds (by linarith)
  have hf_int : IntegrableOn (deriv f) (Set.Icc (m : ℝ) (n : ℝ)) volume := by
    have heq : deriv f = fun t : ℝ => -t⁻¹ / Real.log t ^ 2 :=
      funext (fun t => Real.deriv_inv_log_apply)
    rw [heq]
    apply ContinuousOn.integrableOn_Icc
    intro t ht
    have ht1 : (2 : ℝ) ≤ t := hmR.trans (Set.mem_Icc.mp ht).1
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
    have hnum : ContinuousAt (fun x : ℝ => -x⁻¹) t :=
      (continuousAt_id.inv₀ ht0).neg
    have hden : ContinuousAt (fun x : ℝ => Real.log x ^ 2) t :=
      (continuousAt_id.log ht0).pow 2
    exact (hnum.div hden (pow_ne_zero 2 hlog0)).continuousWithinAt
  have hab := sum_mul_eq_sub_sub_integral_mul c (a := (m : ℝ)) (b := (n : ℝ))
    (Nat.cast_nonneg m) hmnR hf_diff hf_int
  simp only [Nat.floor_natCast] at hab
  dsimp [c] at hab
  simp only [prefix_prime_log ] at hab
  rw [hleft, hab, ← intervalIntegral.integral_of_le hmnR]
  have hder : ∀ t ∈ Set.uIcc (m : ℝ) (n : ℝ),
      deriv f t * a ⌊t⌋₊ = -(ar t / (t * Real.log t ^ 2)) := by
    intro t ht
    unfold ar
    have ht1 : (2 : ℝ) ≤ t := hmR.trans (Set.mem_Icc.mp (Set.uIcc_of_le hmnR ▸ ht)).1
    rw [show deriv f t = -t⁻¹ / Real.log t ^ 2 from Real.deriv_inv_log_apply]
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
    field_simp
  rw [intervalIntegral.integral_congr hder, intervalIntegral.integral_neg]
  dsimp [f]
  field_simp
  ring

/-- The error term in the real extension of `A`. -/
noncomputable def merr (x : ℝ) : ℝ := ar x - Real.log x

lemma measurable_merr : Measurable merr := by
  have hAR : Measurable ar := (measurable_of_countable a).comp Nat.measurable_floor
  exact hAR.sub Real.measurable_log

lemma interval_integrable_div_log_sq {a b : ℝ} (hab : a ≤ b) (ha : 1 < a)
    (F : ℝ → ℝ) (hF : Measurable F) (C : ℝ)
    (hC : ∀ t ∈ Set.Icc a b, |F t| ≤ C) :
    IntervalIntegrable (fun t => F t / (t * Real.log t ^ 2)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine Integrable.of_bound ?_ (C / (a * Real.log a ^ 2)) ?_
  · have hD : Measurable (fun t : ℝ => t * Real.log t ^ 2) := by fun_prop
    exact (hF.div hD).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ha0 : 0 < a := by linarith
    have hta : a ≤ t := ht.1
    have ht0 : 0 < t := ha0.trans_le hta
    have hloga : 0 < Real.log a := Real.log_pos ha
    have hlogt : Real.log a ≤ Real.log t := Real.log_le_log (by positivity) hta
    have hlogtpos : 0 < Real.log t := hloga.trans_le hlogt
    have hDpos : 0 < t * Real.log t ^ 2 := by positivity
    have hDge : a * Real.log a ^ 2 ≤ t * Real.log t ^ 2 := by
      gcongr
    have hC0 : 0 ≤ C := (abs_nonneg (F a)).trans (hC a ⟨le_rfl, hab⟩)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hDpos]
    calc
      |F t| / (t * Real.log t ^ 2) ≤ C / (t * Real.log t ^ 2) :=
        div_le_div_of_nonneg_right (hC t ht) hDpos.le
      _ ≤ C / (a * Real.log a ^ 2) :=
        div_le_div_of_nonneg_left hC0 (by positivity) hDge

lemma integral_ar_eq {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    (∫ t in (m : ℝ)..(n : ℝ), ar t / (t * Real.log t ^ 2)) =
      (Real.log (Real.log (n : ℝ)) - Real.log (Real.log (m : ℝ))) +
      ∫ t in (m : ℝ)..(n : ℝ), merr t / (t * Real.log t ^ 2) := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hMint : IntervalIntegrable (fun t => merr t / (t * Real.log t ^ 2)) volume (m : ℝ) n :=
    interval_integrable_div_log_sq hmnR (by linarith) merr measurable_merr (7 / 2)
      (fun t ht => abs_le.mpr (ar_bounds (by linarith [ht.1])))
  have hbaseInt : IntervalIntegrable (fun t : ℝ => 1 / (t * Real.log t)) volume (m : ℝ) n := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have ht1 : (2 : ℝ) ≤ t := hmR.trans (Set.uIcc_of_le hmnR ▸ ht).1
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
    have hc : ContinuousAt (fun x : ℝ => x⁻¹ / Real.log x) t :=
      (continuousAt_id.inv₀ ht0).div (continuousAt_id.log ht0) hlog0
    convert hc.continuousWithinAt using 1
    ext x
    ring
  have hbase : (∫ t in (m : ℝ)..(n : ℝ), 1 / (t * Real.log t)) =
      Real.log (Real.log (n : ℝ)) - Real.log (Real.log (m : ℝ)) := by
    rw [← integral_inv_div_log (by linarith : 1 < (m : ℝ))
      (by exact_mod_cast (show 1 < n by omega))]
    apply intervalIntegral.integral_congr
    intro t ht
    field_simp
  rw [show (∫ t in (m : ℝ)..(n : ℝ), ar t / (t * Real.log t ^ 2)) =
      ∫ t in (m : ℝ)..(n : ℝ),
        1 / (t * Real.log t) + merr t / (t * Real.log t ^ 2) by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht1 : (2 : ℝ) ≤ t := hmR.trans (Set.uIcc_of_le hmnR ▸ ht).1
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
    dsimp [merr]
    field_simp
    ring,
    intervalIntegral.integral_add hbaseInt hMint, hbase]

lemma s_sub_eq {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    s m n - (Real.log (Real.log (n : ℝ)) - Real.log (Real.log (m : ℝ))) =
      merr (n : ℝ) / Real.log (n : ℝ) - merr (m : ℝ) / Real.log (m : ℝ) +
      ∫ t in (m : ℝ)..(n : ℝ), merr t / (t * Real.log t ^ 2) := by
  rw [s_eq_abel hm hmn, integral_ar_eq hm hmn]
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogm : Real.log (m : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
  have hlogn : Real.log (n : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
  simp only [merr, ar, Nat.floor_natCast]
  field_simp
  ring

lemma s_error_bound {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    |s m n - (Real.log (Real.log (n : ℝ)) - Real.log (Real.log (m : ℝ)))|
      ≤ 7 / Real.log (m : ℝ) := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  let c : ℝ := 7 / 2
  have hc : 0 ≤ c := by norm_num [c]
  have hMint : IntervalIntegrable (fun t => merr t / (t * Real.log t ^ 2)) volume (m : ℝ) n :=
    interval_integrable_div_log_sq hmnR (by linarith) merr measurable_merr c
      (fun t ht => abs_le.mpr (ar_bounds (by linarith [(Set.mem_Icc.mp ht).1])))
  have hconstInt (k : ℝ) (hk : |k| = c) :
      IntervalIntegrable (fun t => k / (t * Real.log t ^ 2)) volume (m : ℝ) n :=
    interval_integrable_div_log_sq hmnR (by linarith) (fun _ => k) measurable_const c
      (fun t ht => by rw [hk])
  have hbase : (∫ t in (m : ℝ)..(n : ℝ), 1 / (t * Real.log t ^ 2)) =
      (Real.log (m : ℝ))⁻¹ - (Real.log (n : ℝ))⁻¹ := by
    rw [← integral_inv_div_log_sq (by linarith : 1 < (m : ℝ))
      (by exact_mod_cast (show 1 < n by omega))]
    apply intervalIntegral.integral_congr
    intro t ht
    field_simp
  have hIupper : (∫ t in (m : ℝ)..(n : ℝ), merr t / (t * Real.log t ^ 2)) ≤
      c * ((Real.log (m : ℝ))⁻¹ - (Real.log (n : ℝ))⁻¹) := by
    calc
      _ ≤ ∫ t in (m : ℝ)..(n : ℝ), c / (t * Real.log t ^ 2) :=
        intervalIntegral.integral_mono_on hmnR hMint
          (hconstInt c (by dsimp [c]; rw [abs_of_nonneg (by norm_num)]))
          (fun t ht => by
            have ht1 : (2 : ℝ) ≤ t := hmR.trans (Set.mem_Icc.mp ht).1
            have hden : 0 < t * Real.log t ^ 2 := by
              exact mul_pos (by linarith) (sq_pos_of_pos (Real.log_pos (by linarith)))
            apply div_le_div_of_nonneg_right _ hden.le
            exact (ar_bounds (by linarith [(Set.mem_Icc.mp ht).1])).2)
      _ = c * ∫ t in (m : ℝ)..(n : ℝ), 1 / (t * Real.log t ^ 2) := by
        rw [show (fun t : ℝ => c / (t * Real.log t ^ 2)) =
          (fun t => c * (1 / (t * Real.log t ^ 2))) by ext t; ring,
          intervalIntegral.integral_const_mul]
      _ = _ := by rw [hbase]
  have hIlower : -(c * ((Real.log (m : ℝ))⁻¹ - (Real.log (n : ℝ))⁻¹)) ≤
      ∫ t in (m : ℝ)..(n : ℝ), merr t / (t * Real.log t ^ 2) := by
    calc
      -(c * ((Real.log (m : ℝ))⁻¹ - (Real.log (n : ℝ))⁻¹)) =
          ∫ t in (m : ℝ)..(n : ℝ), (-c) / (t * Real.log t ^ 2) := by
        rw [show (fun t : ℝ => (-c) / (t * Real.log t ^ 2)) =
          (fun t => (-c) * (1 / (t * Real.log t ^ 2))) by ext t; ring,
          intervalIntegral.integral_const_mul, hbase]
        ring
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on hmnR
          (hconstInt (-c) (by dsimp [c]; rw [abs_neg, abs_of_nonneg (by norm_num)])) hMint
        intro t ht
        have ht1 : (2 : ℝ) ≤ t := hmR.trans (Set.mem_Icc.mp ht).1
        have hden : 0 < t * Real.log t ^ 2 := by
          exact mul_pos (by linarith) (sq_pos_of_pos (Real.log_pos (by linarith)))
        apply div_le_div_of_nonneg_right _ hden.le
        exact (ar_bounds (by linarith [(Set.mem_Icc.mp ht).1])).1
  have hmn' := ar_bounds (x := (n : ℝ)) (by exact_mod_cast (show 2 ≤ n by omega))
  have hmm' := ar_bounds (x := (m : ℝ)) hmR
  have hMn_upper : merr (n : ℝ) / Real.log (n : ℝ) ≤ c / Real.log (n : ℝ) :=
    div_le_div_of_nonneg_right hmn'.2 hlogn.le
  have hMn_lower : -c / Real.log (n : ℝ) ≤ merr (n : ℝ) / Real.log (n : ℝ) :=
    div_le_div_of_nonneg_right hmn'.1 hlogn.le
  have hMm_upper : merr (m : ℝ) / Real.log (m : ℝ) ≤ c / Real.log (m : ℝ) :=
    div_le_div_of_nonneg_right hmm'.2 hlogm.le
  have hMm_lower : -c / Real.log (m : ℝ) ≤ merr (m : ℝ) / Real.log (m : ℝ) :=
    div_le_div_of_nonneg_right hmm'.1 hlogm.le
  have hupper_eq : c / Real.log (n : ℝ) - (-c / Real.log (m : ℝ)) +
      c * ((Real.log (m : ℝ))⁻¹ - (Real.log (n : ℝ))⁻¹) = 7 / Real.log (m : ℝ) := by
    dsimp [c]
    field_simp
    ring
  have hlower_eq : -c / Real.log (n : ℝ) - (c / Real.log (m : ℝ)) -
      c * ((Real.log (m : ℝ))⁻¹ - (Real.log (n : ℝ))⁻¹) = -(7 / Real.log (m : ℝ)) := by
    dsimp [c]
    field_simp
    ring
  rw [s_sub_eq hm hmn]
  apply abs_le.mpr
  constructor
  · have h := hlower_eq
    nlinarith [hMn_lower, hMm_upper, hIlower]
  · nlinarith [hMn_upper, hMm_lower, hIupper, hupper_eq]

end MobiusHeisenberg.ShortInterval.Mertens
