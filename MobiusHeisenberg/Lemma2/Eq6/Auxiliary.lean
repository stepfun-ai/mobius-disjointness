import MobiusHeisenberg.Defs
import MobiusHeisenberg.Lemma2.GcdLog

open Finset Real
open scoped Nat

namespace MobiusHeisenberg.PeriodicModel.Gcd

/-- A single finite block in the Euler product for a prime is bounded by twice
its first term. -/
lemma prime_log_block_le (p e : ℕ) (hp : 2 ≤ p) :
    (∑ j ∈ Icc 1 e, Real.log (p : ℝ) / (p : ℝ) ^ j) ≤
      2 * Real.log (p : ℝ) / (p : ℝ) := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hp)
  have hr0 : (0 : ℝ) ≤ 1 / p := by positivity
  have hr1 : (1 : ℝ) / p < 1 := (div_lt_one (by linarith)).mpr hpR
  have hI : Icc 1 e = Ico 1 (e + 1) := by
    ext j
    simp only [mem_Icc, mem_Ico]
    omega
  have hgeom := geom_sum_Ico_le_of_lt_one (m := 1) (n := e + 1) hr0 hr1
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hpR.le
  calc
    (∑ j ∈ Icc 1 e, Real.log (p : ℝ) / (p : ℝ) ^ j)
        = Real.log (p : ℝ) * ∑ j ∈ Ico 1 (e + 1), (1 / (p : ℝ)) ^ j := by
          rw [hI, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          rw [div_pow, one_pow]
          ring
    _ ≤ Real.log (p : ℝ) * ((1 / (p : ℝ)) / (1 - 1 / p)) := by
      simpa [pow_one] using mul_le_mul_of_nonneg_left hgeom hlog
    _ = Real.log (p : ℝ) / ((p : ℝ) - 1) := by
      field_simp
    _ ≤ 2 * Real.log (p : ℝ) / (p : ℝ) := by
      have hp0 : (0 : ℝ) < p := by linarith
      have hpp : (p : ℝ) - 1 ≠ 0 := by linarith
      apply (div_le_div_iff₀ (by linarith : (0 : ℝ) < p - 1) hp0).mpr
      have hp2R : (2 : ℝ) ≤ p := by exact_mod_cast hp
      have hh : 0 ≤ ((p : ℝ) - 2) * Real.log (p : ℝ) :=
        mul_nonneg (by linarith) hlog
      nlinarith

/-- Expanding `log (n,q)` over the prime powers dividing `q`. -/
lemma log_gcd_eq_prime_power_sum {n q : ℕ} (hn : n ≠ 0) (hq : q ≠ 0) :
    Real.log (Nat.gcd n q : ℝ) =
      ∑ p ∈ q.primeFactors,
        ∑ j ∈ Icc 1 (q.factorization p),
          if p ^ j ∣ n then Real.log (p : ℝ) else 0 := by
  let g := Nat.gcd n q
  have hg : g ≠ 0 := Nat.gcd_ne_zero_left hn
  have hgq : g ∣ q := Nat.gcd_dvd_right n q
  have hsupp : g.factorization.support ⊆ q.primeFactors := by
    intro p hp
    have hpp : p.Prime := by
      by_contra h
      exact Finsupp.mem_support_iff.mp hp
        (Nat.factorization_eq_zero_of_not_prime g h)
    have hpg : p ∣ g := Nat.dvd_of_factorization_pos (Finsupp.mem_support_iff.mp hp)
    exact Nat.mem_primeFactors.mpr ⟨hpp, hpg.trans hgq, hq⟩
  rw [Real.log_nat_eq_sum_factorization g,
    Finsupp.sum_of_support_subset g.factorization hsupp
      (fun p t => (t : ℝ) * Real.log (p : ℝ)) (by intro p hp; simp)]
  apply Finset.sum_congr rfl
  intro p hp
  have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have he : g.factorization p ≤ q.factorization p := by
    have := (Nat.factorization_le_iff_dvd hg hq).mpr hgq
    exact this p
  have hfilter :
      (Icc 1 (q.factorization p)).filter (fun j => p ^ j ∣ g) =
        Icc 1 (g.factorization p) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, hpp.pow_dvd_iff_le_factorization hg]
    omega
  have hsum :
      (∑ j ∈ Icc 1 (q.factorization p),
          if p ^ j ∣ g then Real.log (p : ℝ) else 0) =
        (g.factorization p : ℝ) * Real.log (p : ℝ) := by
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilter,
      Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
    have hc : g.factorization p + 1 - 1 = g.factorization p := by omega
    rw [hc]
  rw [← hsum]
  -- Inside this block the divisor condition may be tested on `g` or on `n`.
  apply Finset.sum_congr rfl
  intro j hj
  have hjq : j ≤ q.factorization p := (Finset.mem_Icc.mp hj).2
  have hiff : p ^ j ∣ g ↔ p ^ j ∣ n := by
    rw [hpp.pow_dvd_iff_le_factorization hg,
      hpp.pow_dvd_iff_le_factorization hn, Nat.factorization_gcd hn hq]
    simp only [Finsupp.inf_apply]
    omega
  simp only [hiff]

/-- Multiples in `(N,2N]` are among the at most `2N/a` positive multiples of `a` up to `2N`. -/
lemma card_multiples_ioc_le (N a : ℕ) :
    (#{n ∈ Ioc N (2 * N) | a ∣ n} : ℝ) ≤ (2 * N : ℝ) / (a : ℝ) := by
  have hsub : {n ∈ Ioc N (2 * N) | a ∣ n} ⊆
      {k ∈ range (2 * N + 1) | k ≠ 0 ∧ a ∣ k} := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hnad⟩
    rcases Finset.mem_Ioc.mp hnI with ⟨hNn, hn2N⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le N) hNn), hnad⟩
  calc
    (#{n ∈ Ioc N (2 * N) | a ∣ n} : ℝ)
        ≤ (#{k ∈ range (2 * N + 1) | k ≠ 0 ∧ a ∣ k} : ℝ) :=
      by exact_mod_cast Finset.card_le_card hsub
    _ = ((2 * N) / a : ℕ) := by rw [Nat.card_multiples']
    _ ≤ (2 * N : ℝ) / (a : ℝ) := by
      simpa [Nat.cast_mul] using (Nat.cast_div_le (m := 2 * N) (n := a))

/-- The elementary prime-power estimate (6), in integral-counting form. -/
lemma sum_log_gcd_ioc_le (N q : ℕ) (hq : q ≠ 0) :
    (∑ n ∈ Ioc N (2 * N), Real.log (Nat.gcd n q : ℝ)) ≤
      (2 * N : ℝ) * prime_power_log_sum q := by
  classical
  have hpoint : ∀ n ∈ Ioc N (2 * N),
      Real.log (Nat.gcd n q : ℝ) =
        ∑ p ∈ q.primeFactors,
          ∑ j ∈ Icc 1 (q.factorization p),
            if p ^ j ∣ n then Real.log (p : ℝ) else 0 := by
    intro n hn
    exact log_gcd_eq_prime_power_sum (by
      have := (Finset.mem_Ioc.mp hn).1
      omega) hq
  calc
    (∑ n ∈ Ioc N (2 * N), Real.log (Nat.gcd n q : ℝ))
        = ∑ n ∈ Ioc N (2 * N),
            ∑ p ∈ q.primeFactors,
              ∑ j ∈ Icc 1 (q.factorization p),
                if p ^ j ∣ n then Real.log (p : ℝ) else 0 :=
      Finset.sum_congr rfl hpoint
    _ = ∑ p ∈ q.primeFactors,
          ∑ j ∈ Icc 1 (q.factorization p),
            ∑ n ∈ Ioc N (2 * N),
              if p ^ j ∣ n then Real.log (p : ℝ) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_comm]
    _ ≤ ∑ p ∈ q.primeFactors,
          ∑ j ∈ Icc 1 (q.factorization p),
            Real.log (p : ℝ) * ((2 * N : ℝ) / (p : ℝ) ^ j) := by
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.sum_le_sum
      intro j hj
      have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
      have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_le)
      have hcard : (#{n ∈ Ioc N (2 * N) | p ^ j ∣ n} : ℝ) ≤
          2 * (N : ℝ) / (p : ℝ) ^ j := by
        simpa [Nat.cast_mul, Nat.cast_pow] using card_multiples_ioc_le N (p ^ j)
      have hmul := mul_le_mul_of_nonneg_right hcard hlog
      calc
        (∑ n ∈ Ioc N (2 * N),
            if p ^ j ∣ n then Real.log (p : ℝ) else 0)
            = (#{n ∈ Ioc N (2 * N) | p ^ j ∣ n} : ℝ) * Real.log (p : ℝ) := by
              rw [← Finset.sum_filter]
              simp [nsmul_eq_mul]
        _ ≤ ((2 * N : ℝ) / (p : ℝ) ^ j) * Real.log (p : ℝ) := hmul
        _ = Real.log (p : ℝ) * ((2 * N : ℝ) / (p : ℝ) ^ j) := mul_comm _ _
    _ = (2 * N : ℝ) * prime_power_log_sum q := by
      unfold prime_power_log_sum
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring

/-- A discrete Abel identity, with the harmless `0`-index denominator shifted to `n+1`. -/
lemma weighted_sum_abel (c : ℕ → ℝ) (m : ℕ) :
    (∑ n ∈ Finset.range (m + 1), c n / ((n : ℝ) + 1)) =
      (∑ n ∈ Finset.range (m + 1), c n) / ((m : ℝ) + 1) +
        ∑ k ∈ Finset.range m,
          (∑ n ∈ Finset.range (k + 1), c n) /
            (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      conv_lhs => rw [Finset.sum_range_succ]
      rw [ih]
      simp only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      field_simp
      ring

noncomputable def prime_log (n : ℕ) : ℝ :=
  if n.Prime then Real.log (n : ℝ) else 0

lemma partial_prime_log_eq_theta (m : ℕ) :
    (∑ n ∈ Finset.range (m + 1), prime_log n) = Chebyshev.theta (m : ℝ) := by
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]
  have hrange : Finset.range (m + 1) = Icc 0 m := by
    ext n
    simp only [Finset.mem_range, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  simp [prime_log]

/-- The elementary upper bound `∑_{p≤m} log p/p = O(log m)`, using Chebyshev's bound. -/
lemma weighted_prime_sum_le (m : ℕ) :
    (∑ n ∈ Finset.range (m + 1), prime_log n / ((n : ℝ) + 1)) ≤
      Real.log 4 * (2 + Real.log (m : ℝ)) := by
  have hpartial (k : ℕ) :
      (∑ n ∈ Finset.range (k + 1), prime_log n) ≤ Real.log 4 * ((k : ℝ) + 1) := by
    rw [partial_prime_log_eq_theta]
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    calc
      Chebyshev.theta (k : ℝ) ≤ Real.log 4 * (k : ℝ) :=
        Chebyshev.theta_le_log4_mul_x (by positivity)
      _ ≤ Real.log 4 * ((k : ℝ) + 1) := by nlinarith
  have hboundary :
      (∑ n ∈ Finset.range (m + 1), prime_log n) / ((m : ℝ) + 1) ≤ Real.log 4 := by
    have h := div_le_div_of_nonneg_right (hpartial m) (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
    have hne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp at h ⊢
    exact h
  have hterm (k : ℕ) :
      (∑ n ∈ Finset.range (k + 1), prime_log n) /
          (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ Real.log 4 / ((k : ℝ) + 2) := by
    have hk0 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    calc
      _ ≤ (Real.log 4 * ((k : ℝ) + 1)) /
            (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
        apply div_le_div_of_nonneg_right (hpartial k) (by positivity)
      _ = Real.log 4 / ((k : ℝ) + 2) := by
        field_simp
  have hrecip : (∑ k ∈ Finset.range m, (1 : ℝ) / ((k : ℝ) + 2)) ≤
      (harmonic m : ℝ) := by
    have hh : (harmonic m : ℝ) = ∑ k ∈ Finset.range m, (1 : ℝ) / ((k : ℝ) + 1) := by
      simp [harmonic]
    rw [hh]
    apply Finset.sum_le_sum
    intro k hk
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have hharm : (harmonic m : ℝ) ≤ 1 + Real.log (m : ℝ) := harmonic_le_one_add_log m
  rw [weighted_sum_abel]
  calc
    _ ≤ Real.log 4 + ∑ k ∈ Finset.range m, Real.log 4 / ((k : ℝ) + 2) :=
      add_le_add hboundary (Finset.sum_le_sum (fun k hk => hterm k))
    _ = Real.log 4 + Real.log 4 * (∑ k ∈ Finset.range m, (1 : ℝ) / ((k : ℝ) + 2)) := by
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ ≤ Real.log 4 + Real.log 4 * (harmonic m : ℝ) := by
      have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hrecip h4)
    _ ≤ Real.log 4 * (2 + Real.log (m : ℝ)) := by
      have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      nlinarith

/-- Discrete Abel summation with denominator `n` (the `n=0` term is zero for our sequence). -/
lemma weighted_sum_abel' (c : ℕ → ℝ) (hc : c 0 = 0) (m : ℕ) :
    (∑ n ∈ Finset.range (m + 2), c n / (n : ℝ)) =
      (∑ n ∈ Finset.range (m + 2), c n) / ((m : ℝ) + 1) +
        ∑ k ∈ Finset.range m,
          (∑ n ∈ Finset.range (k + 2), c n) /
            (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  induction m with
  | zero => simp [hc, Finset.sum_range_succ]
  | succ m ih =>
      have hden1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hden2 : (m : ℝ) + 2 ≠ 0 := by positivity
      have hden3 : (m : ℝ) + 3 ≠ 0 := by positivity
      conv_lhs => rw [Finset.sum_range_succ]
      rw [ih]
      simp only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      field_simp [hden1, hden2, hden3]
      ring

lemma weighted_prime_sum_le' (m : ℕ) :
    (∑ n ∈ Finset.range (m + 2), prime_log n / (n : ℝ)) ≤
      Real.log 4 * (2 + Real.log ((m : ℝ) + 1)) := by
  have hsharp (k : ℕ) :
      (∑ n ∈ Finset.range (k + 1), prime_log n) ≤ Real.log 4 * (k : ℝ) := by
    rw [partial_prime_log_eq_theta]
    exact Chebyshev.theta_le_log4_mul_x (by positivity)
  have hpartial (k : ℕ) :
      (∑ n ∈ Finset.range (k + 2), prime_log n) ≤ Real.log 4 * ((k : ℝ) + 1) := by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hsharp (k + 1)
  have hboundary :
      (∑ n ∈ Finset.range (m + 2), prime_log n) / ((m : ℝ) + 1) ≤ Real.log 4 := by
    have h := div_le_div_of_nonneg_right (hpartial m) (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
    have hne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp at h ⊢
    exact h
  have hterm (k : ℕ) :
      (∑ n ∈ Finset.range (k + 2), prime_log n) /
          (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ Real.log 4 / ((k : ℝ) + 2) := by
    calc
      _ ≤ (Real.log 4 * ((k : ℝ) + 1)) /
            (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
        apply div_le_div_of_nonneg_right (hpartial k) (by positivity)
      _ = Real.log 4 / ((k : ℝ) + 2) := by
        field_simp
  have hrecip : (∑ k ∈ Finset.range m, (1 : ℝ) / ((k : ℝ) + 2)) ≤
      (harmonic m : ℝ) := by
    have hh : (harmonic m : ℝ) = ∑ k ∈ Finset.range m, (1 : ℝ) / ((k : ℝ) + 1) := by
      simp [harmonic]
    rw [hh]
    apply Finset.sum_le_sum
    intro k hk
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have hharm : (harmonic m : ℝ) ≤ 1 + Real.log ((m : ℝ) + 1) := by
    by_cases hm : m = 0
    · subst m
      norm_num
    · apply (harmonic_le_one_add_log m).trans
      gcongr
      exact_mod_cast Nat.le_succ m
  rw [weighted_sum_abel' prime_log (by simp [prime_log])]
  calc
    _ ≤ Real.log 4 + ∑ k ∈ Finset.range m, Real.log 4 / ((k : ℝ) + 2) :=
      add_le_add hboundary (Finset.sum_le_sum (fun k hk => hterm k))
    _ = Real.log 4 + Real.log 4 * (∑ k ∈ Finset.range m, (1 : ℝ) / ((k : ℝ) + 2)) := by
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ ≤ Real.log 4 + Real.log 4 * (harmonic m : ℝ) := by
      have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hrecip h4)
    _ ≤ Real.log 4 * (2 + Real.log ((m : ℝ) + 1)) := by
      have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      nlinarith

lemma sum_prime_factors_log_le (q : ℕ) (hq : q ≠ 0) :
    (∑ p ∈ q.primeFactors, Real.log (p : ℝ)) ≤ Real.log (q : ℝ) := by
  have hprod : (q : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) ^ q.factorization p := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.prod_primeFactors_pow_factorization hq)
    simpa only [Nat.cast_prod, Nat.cast_pow] using h
  have hprodlog : Real.log (q : ℝ) =
      ∑ p ∈ q.primeFactors, (q.factorization p : ℝ) * Real.log (p : ℝ) := by
    rw [hprod, Real.log_prod]
    · apply Finset.sum_congr rfl
      intro p hp
      rw [Real.log_pow]
    · intro p hp
      have hpp := (Nat.mem_primeFactors.mp hp).1
      exact pow_ne_zero _ (by exact_mod_cast hpp.ne_zero)
  calc
    (∑ p ∈ q.primeFactors, Real.log (p : ℝ))
        ≤ ∑ p ∈ q.primeFactors, (q.factorization p : ℝ) * Real.log (p : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpp := (Nat.mem_primeFactors.mp hp).1
      have he : 1 ≤ q.factorization p :=
        Nat.succ_le_iff.mpr (hpp.factorization_pos_of_dvd hq (Nat.mem_primeFactors.mp hp).2.1)
      have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_le)
      have heR : (1 : ℝ) ≤ q.factorization p := by exact_mod_cast he
      nlinarith
    _ = Real.log (q : ℝ) := hprodlog.symm

lemma weighted_prime_factors_filter_le (q : ℕ) (x : ℝ) (_hx : 0 ≤ x) :
    (∑ p ∈ q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ x), Real.log (p : ℝ) / (p : ℝ)) ≤
      Real.log 4 * (2 + Real.log ((⌊x⌋₊ : ℝ) + 1)) := by
  classical
  let s := q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ x)
  have hsub : s ⊆ Finset.range (⌊x⌋₊ + 2) := by
    intro p hp
    have hpx : (p : ℝ) ≤ x := (Finset.mem_filter.mp hp).2
    have hpfloor : p ≤ ⌊x⌋₊ := Nat.le_floor (a := x) (n := p) hpx
    exact Finset.mem_range.mpr (by omega)
  have hnonneg : ∀ n : ℕ, 0 ≤ prime_log n / (n : ℝ) := by
    intro n
    unfold prime_log
    split_ifs with hn
    · apply div_nonneg _ (Nat.cast_nonneg n)
      exact Real.log_nonneg (by exact_mod_cast hn.one_le)
    · simp
  have heq : (∑ p ∈ s, Real.log (p : ℝ) / (p : ℝ)) =
      ∑ p ∈ s, prime_log p / (p : ℝ) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hpp : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
    simp [prime_log, hpp]
  calc
    (∑ p ∈ q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ x), Real.log (p : ℝ) / (p : ℝ))
        = ∑ p ∈ s, prime_log p / (p : ℝ) := heq
    _ ≤ ∑ p ∈ Finset.range (⌊x⌋₊ + 2), prime_log p / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn hns => hnonneg n)
    _ ≤ Real.log 4 * (2 + Real.log ((⌊x⌋₊ : ℝ) + 1)) := weighted_prime_sum_le' ⌊x⌋₊

lemma one_sixteenth_le_log_log_three :
    (1 / 16 : ℝ) ≤ Real.log (Real.log 3) := by
  let t : ℝ := Real.log 3
  have ht : 0 < t := by dsimp [t]; linarith [Real.log_three_gt_d9]
  have htgt : (16 / 15 : ℝ) < t := by dsimp [t]; linarith [Real.log_three_gt_d9]
  have hinv : t⁻¹ < (15 / 16 : ℝ) := by
    have h := (inv_lt_inv₀ ht (by norm_num : (0 : ℝ) < 16 / 15)).mpr htgt
    norm_num at h
    exact h
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at hlog
  dsimp [t] at hlog hinv ⊢
  linarith

/-- The prime-power Euler sum is `O(log log q)` uniformly in `q ≥ 1`. -/
lemma prime_pow_log_sum_le (q : ℕ) (hq : 1 ≤ q) :
    prime_power_log_sum q ≤ 256 * Real.log (Real.log (3 * (q : ℝ))) := by
  classical
  have hq0 : q ≠ 0 := by omega
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let x : ℝ := Real.log (3 * (q : ℝ))
  have hx0 : 0 < x := by
    dsimp [x]
    apply Real.log_pos
    nlinarith
  have hx1 : 1 < x := by
    have hlog3 : 1 < Real.log 3 := by linarith [Real.log_three_gt_d9]
    exact hlog3.trans_le (Real.log_le_log (by norm_num) (by nlinarith))
  have hlogx : (1 / 16 : ℝ) ≤ Real.log x := by
    have hlog3x : Real.log 3 ≤ x := by
      dsimp [x]
      exact Real.log_le_log (by norm_num) (by nlinarith)
    have hmono := Real.log_le_log (by linarith [Real.log_three_gt_d9]) hlog3x
    exact (one_sixteenth_le_log_log_three).trans hmono
  have hlog4 : Real.log 4 < 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hfloor : (⌊x⌋₊ : ℝ) + 1 ≤ 2 * x := by
    have hf := Nat.floor_le hx0.le
    have hfR : (⌊x⌋₊ : ℝ) ≤ x := hf
    linarith
  have hlogfloor : Real.log ((⌊x⌋₊ : ℝ) + 1) ≤ Real.log x + 1 := by
    calc
      Real.log ((⌊x⌋₊ : ℝ) + 1) ≤ Real.log (2 * x) :=
        Real.log_le_log (by positivity) hfloor
      _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx0.ne'
      _ ≤ Real.log x + 1 := by linarith [Real.log_two_lt_d9]
  have hsmall : (∑ p ∈ q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ x),
        ∑ j ∈ Icc 1 (q.factorization p), Real.log (p : ℝ) / (p : ℝ) ^ j) ≤
      2 * Real.log 4 * (3 + Real.log x) := by
    calc
      _ ≤ ∑ p ∈ q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ x),
            2 * Real.log (p : ℝ) / (p : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        exact prime_log_block_le p (q.factorization p)
          (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.two_le
      _ = 2 * (∑ p ∈ q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ x),
            Real.log (p : ℝ) / (p : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        ring
      _ ≤ 2 * (Real.log 4 * (2 + Real.log ((⌊x⌋₊ : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (weighted_prime_factors_filter_le q x hx0.le) (by norm_num)
      _ ≤ 2 * Real.log 4 * (3 + Real.log x) := by
        have hlog4nonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        nlinarith
  have hlarge : (∑ p ∈ q.primeFactors.filter (fun p : ℕ => ¬(p : ℝ) ≤ x),
        ∑ j ∈ Icc 1 (q.factorization p), Real.log (p : ℝ) / (p : ℝ) ^ j) ≤
      2 := by
    have hbound : (∑ p ∈ q.primeFactors.filter (fun p : ℕ => ¬(p : ℝ) ≤ x),
        ∑ j ∈ Icc 1 (q.factorization p), Real.log (p : ℝ) / (p : ℝ) ^ j) ≤
        (2 / x) * Real.log (q : ℝ) := by
      calc
        _ ≤ ∑ p ∈ q.primeFactors.filter (fun p : ℕ => ¬(p : ℝ) ≤ x),
              2 * Real.log (p : ℝ) / x := by
          apply Finset.sum_le_sum
          intro p hp
          have hpx : x < (p : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hp).2
          have hpp := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
          have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_le)
          exact (prime_log_block_le p (q.factorization p) hpp.two_le).trans
            (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hlog) hx0 hpx.le)
        _ = (2 / x) * (∑ p ∈ q.primeFactors.filter (fun p : ℕ => ¬(p : ℝ) ≤ x),
              Real.log (p : ℝ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p hp
          ring
        _ ≤ (2 / x) * Real.log (q : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc
            _ ≤ ∑ p ∈ q.primeFactors, Real.log (p : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun p hp hnot => Real.log_nonneg (by
                  exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le))
            _ ≤ Real.log (q : ℝ) := sum_prime_factors_log_le q hq0
    have hlogqx : Real.log (q : ℝ) ≤ x := by
      dsimp [x]
      exact Real.log_le_log (by linarith) (by nlinarith)
    have hone : Real.log (q : ℝ) / x ≤ 1 := (div_le_one hx0).mpr hlogqx
    apply hbound.trans
    calc
      (2 / x) * Real.log (q : ℝ) = 2 * (Real.log (q : ℝ) / x) := by ring
      _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hone (by norm_num)
      _ = 2 := by ring
  unfold prime_power_log_sum
  rw [← Finset.sum_filter_add_sum_filter_not q.primeFactors
    (fun p : ℕ => (p : ℝ) ≤ x)
    (fun p => ∑ j ∈ Icc 1 (q.factorization p), Real.log (p : ℝ) / (p : ℝ) ^ j)]
  have hlog4nonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  change _ ≤ 256 * Real.log x
  nlinarith [sq_nonneg (Real.log x - 1 / 16)]

/-- Markov's inequality applied to `log (n,q)` and the Euler-sum bound. -/
lemma card_gcd_gt_le_aux (N q : ℕ) (D : ℝ) (hq : 1 ≤ q) (hD : 1 < D) :
    (#{n ∈ Ioc N (2 * N) | D < (Nat.gcd n q : ℝ)} : ℝ) ≤
      (512 * (N : ℝ) * Real.log (Real.log (3 * (q : ℝ))) + Real.log (q : ℝ)) /
        Real.log D := by
  classical
  have hq0 : q ≠ 0 := by omega
  let M := (Ioc N (2 * N)).filter (fun n => D < (Nat.gcd n q : ℝ))
  have hsub : M ⊆ Ioc N (2 * N) := Finset.filter_subset _ _
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hmarkov : (M.card : ℝ) * Real.log D ≤
      ∑ n ∈ Ioc N (2 * N), Real.log (Nat.gcd n q : ℝ) := by
    calc
      (M.card : ℝ) * Real.log D = ∑ n ∈ M, Real.log D := by
        simp [nsmul_eq_mul]
      _ ≤ ∑ n ∈ M, Real.log (Nat.gcd n q : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        have hDn : D < (Nat.gcd n q : ℝ) := (Finset.mem_filter.mp hn).2
        exact (Real.log_lt_log (by linarith : 0 < D) hDn).le
      _ ≤ ∑ n ∈ Ioc N (2 * N), Real.log (Nat.gcd n q : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro n hn hnM
        have hnpos : 0 < n := by
          have := (Finset.mem_Ioc.mp hn).1
          omega
        have hg : Nat.gcd n q ≠ 0 :=
          (Nat.gcd_pos_of_pos_left (m := n) q hnpos).ne'
        exact Real.log_nonneg (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hg))
  have hsum := hmarkov.trans (sum_log_gcd_ioc_le N q hq0)
  have hpows := prime_pow_log_sum_le q hq
  have hNnonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hmain : (M.card : ℝ) * Real.log D ≤
      512 * (N : ℝ) * Real.log (Real.log (3 * (q : ℝ))) := by
    calc
      _ ≤ (2 * N : ℝ) * prime_power_log_sum q := hsum
      _ ≤ (2 * (N : ℝ)) * (256 * Real.log (Real.log (3 * (q : ℝ)))) :=
        mul_le_mul_of_nonneg_left hpows (by positivity)
      _ = 512 * (N : ℝ) * Real.log (Real.log (3 * (q : ℝ))) := by ring
  change (M.card : ℝ) ≤
    (512 * (N : ℝ) * Real.log (Real.log (3 * (q : ℝ))) + Real.log (q : ℝ)) /
      Real.log D
  calc
    (M.card : ℝ) ≤
        (512 * (N : ℝ) * Real.log (Real.log (3 * (q : ℝ)))) / Real.log D :=
      (le_div_iff₀ hlogD).mpr hmain
    _ ≤ (512 * (N : ℝ) * Real.log (Real.log (3 * (q : ℝ))) + Real.log (q : ℝ)) /
          Real.log D :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_right hlogq) hlogD.le

end MobiusHeisenberg.PeriodicModel.Gcd
