import MobiusHeisenberg.Lemma4.TuranKubilius
import MobiusHeisenberg.Lemma4.TKParameters
import MobiusHeisenberg.External.MRSTT
import MobiusHeisenberg.Lemma4.MertensTheorems

open Finset
open scoped ArithmeticFunction.Moebius

namespace MobiusHeisenberg.ShortInterval.TuranKubilius

open MobiusHeisenberg.ShortInterval

lemma mult_count_eq (a H d : ℕ) (hd : 0 < d) :
    #{n ∈ Ioc a (a + H) | d ∣ n} = (a + H) / d - a / d := by
  have h := Nat.Ioc_filter_modEq_card a (a + H) hd 0
  simp only [Nat.cast_zero, sub_zero, Rat.floor_natCast_div_natCast,      Nat.modEq_zero_iff_dvd] at h
  have hle : a / d ≤ (a + H) / d := Nat.div_le_div_right (Nat.le_add_right a H)
  have hleI : (0 : ℤ) ≤ (((a + H : ℕ) : ℤ)) / d - (a : ℤ) / d := by
    apply sub_nonneg.mpr
    exact_mod_cast hle
  rw [max_eq_left hleI] at h
  norm_cast at h

lemma cast_nat_div_eq (H d : ℕ) (hd : 0 < d) :
    ((H / d : ℕ) : ℝ) = (H : ℝ) / d - ((H % d : ℕ) : ℝ) / d := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.div_add_mod H d)
  push_cast at h
  field_simp
  nlinarith

lemma abs_cerr_le_one (a H d : ℕ) (hd : 0 < d) : |MobiusHeisenberg.ShortInterval.Weight.cerr a H d| ≤ 1 := by
  rw [MobiusHeisenberg.ShortInterval.Weight.cerr, mult_count_eq a H d hd]
  have hle : a / d ≤ (a + H) / d := Nat.div_le_div_right (Nat.le_add_right a H)
  rw [Nat.cast_sub hle]
  have hdive : (H : ℝ) / d = (H / d : ℕ) + ((H % d : ℕ) : ℝ) / d := by
    linarith [cast_nat_div_eq H d hd]
  have hr : ((H % d : ℕ) : ℝ) / d ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hd)]
    exact_mod_cast (Nat.mod_lt H hd).le
  have hr0 : (0 : ℝ) ≤ ((H % d : ℕ) : ℝ) / d := by positivity
  by_cases h : d ≤ a % d + H % d
  · rw [Nat.add_div_eq_of_le_mod_add_mod h hd]
    rw [hdive]
    push_cast
    have hnn : 0 ≤ ((a / d : ℕ) : ℝ) + ((H / d : ℕ) : ℝ) + 1 - ((a / d : ℕ) : ℝ) -
        (((H / d : ℕ) : ℝ) + ((H % d : ℕ) : ℝ) / d) := by linarith
    rw [abs_of_nonneg hnn]
    have heq : ((a / d : ℕ) : ℝ) + ((H / d : ℕ) : ℝ) + 1 - ((a / d : ℕ) : ℝ) -
        (((H / d : ℕ) : ℝ) + ((H % d : ℕ) : ℝ) / d) =
        1 - ((H % d : ℕ) : ℝ) / d := by ring
    rw [heq]
    linarith
  · rw [Nat.add_div_eq_of_add_mod_lt (Nat.lt_of_not_ge h)]
    rw [hdive]
    push_cast
    have hnp : ((a / d : ℕ) : ℝ) + ((H / d : ℕ) : ℝ) - ((a / d : ℕ) : ℝ) -
        (((H / d : ℕ) : ℝ) + ((H % d : ℕ) : ℝ) / d) ≤ 0 := by linarith
    rw [abs_of_nonpos hnp]
    have heq : -(((a / d : ℕ) : ℝ) + ((H / d : ℕ) : ℝ) - ((a / d : ℕ) : ℝ) -
        (((H / d : ℕ) : ℝ) + ((H % d : ℕ) : ℝ) / d)) =
        ((H % d : ℕ) : ℝ) / d := by ring
    rw [heq]
    linarith

lemma prime_set_mem {ϵ κ : ℝ} {N p : ℕ} (hp : p ∈ MobiusHeisenberg.ShortInterval.prime_set ϵ κ N) :
    (N : ℝ) ^ κ < p ∧ p ≤ (N : ℝ) ^ (ϵ / 10) ∧ p.Prime := by
  simp only [MobiusHeisenberg.ShortInterval.prime_set, MobiusHeisenberg.ShortInterval.Weight.primes_between, Finset.mem_filter, Finset.mem_Ioc] at hp
  have h₁ : (N : ℝ) ^ κ < (p : ℝ) := by
    have h := Nat.lt_floor_add_one ((N : ℝ) ^ κ)
    have hp' : ((⌊(N : ℝ) ^ κ⌋₊ + 1 : ℕ) : ℝ) ≤ p := by
      exact_mod_cast Nat.succ_le_of_lt hp.1.1
    push_cast at hp'
    linarith
  have h₂ : (p : ℝ) ≤ (N : ℝ) ^ (ϵ / 10) := by
    exact (by exact_mod_cast hp.1.2 : (p : ℝ) ≤ ⌊(N : ℝ) ^ (ϵ / 10)⌋₊).trans
      (Nat.floor_le (by positivity))
  exact ⟨h₁, h₂, hp.2⟩

lemma prime_set_prime {ϵ κ : ℝ} {N p : ℕ} (hp : p ∈ MobiusHeisenberg.ShortInterval.prime_set ϵ κ N) : p.Prime :=
  (prime_set_mem hp).2.2

lemma prime_set_card_le {ϵ κ : ℝ} (hκ : 0 < κ) {N : ℕ} (hN : 1 ≤ N) :
    ((MobiusHeisenberg.ShortInterval.prime_set ϵ κ N).card : ℝ) ≤ (N : ℝ) ^ (ϵ / 10) := by
  have hsub : MobiusHeisenberg.ShortInterval.prime_set ϵ κ N ⊆ Ioc ⌊(N : ℝ) ^ κ⌋₊ ⌊(N : ℝ) ^ (ϵ / 10)⌋₊ := by
    intro p hp
    exact (Finset.mem_filter.mp (show p ∈ {p ∈ Ioc ⌊(N : ℝ) ^ κ⌋₊ ⌊(N : ℝ) ^ (ϵ / 10)⌋₊ | p.Prime} from hp)).1
  calc
    ((MobiusHeisenberg.ShortInterval.prime_set ϵ κ N).card : ℝ) ≤ ((Ioc ⌊(N : ℝ) ^ κ⌋₊ ⌊(N : ℝ) ^ (ϵ / 10)⌋₊).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    _ = ((⌊(N : ℝ) ^ (ϵ / 10)⌋₊ - ⌊(N : ℝ) ^ κ⌋₊ : ℕ) : ℝ) := by simp
    _ ≤ (⌊(N : ℝ) ^ (ϵ / 10)⌋₊ : ℝ) := by
      exact_mod_cast Nat.sub_le _ _
    _ ≤ (N : ℝ) ^ (ϵ / 10) := Nat.floor_le (by positivity)

lemma s2_prime_set_le {ϵ κ : ℝ} (hκ : 0 < κ) {N : ℕ} (hN : 1 ≤ N) :
    MobiusHeisenberg.ShortInterval.Weight.s2 (MobiusHeisenberg.ShortInterval.prime_set ϵ κ N) ≤ 2 / (N : ℝ) ^ κ := by
  let y : ℝ := (N : ℝ) ^ κ
  let w : ℝ := (N : ℝ) ^ (ϵ / 10)
  have hy : 1 ≤ y := by
    dsimp [y]
    exact Real.one_le_rpow (by exact_mod_cast hN) hκ.le
  have hsub : MobiusHeisenberg.ShortInterval.prime_set ϵ κ N ⊆ Ioo ⌊y⌋₊ (⌊w⌋₊ + 1) := by
    intro p hp
    have h := prime_set_mem hp
    have hpf : ⌊y⌋₊ < p := by
      by_contra hn
      have : p ≤ ⌊y⌋₊ := Nat.le_of_not_gt hn
      have : (p : ℝ) ≤ y := (by exact_mod_cast this : (p : ℝ) ≤ ⌊y⌋₊).trans (Nat.floor_le (by linarith : (0 : ℝ) ≤ y))
      linarith
    have hwf : p ≤ ⌊w⌋₊ := by
      by_contra hn
      have : ⌊w⌋₊ < p := Nat.lt_of_not_ge hn
      have : w < (p : ℝ) := (Nat.floor_lt (by positivity : (0 : ℝ) ≤ w)).mp this
      linarith
    simp only [Finset.mem_Ioo]
    exact ⟨hpf, Nat.lt_succ_of_le hwf⟩
  have htail := sum_Ioo_inv_sq_le (α := ℝ) ⌊y⌋₊ (⌊w⌋₊ + 1)
  calc
    MobiusHeisenberg.ShortInterval.Weight.s2 (MobiusHeisenberg.ShortInterval.prime_set ϵ κ N) ≤ ∑ p ∈ Ioo ⌊y⌋₊ (⌊w⌋₊ + 1), (1 : ℝ) / (p : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = ∑ p ∈ Ioo ⌊y⌋₊ (⌊w⌋₊ + 1), ((p : ℝ) ^ 2)⁻¹ := by
      apply Finset.sum_congr rfl
      intro p _
      simp [one_div]
    _ ≤ 2 / ((⌊y⌋₊ : ℝ) + 1) := htail
    _ ≤ 2 / y := by
      apply div_le_div_of_nonneg_left (by norm_num) (by linarith : (0 : ℝ) < y)
      have h := Nat.lt_floor_add_one y
      linarith

lemma omega_cast_eq_sum {P : Finset ℕ} (n : ℕ) :
    (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ) = ∑ p ∈ P, if p ∣ n then (1 : ℝ) else 0 := by
  rw [MobiusHeisenberg.ShortInterval.Weight.omega_p, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Nat.cast_ite]
  split_ifs <;> norm_num

lemma sum_omega_eq (a H : ℕ) (P : Finset ℕ) :
    (∑ n ∈ Ioc a (a + H), (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ)) =
      (H : ℝ) * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P + ∑ p ∈ P, MobiusHeisenberg.ShortInterval.Weight.cerr a H p := by
  simp_rw [omega_cast_eq_sum]
  rw [Finset.sum_comm]
  have hp (p : ℕ) :
      (∑ n ∈ Ioc a (a + H), if p ∣ n then (1 : ℝ) else 0) =
        (H : ℝ) / p + MobiusHeisenberg.ShortInterval.Weight.cerr a H p := by
    simp only [Finset.sum_boole]
    rw [MobiusHeisenberg.ShortInterval.Weight.cerr]
    ring
  simp_rw [hp, div_eq_mul_inv]
  rw [Finset.sum_add_distrib, MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum, ← Finset.mul_sum]
  simp [one_div]

lemma sum_omega_error_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (a H : ℕ) :
    |(∑ n ∈ Ioc a (a + H), (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ)) - (H : ℝ) * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P| ≤ P.card := by
  rw [sum_omega_eq, add_sub_cancel_left]
  calc
    |∑ p ∈ P, MobiusHeisenberg.ShortInterval.Weight.cerr a H p| ≤ ∑ p ∈ P, |MobiusHeisenberg.ShortInterval.Weight.cerr a H p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ P, (1 : ℝ) := Finset.sum_le_sum fun p hp =>
      abs_cerr_le_one a H p (hP p hp).pos
    _ = P.card := by simp

lemma sum_div_ind_eq (a H d : ℕ) :
    (∑ n ∈ Ioc a (a + H), if d ∣ n then (1 : ℝ) else 0) =
      (H : ℝ) / d + MobiusHeisenberg.ShortInterval.Weight.cerr a H d := by
  rw [Finset.sum_boole, MobiusHeisenberg.ShortInterval.Weight.cerr]
  ring

lemma sum_erase_inv_mul {P : Finset ℕ} :
    (∑ p ∈ P, ∑ q ∈ P.erase p, (1 : ℝ) / ((p : ℝ) * q)) = MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P ^ 2 - MobiusHeisenberg.ShortInterval.Weight.s2 P := by
  have hinner (p : ℕ) (hp : p ∈ P) :
      (∑ q ∈ P.erase p, (1 : ℝ) / q) = MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P - 1 / p := by
    have h := Finset.sum_erase_add P (fun q : ℕ => (1 : ℝ) / q) hp
    dsimp [MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum]
    linarith
  calc
    (∑ p ∈ P, ∑ q ∈ P.erase p, (1 : ℝ) / ((p : ℝ) * q)) =
        ∑ p ∈ P, (1 / (p : ℝ)) * (MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P - 1 / p) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [← hinner p hp, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    _ = MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P ^ 2 - MobiusHeisenberg.ShortInterval.Weight.s2 P := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have h₁ : (∑ p ∈ P, (1 / (p : ℝ)) * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P) = MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P ^ 2 := by
        rw [← Finset.sum_mul, MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum]
        ring
      rw [h₁]
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      ring

lemma omega_sq_eq (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (n : ℕ) :
    (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ) ^ 2 =
      (∑ p ∈ P, if p ∣ n then (1 : ℝ) else 0) +
        ∑ p ∈ P, ∑ q ∈ P.erase p, if p * q ∣ n then (1 : ℝ) else 0 := by
  let I : ℕ → ℝ := fun p => if p ∣ n then 1 else 0
  have hfull : (∑ p ∈ P, I p) ^ 2 = ∑ p ∈ P, ∑ q ∈ P, I p * I q := by
    rw [pow_two, Finset.sum_mul_sum]
  have hoff : (∑ p ∈ P, ∑ q ∈ P, I p * I q) =
      (∑ p ∈ P, ∑ q ∈ P.erase p, I p * I q) + ∑ p ∈ P, I p := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [← Finset.sum_erase_add P (fun q => I p * I q) hp]
    have hsq : I p * I p = I p := by
      dsimp [I]
      split_ifs <;> ring
    rw [hsq]
  have hprod (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ P.erase p) :
      I p * I q = if p * q ∣ n then (1 : ℝ) else 0 := by
    have hq' := Finset.mem_erase.mp hq
    have hcop : p.Coprime q := (Nat.coprime_primes (hP p hp) (hP q hq'.2)).mpr hq'.1.symm
    have hiff : p * q ∣ n ↔ p ∣ n ∧ q ∣ n := by
      constructor
      · intro h
        exact ⟨dvd_trans (dvd_mul_right p q) h, dvd_trans (dvd_mul_left q p) h⟩
      · intro h
        exact hcop.mul_dvd_of_dvd_of_dvd h.1 h.2
    dsimp [I]
    by_cases hpdiv : p ∣ n <;> by_cases hqdiv : q ∣ n <;>
      simp [hpdiv, hqdiv, hiff]
  rw [omega_cast_eq_sum]
  change (∑ p ∈ P, I p) ^ 2 = _
  rw [hfull, hoff, add_comm (∑ p ∈ P, ∑ q ∈ P.erase p, I p * I q) (∑ p ∈ P, I p)]
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    exact hprod p hp q hq

lemma sum_omega_sq_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (a H : ℕ) :
    (∑ n ∈ Ioc a (a + H), (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ) ^ 2) ≤
      (H : ℝ) * (MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P ^ 2 + MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P) + (P.card : ℝ) ^ 2 + P.card := by
  have hid (n : ℕ) : (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ) ^ 2 =
      (∑ p ∈ P, if p ∣ n then (1 : ℝ) else 0) +
        ∑ p ∈ P, ∑ q ∈ P.erase p, if p * q ∣ n then (1 : ℝ) else 0 :=
    omega_sq_eq P hP n
  calc
    (∑ n ∈ Ioc a (a + H), (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ) ^ 2) =
        (∑ n ∈ Ioc a (a + H), ∑ p ∈ P, if p ∣ n then (1 : ℝ) else 0) +
          ∑ n ∈ Ioc a (a + H), ∑ p ∈ P, ∑ q ∈ P.erase p,
            if p * q ∣ n then (1 : ℝ) else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n _
      exact hid n
    _ = ∑ p ∈ P, ((H : ℝ) / p + MobiusHeisenberg.ShortInterval.Weight.cerr a H p) +
          ∑ p ∈ P, ∑ q ∈ P.erase p,
            ((H : ℝ) / ((p : ℝ) * q) + MobiusHeisenberg.ShortInterval.Weight.cerr a H (p * q)) := by
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        simp_rw [sum_div_ind_eq, Finset.sum_add_distrib]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.sum_comm]
        simp_rw [sum_div_ind_eq, Finset.sum_add_distrib]
        norm_cast
    _ = (H : ℝ) * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P + (∑ p ∈ P, MobiusHeisenberg.ShortInterval.Weight.cerr a H p) +
          (H : ℝ) * (MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P ^ 2 - MobiusHeisenberg.ShortInterval.Weight.s2 P) +
            ∑ p ∈ P, ∑ q ∈ P.erase p, MobiusHeisenberg.ShortInterval.Weight.cerr a H (p * q) := by
      simp_rw [Finset.sum_add_distrib]
      have hY : (∑ p ∈ P, (H : ℝ) / p) = (H : ℝ) * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.mul_sum]
        simp [MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum, one_div]
      have hO : (∑ p ∈ P, ∑ q ∈ P.erase p, (H : ℝ) / ((p : ℝ) * q)) =
          (H : ℝ) * (MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P ^ 2 - MobiusHeisenberg.ShortInterval.Weight.s2 P) := by
        rw [show (∑ p ∈ P, ∑ q ∈ P.erase p, (H : ℝ) / ((p : ℝ) * q)) =
            (H : ℝ) * ∑ p ∈ P, ∑ q ∈ P.erase p, (1 : ℝ) / ((p : ℝ) * q) by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q _
          ring]
        rw [sum_erase_inv_mul]
      rw [hY, hO]
      ring
    _ ≤ (H : ℝ) * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P + (P.card : ℝ) +
          (H : ℝ) * (MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P ^ 2 - MobiusHeisenberg.ShortInterval.Weight.s2 P) + (P.card : ℝ) ^ 2 := by
      have h₁ : (∑ p ∈ P, MobiusHeisenberg.ShortInterval.Weight.cerr a H p) ≤ P.card := by
        calc
          (∑ p ∈ P, MobiusHeisenberg.ShortInterval.Weight.cerr a H p) ≤ |(∑ p ∈ P, MobiusHeisenberg.ShortInterval.Weight.cerr a H p)| := le_abs_self _
          _ ≤ ∑ p ∈ P, |MobiusHeisenberg.ShortInterval.Weight.cerr a H p| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ p ∈ P, (1 : ℝ) := Finset.sum_le_sum fun p hp =>
            abs_cerr_le_one a H p (hP p hp).pos
          _ = P.card := by simp
      have h₂ : (∑ p ∈ P, ∑ q ∈ P.erase p, MobiusHeisenberg.ShortInterval.Weight.cerr a H (p * q)) ≤ (P.card : ℝ) ^ 2 := by
        calc
          (∑ p ∈ P, ∑ q ∈ P.erase p, MobiusHeisenberg.ShortInterval.Weight.cerr a H (p * q)) ≤
              |(∑ p ∈ P, ∑ q ∈ P.erase p, MobiusHeisenberg.ShortInterval.Weight.cerr a H (p * q))| := le_abs_self _
          _ ≤ ∑ p ∈ P, |(∑ q ∈ P.erase p, MobiusHeisenberg.ShortInterval.Weight.cerr a H (p * q))| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ p ∈ P, ∑ q ∈ P.erase p, |MobiusHeisenberg.ShortInterval.Weight.cerr a H (p * q)| := by
            apply Finset.sum_le_sum
            intro p hp
            exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ p ∈ P, ∑ q ∈ P.erase p, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro p hp
            apply Finset.sum_le_sum
            intro q hq
            exact abs_cerr_le_one a H (p * q) (mul_pos (hP p hp).pos (hP q (Finset.mem_erase.mp hq).2).pos)
          _ ≤ ∑ p ∈ P, ∑ q ∈ P, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro p _
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p P) (by intros; positivity)
          _ = (P.card : ℝ) ^ 2 := by simp [pow_two]
      linarith
    _ ≤ (H : ℝ) * (MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P ^ 2 + MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P) + (P.card : ℝ) ^ 2 + P.card := by
      have hS : 0 ≤ MobiusHeisenberg.ShortInterval.Weight.s2 P := Finset.sum_nonneg fun p _ => by positivity
      have hHS : 0 ≤ (H : ℝ) * MobiusHeisenberg.ShortInterval.Weight.s2 P := mul_nonneg (Nat.cast_nonneg H) hS
      nlinarith

lemma sum_center_sq_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (a H : ℕ) :
    (∑ n ∈ Ioc a (a + H), (MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P - (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ)) ^ 2) ≤
      (H : ℝ) * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P +
        4 * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P * P.card + (P.card : ℝ) ^ 2 + P.card := by
  have hlin := sum_omega_error_le hP a H
  have hlin' : (H : ℝ) * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P - P.card ≤
      ∑ n ∈ Ioc a (a + H), (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ) := by
    have := (abs_le.mp hlin).1
    linarith
  have hY0 : 0 ≤ MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P := Finset.sum_nonneg fun p _ => by positivity
  have hmul := mul_le_mul_of_nonneg_left hlin' (by positivity : 0 ≤ 2 * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P)
  have hsq := sum_omega_sq_le hP a H
  have hid : (∑ n ∈ Ioc a (a + H), (MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P - (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ)) ^ 2) =
      (H : ℝ) * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P ^ 2 -
        2 * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P * (∑ n ∈ Ioc a (a + H), (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ)) +
          ∑ n ∈ Ioc a (a + H), (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ) ^ 2 := by
    simp_rw [sub_sq]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.add_sub_cancel_left ]
  rw [hid]
  have hmul' := neg_le_neg hmul
  nlinarith

lemma sum_abs_center_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (a H : ℕ) :
    (∑ n ∈ Ioc a (a + H), |MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P - (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ)|) ≤
      Real.sqrt H * Real.sqrt ((H : ℝ) * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P +
        4 * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P * P.card + (P.card : ℝ) ^ 2 + P.card) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Ioc a (a + H))
    (fun n => |MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P - (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ)|) (fun _ => (1 : ℝ))
  have hS := sum_center_sq_le hP a H
  have hS0 : 0 ≤ ∑ n ∈ Ioc a (a + H), (MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P - (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun n _ => sq_nonneg _
  have hmono : Real.sqrt (∑ n ∈ Ioc a (a + H), (MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P - (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ)) ^ 2) ≤
      Real.sqrt ((H : ℝ) * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P +
        4 * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P * P.card + (P.card : ℝ) ^ 2 + P.card) :=
    Real.sqrt_le_sqrt hS
  have hmul := mul_le_mul_of_nonneg_left hmono (Real.sqrt_nonneg H)
  have hsq (n : ℕ) : |MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P - (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ)| ^ 2 =
      (MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P - (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ)) ^ 2 := sq_abs _
  simp_rw [hsq] at hcs
  have hcs' : (∑ n ∈ Ioc a (a + H), |MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P - (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ)|) ≤
      Real.sqrt (∑ n ∈ Ioc a (a + H), (MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P - (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ)) ^ 2) *
        Real.sqrt H := by
    simpa [mul_comm] using hcs
  exact hcs'.trans (by simpa [mul_comm] using hmul)

lemma moebius_div_eq_neg_of_squarefree {n p : ℕ} (hp : p.Prime)
    (hpdiv : p ∣ n) (hn : Squarefree n) : μ (n / p) = -μ n := by
  have hnp : Squarefree (n / p) := hn.squarefree_of_dvd (Nat.div_dvd_of_dvd hpdiv)
  have hnot : ¬p ∣ n / p := by
    intro h
    have hnsq : ¬p * p ∣ n := (Nat.squarefree_iff_prime_squarefree.mp hn) p hp
    have hlast : p * (n / p) ∣ n := by rw [Nat.mul_div_cancel' hpdiv]
    exact hnsq ((Nat.mul_dvd_mul_left p h).trans hlast)
  have hcop : p.Coprime (n / p) := hp.coprime_iff_not_dvd.mpr hnot
  have h := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  rw [Nat.mul_div_cancel' hpdiv, ArithmeticFunction.moebius_apply_prime hp] at h
  linarith

lemma prime_eq_of_moebius_div_sq {n p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hpdiv : p ∣ n) (hnp : μ (n / p) ≠ 0) (hrsq : r * r ∣ n) : r = p := by
  by_cases hrp : r = p
  · exact hrp
  have hs : Squarefree (n / p) := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hnp
  have hcop : (r * r).Coprime p := by
    simpa [pow_two] using ((Nat.coprime_primes hr hp).mpr hrp).pow_left 2
  have hd : r * r ∣ n / p := by
    apply hcop.dvd_of_dvd_mul_left
    simpa only [Nat.mul_div_cancel' hpdiv] using hrsq
  exact False.elim ((Nat.squarefree_iff_prime_squarefree.mp hs) r hr hd)

lemma moebius_div_nonzero_unique {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {n p q : ℕ} (hpP : p ∈ P) (hpdiv : p ∣ n) (hpμ : μ (n / p) ≠ 0)
    (hqP : q ∈ P) (hqdiv : q ∣ n) (hqμ : μ (n / q) ≠ 0)
    (hns : ¬Squarefree n) : p = q := by
  by_contra hpq
  apply hns
  rw [Nat.squarefree_iff_prime_squarefree]
  intro r hr hrsq
  have h₁ : r = p := prime_eq_of_moebius_div_sq (hP p hpP) hr hpdiv hpμ hrsq
  have h₂ : r = q := prime_eq_of_moebius_div_sq (hP q hqP) hr hqdiv hqμ hrsq
  exact hpq (h₁.symm.trans h₂)

lemma abs_moebius_omega_add_conv_le_one {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (n : ℕ) :
    |(μ n : ℝ) * (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ) + (MobiusHeisenberg.ShortInterval.Weight.prime_divisor_moebius_sum P n : ℝ)| ≤ 1 := by
  by_cases hn : Squarefree n
  · have hconv : MobiusHeisenberg.ShortInterval.Weight.prime_divisor_moebius_sum P n = ∑ p ∈ P with p ∣ n, -μ n := by
      rw [MobiusHeisenberg.ShortInterval.Weight.prime_divisor_moebius_sum]
      apply Finset.sum_congr rfl
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact moebius_div_eq_neg_of_squarefree (hP p hp'.1) hp'.2 hn
    rw [hconv]
    have hcard : (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ) = ((P.filter fun p => p ∣ n).card : ℝ) := rfl
    rw [hcard]
    simp only [Finset.sum_const, nsmul_eq_mul  ]
    push_cast
    rw [show (μ n : ℝ) * ((P.filter fun p => p ∣ n).card : ℝ) +
        ((P.filter fun p => p ∣ n).card : ℝ) * -(μ n : ℝ) = 0 by ring]
    simp
  · have hμ : (μ n : ℝ) = 0 := by
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn]
      norm_num
    by_cases hex : ∃ p ∈ P, p ∣ n ∧ μ (n / p) ≠ 0
    · obtain ⟨p, hpP, hpdiv, hpμ⟩ := hex
      have hs : MobiusHeisenberg.ShortInterval.Weight.prime_divisor_moebius_sum P n = μ (n / p) := by
        rw [MobiusHeisenberg.ShortInterval.Weight.prime_divisor_moebius_sum]
        apply Finset.sum_eq_single p
        · intro q hq hqp
          have hq' := Finset.mem_filter.mp hq
          by_cases hqμ : μ (n / q) = 0
          · simp [hqμ]
          · exact False.elim (hqp ((moebius_div_nonzero_unique (n := n) (p := p) (q := q)
              hP hpP hpdiv hpμ hq'.1 hq'.2 hqμ hn).symm))
        · intro hpnot
          exact False.elim (hpnot (Finset.mem_filter.mpr ⟨hpP, hpdiv⟩))
      rw [hs, hμ, zero_mul, zero_add]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n / p))
    · have hs : MobiusHeisenberg.ShortInterval.Weight.prime_divisor_moebius_sum P n = 0 := by
        rw [MobiusHeisenberg.ShortInterval.Weight.prime_divisor_moebius_sum]
        apply Finset.sum_eq_zero
        intro p hp
        by_contra hpμ
        exact hex ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2, hpμ⟩
      rw [hs, hμ, zero_mul, zero_add]
      norm_num

lemma abs_mu_sub_f_p_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hY : 0 < MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P) (n : ℕ) :
    |(μ n : ℝ) - MobiusHeisenberg.ShortInterval.Weight.convolution_weight P n| ≤
      (|MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P - (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ)| + 1) / MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P := by
  have heq : (μ n : ℝ) - MobiusHeisenberg.ShortInterval.Weight.convolution_weight P n =
      (MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P * (μ n : ℝ) + MobiusHeisenberg.ShortInterval.Weight.prime_divisor_moebius_sum P n) / MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P := by
    rw [MobiusHeisenberg.ShortInterval.Weight.convolution_weight]
    field_simp
    ring
  rw [heq, abs_div, abs_of_pos hY]
  apply div_le_div_of_nonneg_right _ hY.le
  calc
    |MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P * (μ n : ℝ) + MobiusHeisenberg.ShortInterval.Weight.prime_divisor_moebius_sum P n|
        = |(MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P - (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ)) * (μ n : ℝ) +
            ((μ n : ℝ) * (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ) + MobiusHeisenberg.ShortInterval.Weight.prime_divisor_moebius_sum P n)| := by congr 1; ring
    _ ≤ |(MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P - (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ)) * (μ n : ℝ)| +
          |(μ n : ℝ) * (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ) + MobiusHeisenberg.ShortInterval.Weight.prime_divisor_moebius_sum P n| := abs_add_le _ _
    _ ≤ |MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P - (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ)| +
          |(μ n : ℝ) * (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ) + MobiusHeisenberg.ShortInterval.Weight.prime_divisor_moebius_sum P n| := by
      have habs : |(MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P - (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ)) * (μ n : ℝ)| ≤
          |MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P - (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ)| := by
        rw [abs_mul]
        calc
          |MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P - (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ)| * |(μ n : ℝ)|
              ≤ |MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P - (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ)| * 1 :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)) (abs_nonneg _)
          _ = _ := mul_one _
      exact add_le_add habs le_rfl
    _ ≤ |MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P - (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ)| + 1 := by
      gcongr
      exact abs_moebius_omega_add_conv_le_one hP n

lemma sum_abs_mu_sub_f_p_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hY : 0 < MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P) (a H : ℕ) :
    (∑ n ∈ Ioc a (a + H), |(μ n : ℝ) - MobiusHeisenberg.ShortInterval.Weight.convolution_weight P n|) ≤
      (1 / MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P) *
        ((∑ n ∈ Ioc a (a + H), |MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P - (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ)|) + H) := by
  calc
    (∑ n ∈ Ioc a (a + H), |(μ n : ℝ) - MobiusHeisenberg.ShortInterval.Weight.convolution_weight P n|) ≤
        ∑ n ∈ Ioc a (a + H),
          (|MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P - (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ)| + 1) / MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P :=
      Finset.sum_le_sum fun n _ => abs_mu_sub_f_p_le hP hY n
    _ = (1 / MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P) *
        ((∑ n ∈ Ioc a (a + H), |MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P - (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ)|) + H) := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc,
        Nat.add_sub_cancel_left ]
      ring

lemma center_error_bound {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (a H : ℕ)
    (hH : 0 < H) (hY : 1 ≤ MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P) (hPH : (P.card : ℝ) ≤ (H : ℝ))
    (hCsqH : (P.card : ℝ) ^ 2 ≤ (H : ℝ)) :
    4 * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P * P.card + (P.card : ℝ) ^ 2 + P.card ≤ 6 * (H : ℝ) * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P := by
  have hY0 : 0 ≤ MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P := by linarith
  have hC0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hC := mul_le_mul_of_nonneg_left hPH (by positivity : 0 ≤ 4 * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P)
  have hCH : (P.card : ℝ) ≤ (H : ℝ) := by linarith
  have hcH := mul_le_mul_of_nonneg_left hCH hC0
  nlinarith

lemma sum_abs_mu_sub_f_p_le_half {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (a H : ℕ) (hH : 0 < H) (hY : 1 ≤ MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P)
    (hPH : (P.card : ℝ) ≤ (H : ℝ))
    (hCsqH : (P.card : ℝ) ^ 2 ≤ (H : ℝ)) :
    (∑ n ∈ Ioc a (a + H), |(μ n : ℝ) - MobiusHeisenberg.ShortInterval.Weight.convolution_weight P n|) ≤
      (H : ℝ) * (1 / MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P + Real.sqrt (7 / MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P)) := by
  have hY0 : 0 < MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P := by linarith
  have hYnon : 0 ≤ MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P := hY0.le
  have hS : (∑ n ∈ Ioc a (a + H), |MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P - (MobiusHeisenberg.ShortInterval.Weight.omega_p P n : ℝ)|) ≤
      Real.sqrt H * Real.sqrt (7 * (H : ℝ) * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P) := by
    apply (sum_abs_center_le hP a H).trans
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg H)
    apply Real.sqrt_le_sqrt
    have hE := center_error_bound hP a H hH hY hPH hCsqH
    nlinarith
  have hsqrt : Real.sqrt H * Real.sqrt (7 * (H : ℝ) * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P) =
      (H : ℝ) * Real.sqrt (7 * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P) := by
    rw [← Real.sqrt_mul (x := (H : ℝ)) (y := 7 * (H : ℝ) * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P) (Nat.cast_nonneg H)]
    rw [show (H : ℝ) * (7 * (H : ℝ) * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P) = (H : ℝ) ^ 2 * (7 * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P) by ring]
    rw [Real.sqrt_mul (x := (H : ℝ) ^ 2) (y := 7 * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P)
      (show 0 ≤ (H : ℝ) ^ 2 from sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg H)]
  rw [hsqrt] at hS
  have hmain := (sum_abs_mu_sub_f_p_le hP hY0 a H).trans
    (mul_le_mul_of_nonneg_left (add_le_add hS (le_refl (H : ℝ)))
      (by positivity : 0 ≤ 1 / MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P))
  have heq : (1 / MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P) *
      ((H : ℝ) * Real.sqrt (7 * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P) + H) =
      (H : ℝ) * (1 / MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P + Real.sqrt (7 / MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P)) := by
    have hval : Real.sqrt (7 * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P) = MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P * Real.sqrt ((7 : ℝ) / MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P) := by
      have hc : (MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P) ^ 2 * ((7 : ℝ) / MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P) = 7 * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P := by
        field_simp [hY0.ne']
      calc
        Real.sqrt (7 * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P) = Real.sqrt ((MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P) ^ 2 * ((7 : ℝ) / MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P)) :=
          congrArg Real.sqrt hc.symm
        _ = Real.sqrt ((MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P) ^ 2) * Real.sqrt ((7 : ℝ) / MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P) :=
          Real.sqrt_mul (sq_nonneg _) _
        _ = _ := by rw [Real.sqrt_sq hYnon]
    rw [hval]
    field_simp [hY0.ne']
    ring
  rwa [heq] at hmain

lemma sum_error_quarter_of_large_y0 {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (a H : ℕ) (hH : 0 < H) (τ : ℝ) (hτ : 0 < τ)
    (hY : 2 + 8 / τ + 2048 / τ ^ 2 ≤ MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P)
    (hPH : (P.card : ℝ) ≤ (H : ℝ))
    (hCsqH : (P.card : ℝ) ^ 2 ≤ (H : ℝ)) :
    (∑ n ∈ Ioc a (a + H), |(μ n : ℝ) - MobiusHeisenberg.ShortInterval.Weight.convolution_weight P n|) ≤ τ * H / 4 := by
  have h81 : (0 : ℝ) ≤ 8 / τ := by positivity
  have h20480 : (0 : ℝ) ≤ 2048 / τ ^ 2 := by positivity
  have hY1 : 1 ≤ MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P := by linarith
  have hYpos : 0 < MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P := by linarith
  have h8 : (8 : ℝ) / τ ≤ MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P := by linarith
  have h2048 : (2048 : ℝ) / τ ^ 2 ≤ MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P := by linarith
  have hdiv : 1 / MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P ≤ τ / 8 := by
    rw [div_le_iff₀ hYpos]
    have h := (div_le_iff₀ hτ).mp h8
    nlinarith
  have hsq : (7 : ℝ) / MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P ≤ (τ / 8) ^ 2 := by
    rw [div_le_iff₀ hYpos]
    have h := (div_le_iff₀ (sq_pos_of_pos hτ)).mp h2048
    nlinarith
  have hs : Real.sqrt ((7 : ℝ) / MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P) ≤ τ / 8 :=
    (Real.sqrt_le_left (by positivity)).mpr hsq
  have hmain := sum_abs_mu_sub_f_p_le_half hP a H hH hY1 hPH hCsqH
  have hcoef : 1 / MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P + Real.sqrt ((7 : ℝ) / MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P) ≤ τ / 4 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hcoef (Nat.cast_nonneg H)
  nlinarith

lemma prime_set_ratio_bounds {ϵ κ : ℝ} (hϵ : 0 < ϵ) (hκ : 0 < κ) {N H : ℕ} (hN : 1 ≤ N)
    (hH : (N : ℝ) ^ ϵ ≤ H) :
    ((MobiusHeisenberg.ShortInterval.prime_set ϵ κ N).card : ℝ) ≤ (H : ℝ) ∧
      ((MobiusHeisenberg.ShortInterval.prime_set ϵ κ N).card : ℝ) ^ 2 ≤ (H : ℝ) := by
  have hC := prime_set_card_le (ϵ := ϵ) hκ hN
  have hNpos : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNnon : (0 : ℝ) ≤ N := by linarith
  have hsmall : (N : ℝ) ^ (ϵ / 10) ≤ (N : ℝ) ^ ϵ :=
    Real.rpow_le_rpow_of_exponent_le hNpos (by linarith)
  have hratio : ((MobiusHeisenberg.ShortInterval.prime_set ϵ κ N).card : ℝ) ≤ (H : ℝ) := by
    linarith
  refine ⟨hratio, ?_⟩
  have hpow : (((N : ℝ) ^ (ϵ / 10)) ^ 2) = (N : ℝ) ^ (ϵ / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNnon]
    congr 1
    ring
  have hpowle : (N : ℝ) ^ (ϵ / 5) ≤ (N : ℝ) ^ ϵ :=
    Real.rpow_le_rpow_of_exponent_le hNpos (by linarith)
  have hsquare : ((MobiusHeisenberg.ShortInterval.prime_set ϵ κ N).card : ℝ) ^ 2 ≤
      ((N : ℝ) ^ (ϵ / 10)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hC 2
  have hnon : (0 : ℝ) ≤ (N : ℝ) ^ (ϵ / 5) := Real.rpow_nonneg hNnon _
  rw [hpow] at hsquare
  linarith

lemma one_le_log_four : (1 : ℝ) ≤ Real.log 4 := by
  have h : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [h]
  linarith [Real.log_two_gt_d9]

lemma abs_log_log_floor_sub_le_one {z : ℝ} (hzpos : 0 < z) (hz : 4 ≤ Real.log z) :
    |Real.log (Real.log (⌊z⌋₊ : ℝ)) - Real.log (Real.log z)| ≤ 1 := by
  have hz4 : (4 : ℝ) ≤ z := by
    have h := Real.exp_le_exp.mpr hz
    have he4 : (4 : ℝ) ≤ Real.exp 4 := by
      have he3 : (4 : ℝ) ≤ Real.exp 3 := by
        have hh := Real.add_one_le_exp (3 : ℝ)
        norm_num at hh
        exact hh
      have he34 : Real.exp 3 ≤ Real.exp 4 := Real.exp_le_exp.mpr (by norm_num)
      linarith
    have h' : Real.exp 4 ≤ z := by simpa [Real.exp_log hzpos] using h
    linarith
  have hfloornat : 4 ≤ ⌊z⌋₊ := Nat.le_floor hz4
  have hfloorpos : (0 : ℝ) < ⌊z⌋₊ := by exact_mod_cast (show 0 < ⌊z⌋₊ by omega)
  have hlogzpos : 0 < Real.log z := by linarith
  have hlogfloorpos : 0 < Real.log (⌊z⌋₊ : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < ⌊z⌋₊ by omega))
  have hup : Real.log (⌊z⌋₊ : ℝ) ≤ Real.log z :=
    Real.log_le_log hfloorpos (Nat.floor_le hzpos.le)
  have hlow : Real.log z - Real.log 2 ≤ Real.log (⌊z⌋₊ : ℝ) := by
    have hh : z / 2 ≤ (⌊z⌋₊ : ℝ) := by
      have h := Nat.lt_floor_add_one z
      have hf : (1 : ℝ) ≤ ⌊z⌋₊ := by exact_mod_cast (show 1 ≤ ⌊z⌋₊ by omega)
      linarith
    have h := Real.log_le_log (by positivity : 0 < z / 2) hh
    rwa [Real.log_div hzpos.ne' (by norm_num)] at h
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hhalf : Real.log z / 2 ≤ Real.log (⌊z⌋₊ : ℝ) := by linarith
  have hlowlog : Real.log (Real.log z) - 1 ≤ Real.log (Real.log (⌊z⌋₊ : ℝ)) := by
    have h := Real.log_le_log (by positivity : 0 < Real.log z / 2) hhalf
    rw [Real.log_div hlogzpos.ne' (by norm_num)] at h
    linarith
  have huplog : Real.log (Real.log (⌊z⌋₊ : ℝ)) ≤ Real.log (Real.log z) :=
    Real.log_le_log hlogfloorpos hup
  rw [abs_le]
  constructor <;> linarith

lemma exists_kappa_parameters (ϵ τ : ℝ) (hϵ : 0 < ϵ) (hτ : 0 < τ) :
    ∃ κ K : ℝ, 0 < κ ∧ κ < ϵ / 20 ∧ 2 ≤ K ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → ∀ H : ℕ, (N : ℝ) ^ ϵ ≤ H →
        K ≤ MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum (MobiusHeisenberg.ShortInterval.prime_set ϵ κ N) ∧ MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum (MobiusHeisenberg.ShortInterval.prime_set ϵ κ N) ≤ K + 20 ∧
          ∀ a : ℕ,
            (∑ n ∈ Ioc a (a + H), |(μ n : ℝ) - MobiusHeisenberg.ShortInterval.Weight.convolution_weight (MobiusHeisenberg.ShortInterval.prime_set ϵ κ N) n|) ≤ τ * H / 4 := by
  let K : ℝ := 2 + 8 / τ + 2048 / τ ^ 2
  let κ : ℝ := (ϵ / 40) * Real.exp (-(K + 10))
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hκ : 0 < κ := by
    dsimp [κ]
    positivity
  have hκeps : κ < ϵ / 20 := by
    have he : Real.exp (-(K + 10)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hm := mul_lt_mul_of_pos_left he (show 0 < ϵ / 40 by positivity)
    dsimp [κ]
    nlinarith
  have ht : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ κ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ N : ℕ in Filter.atTop, Real.exp 7 + 2 ≤ (N : ℝ) ^ κ :=
    ht.eventually (Filter.eventually_ge_atTop _)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev
  have hK2 : 2 ≤ K := by
    dsimp [K]
    have h₁ : (0 : ℝ) ≤ 8 / τ := by positivity
    have h₂ : (0 : ℝ) ≤ 2048 / τ ^ 2 := by positivity
    linarith
  refine ⟨κ, K, hκ, hκeps, hK2, max 2 N₁, ?_⟩
  intro N hN H hH
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : N₁ ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNnon : (0 : ℝ) ≤ N := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos hNpos
  let y : ℝ := (N : ℝ) ^ κ
  let w : ℝ := (N : ℝ) ^ (ϵ / 10)
  have hy : Real.exp 7 + 2 ≤ y := hN₁ N hN1
  have hypos : 0 < y := by dsimp [y]; positivity
  have hwpos : 0 < w := by dsimp [w]; positivity
  have hyw : y ≤ w := by
    dsimp [y, w]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hfloor_exp : Real.exp 7 ≤ (⌊y⌋₊ : ℝ) := by
    have h := Nat.lt_floor_add_one y
    linarith
  have hfloor2 : 2 ≤ ⌊y⌋₊ := by
    have he : (2 : ℝ) ≤ Real.exp 7 := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have he12 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
      have he27 : Real.exp 2 ≤ Real.exp 7 := Real.exp_le_exp.mpr (by norm_num)
      linarith
    exact_mod_cast (show (2 : ℝ) ≤ (⌊y⌋₊ : ℝ) by linarith)
  have hfloorpos : (0 : ℝ) < ⌊y⌋₊ := by exact_mod_cast (show 0 < ⌊y⌋₊ by omega)
  have hlogfloor : 7 ≤ Real.log (⌊y⌋₊ : ℝ) :=
    (Real.le_log_iff_exp_le hfloorpos).mpr hfloor_exp
  have herr : (7 : ℝ) / Real.log (⌊y⌋₊ : ℝ) ≤ 1 := by
    rw [div_le_one (Real.log_pos (by exact_mod_cast (show 1 < ⌊y⌋₊ by omega)))]
    linarith
  have hfloorle : ⌊y⌋₊ ≤ ⌊w⌋₊ := Nat.floor_le_floor hyw
  have hY : MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum (MobiusHeisenberg.ShortInterval.prime_set ϵ κ N) = MobiusHeisenberg.ShortInterval.Mertens.s ⌊y⌋₊ ⌊w⌋₊ :=
    MobiusHeisenberg.ShortInterval.Weight.y0_primes_between y w
  have hM := MobiusHeisenberg.ShortInterval.Mertens.abs_s_sub_le hfloor2 hfloorle
  have hlogw : Real.log w = (ϵ / 10) * Real.log N := by
    dsimp [w]
    exact Real.log_rpow (by linarith) _
  have hlogy : Real.log y = κ * Real.log N := by
    dsimp [y]
    exact Real.log_rpow (by linarith) _
  have hly : 0 < Real.log y := by rw [hlogy]; positivity
  have hlw : 0 < Real.log w := by rw [hlogw]; positivity
  have hlogratio : Real.log (Real.log w) - Real.log (Real.log y) =
      Real.log ((ϵ / 10) / κ) := by
    calc
      Real.log (Real.log w) - Real.log (Real.log y) = Real.log (Real.log w / Real.log y) :=
        (Real.log_div hlw.ne' hly.ne').symm
      _ = Real.log ((ϵ / 10) / κ) := by
        rw [hlogw, hlogy]
        congr 1
        field_simp
  have hratio : (ϵ / 10) / κ = 4 * Real.exp (K + 10) := by
    dsimp [κ]
    rw [Real.exp_neg]
    field_simp
    ring
  have hlogfour : Real.log ((ϵ / 10) / κ) = K + 10 + Real.log 4 := by
    rw [hratio, Real.log_mul (by norm_num) (Real.exp_pos (K + 10)).ne', Real.log_exp]
    ring
  have hy7 : 7 ≤ Real.log y := (Real.le_log_iff_exp_le hypos).mpr (by linarith)
  have hw7 : 7 ≤ Real.log w := hy7.trans (Real.log_le_log hypos hyw)
  have hay := abs_log_log_floor_sub_le_one hypos (by linarith : 4 ≤ Real.log y)
  have haw := abs_log_log_floor_sub_le_one hwpos (by linarith : 4 ≤ Real.log w)
  have hdiff : |(Real.log (Real.log (⌊w⌋₊ : ℝ)) - Real.log (Real.log (⌊y⌋₊ : ℝ))) -
      Real.log ((ϵ / 10) / κ)| ≤ 2 := by
    rw [hlogfour]
    have h₁ := (abs_le.mp hay).1
    have h₂ := (abs_le.mp hay).2
    have h₃ := (abs_le.mp haw).1
    have h₄ := (abs_le.mp haw).2
    rw [abs_le]
    constructor <;> linarith
  have hM1 : |MobiusHeisenberg.ShortInterval.Mertens.s ⌊y⌋₊ ⌊w⌋₊ - Real.log ((ϵ / 10) / κ)| ≤ 3 := by
    calc
      |MobiusHeisenberg.ShortInterval.Mertens.s ⌊y⌋₊ ⌊w⌋₊ - Real.log ((ϵ / 10) / κ)|
          = |(MobiusHeisenberg.ShortInterval.Mertens.s ⌊y⌋₊ ⌊w⌋₊ -
              (Real.log (Real.log (⌊w⌋₊ : ℝ)) - Real.log (Real.log (⌊y⌋₊ : ℝ)))) +
            ((Real.log (Real.log (⌊w⌋₊ : ℝ)) - Real.log (Real.log (⌊y⌋₊ : ℝ))) -
              Real.log ((ϵ / 10) / κ))| := by congr 1; ring
      _ ≤ |MobiusHeisenberg.ShortInterval.Mertens.s ⌊y⌋₊ ⌊w⌋₊ -
            (Real.log (Real.log (⌊w⌋₊ : ℝ)) - Real.log (Real.log (⌊y⌋₊ : ℝ)))| +
          |(Real.log (Real.log (⌊w⌋₊ : ℝ)) - Real.log (Real.log (⌊y⌋₊ : ℝ))) -
            Real.log ((ϵ / 10) / κ)| := abs_add_le _ _
      _ ≤ 1 + 2 := add_le_add (hM.trans herr) hdiff
      _ = 3 := by norm_num
  have hYlo : K ≤ MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum (MobiusHeisenberg.ShortInterval.prime_set ϵ κ N) := by
    rw [hY]
    have h := (abs_le.mp hM1).1
    rw [hlogfour] at h
    linarith [one_le_log_four]
  have hYhi : MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum (MobiusHeisenberg.ShortInterval.prime_set ϵ κ N) ≤ K + 20 := by
    rw [hY]
    have h := (abs_le.mp hM1).2
    rw [hlogfour] at h
    have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have hHpos : 0 < H := by
    have hp : 0 < (N : ℝ) ^ ϵ := Real.rpow_pos_of_pos (by linarith) _
    exact_mod_cast (show 0 < H by exact_mod_cast (hp.trans_le hH))
  have hP : ∀ p ∈ MobiusHeisenberg.ShortInterval.prime_set ϵ κ N, p.Prime := fun p hp => prime_set_prime hp
  have hb := prime_set_ratio_bounds hϵ hκ (by omega : 1 ≤ N) hH
  refine ⟨hYlo, hYhi, ?_⟩
  intro a
  exact sum_error_quarter_of_large_y0 hP a H hHpos τ hτ hYlo hb.1 hb.2

end MobiusHeisenberg.ShortInterval.TuranKubilius
