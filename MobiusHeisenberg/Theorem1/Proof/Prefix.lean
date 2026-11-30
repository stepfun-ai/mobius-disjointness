import Mathlib

open Finset Filter
open scoped Topology

namespace MobiusHeisenberg.Heisenberg.Skew.Assembly

def prefix_sum {E : Type*} [AddCommMonoid E] (b : ℕ → E) (n : ℕ) : E :=
  ∑ m ∈ Icc 1 n, b m

def dyadic_block {E : Type*} [AddCommMonoid E] (b : ℕ → E) (n : ℕ) : E :=
  ∑ m ∈ Ioc n (2 * n), b m

def half_iter (n j : ℕ) : ℕ := n / 2 ^ j

lemma prefix_sum_step {E : Type*} [SeminormedAddCommGroup E] (b : ℕ → E)
    (hb : ∀ m, ‖b m‖ ≤ 1) (n : ℕ) :
    prefix_sum b n = prefix_sum b (n / 2) + dyadic_block b (n / 2) +
      (if 2 * (n / 2) < n then b n else 0) := by
  classical
  let h := n / 2
  have hpart : Icc 1 n = Icc 1 h ∪ Ioc h n := by
    apply Finset.ext
    intro m
    simp only [mem_union, mem_Icc, mem_Ioc]
    dsimp [h]
    omega
  have hdisj : Disjoint (Icc 1 h) (Ioc h n) := by
    apply Finset.disjoint_left.mpr
    intro m hm1 hm2
    simp only [mem_Icc, mem_Ioc] at hm1 hm2
    omega
  have hsum := Finset.sum_union hdisj (f := b)
  rw [← hpart] at hsum
  change ∑ m ∈ Icc 1 n, b m = ∑ m ∈ Icc 1 h, b m + ∑ m ∈ Ioc h n, b m at hsum
  by_cases he : n = 2 * h
  · rw [he] at hsum ⊢
    dsimp only [prefix_sum, dyadic_block]
    rw [Nat.mul_div_cancel_left h (by decide : 0 < 2)]
    simpa only [show ¬2 * h < 2 * h by omega, ite_false, add_zero] using hsum
  · have ho : n = 2 * h + 1 := by dsimp [h] at *; omega
    rw [ho] at hsum ⊢
    have hdiv : (2 * h + 1) / 2 = h := by omega
    dsimp only [prefix_sum, dyadic_block]
    rw [hdiv]
    have hins : Ioc h (2 * h + 1) = insert (2 * h + 1) (Ioc h (2 * h)) := by
      simpa only [Order.succ_eq_add_one] using
        (Finset.insert_Ioc_right_eq_Ioc_succ (a := h) (b := 2 * h) (by omega)).symm
    have hnot : (2 * h + 1) ∉ Ioc h (2 * h) := by simp
    rw [hins, Finset.sum_insert hnot] at hsum
    rw [hsum]
    simp only [show 2 * h < 2 * h + 1 by omega, ite_true]
    abel

lemma prefix_sum_norm_step {E : Type*} [SeminormedAddCommGroup E] (b : ℕ → E)
    (hb : ∀ m, ‖b m‖ ≤ 1) (n : ℕ) :
    ‖prefix_sum b n‖ ≤ ‖prefix_sum b (n / 2)‖ + ‖dyadic_block b (n / 2)‖ + 1 := by
  rw [prefix_sum_step b hb n]
  by_cases h : 2 * (n / 2) < n
  · rw [ite_eq_left h]
    calc
      ‖prefix_sum b (n / 2) + dyadic_block b (n / 2) + b n‖ ≤
          ‖prefix_sum b (n / 2) + dyadic_block b (n / 2)‖ + ‖b n‖ := norm_add_le _ _
      _ ≤ (‖prefix_sum b (n / 2)‖ + ‖dyadic_block b (n / 2)‖) + 1 :=
        add_le_add (norm_add_le _ _) (hb n)
  · rw [ite_eq_right h, add_zero]
    have hh := norm_add_le (prefix_sum b (n / 2)) (dyadic_block b (n / 2))
    linarith

lemma prefix_sum_norm_le_of_depth {E : Type*} [SeminormedAddCommGroup E] (b : ℕ → E)
    (hb : ∀ m, ‖b m‖ ≤ 1) (n j : ℕ) :
    ‖prefix_sum b n‖ ≤ ‖prefix_sum b (half_iter n j)‖ +
      (∑ i ∈ range j, ‖dyadic_block b (half_iter n (i + 1))‖) + (j : ℝ) := by
  induction j generalizing n with
  | zero => simp [half_iter, prefix_sum, dyadic_block]
  | succ j ih =>
    have hs := prefix_sum_norm_step b hb n
    have hi := ih (n / 2)
    have hrec : half_iter (n / 2) j = half_iter n (j + 1) := by
      simp [half_iter, Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm]
    have hblocks : (∑ i ∈ range j, ‖dyadic_block b (half_iter (n / 2) (i + 1))‖) =
        ∑ i ∈ range j, ‖dyadic_block b (half_iter n (i + 2))‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      congr 2
      simp [half_iter, Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm]
    rw [hrec, hblocks] at hi
    have hb0 : half_iter n 1 = n / 2 := by simp [half_iter]
    rw [← hb0] at hs
    rw [← hb0] at hi
    rw [Finset.sum_range_succ']
    push_cast
    linarith

lemma prefix_sum_norm_initial {E : Type*} [SeminormedAddCommGroup E] (b : ℕ → E)
    (hb : ∀ m, ‖b m‖ ≤ 1) (n j : ℕ) :
    ‖prefix_sum b (half_iter n j)‖ ≤ (half_iter n j : ℕ) := by
  calc
    ‖prefix_sum b (half_iter n j)‖ ≤ ∑ m ∈ Icc 1 (half_iter n j), ‖b m‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Icc 1 (half_iter n j), (1 : ℝ) := Finset.sum_le_sum fun m _ => hb m
    _ = (half_iter n j : ℕ) := by simp

lemma exists_prefix_bound_of_dyadic {ι : Type*} (b : ι → ℕ → ℂ)
    (hb : ∀ i m, ‖b i m‖ ≤ 1)
    (hdyad : ∀ δ > 0, ∃ N₀ : ℕ, ∀ i, ∀ N ≥ N₀,
      ‖(1 / (N : ℂ)) * dyadic_block (b i) N‖ ≤ δ) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ i, ∀ N ≥ N₀, 1 ≤ N →
      ‖(1 / (N : ℂ)) * prefix_sum (b i) N‖ ≤ ε := by
  intro ε hε
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, ?_⟩
    intro j N hN hN1
    have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hp : ‖prefix_sum (b j) N‖ ≤ (N : ℝ) := by
      simpa [half_iter] using prefix_sum_norm_initial (b j) (hb j) N 0
    calc
      ‖(1 / (N : ℂ)) * prefix_sum (b j) N‖ =
          (1 / (N : ℝ)) * ‖prefix_sum (b j) N‖ := by
        rw [norm_mul, norm_div, norm_one, norm_natCast]
      _ ≤ (1 / (N : ℝ)) * N := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = 1 := by field_simp
      _ ≤ ε := hε1
  · have hεlt : ε < 1 := lt_of_not_ge hε1
    obtain ⟨p, _, hpnext⟩ := exists_nat_pow_near (x := 4 / ε)
      (show (1 : ℝ) ≤ 4 / ε from (le_div_iff₀ hε).mpr (by linarith)) (by norm_num : (1 : ℝ) < 2)
    let t : ℕ := p + 1
    have hpow : (4 / ε : ℝ) < (2 : ℝ) ^ t := by
      simpa [t, pow_succ] using hpnext
    let δ : ℝ := ε / (2 * ((t : ℝ) + 1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨Nδ, hNδ⟩ := hdyad δ hδ
    have hconds : ∀ᶠ n : ℕ in atTop, ∀ i ∈ range t,
        2 ^ (i + 1) ≤ n ∧ Nδ * 2 ^ (i + 1) ≤ n := by
      rw [Filter.eventually_all_finset]
      intro i hi
      filter_upwards [eventually_ge_atTop (2 ^ (i + 1)),
        eventually_ge_atTop (Nδ * 2 ^ (i + 1))] with n hn hnδ
      exact ⟨hn, hnδ⟩
    have hblocks : ∀ᶠ n : ℕ in atTop, ∀ j, ∀ i ∈ range t,
        1 ≤ half_iter n (i + 1) ∧ Nδ ≤ half_iter n (i + 1) ∧
          ‖dyadic_block (b j) (half_iter n (i + 1))‖ ≤ δ * (n : ℝ) := by
      filter_upwards [hconds, eventually_ge_atTop 1] with n hcond hn1
      intro j i hi
      obtain ⟨hn, hnδ⟩ := hcond i hi
      have hmpos : 0 < half_iter n (i + 1) := by
        rw [half_iter]
        exact Nat.div_pos hn (by positivity)
      have hmN : Nδ ≤ half_iter n (i + 1) := by
        rw [half_iter]
        exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa [mul_comm] using hnδ)
      have hmr : (0 : ℝ) < (half_iter n (i + 1) : ℕ) := by exact_mod_cast hmpos
      have hbd := hNδ j (half_iter n (i + 1)) hmN
      rw [norm_mul, norm_div, norm_one, norm_natCast] at hbd
      have hscaled : (1 / (half_iter n (i + 1) : ℕ)) *
          ‖dyadic_block (b j) (half_iter n (i + 1))‖ ≤ δ := by
        simpa only [one_div] using hbd
      have hblock : ‖dyadic_block (b j) (half_iter n (i + 1))‖ ≤
          δ * (half_iter n (i + 1) : ℕ) := by
        have hscaled' : ‖dyadic_block (b j) (half_iter n (i + 1))‖ /
            (half_iter n (i + 1) : ℕ) ≤ δ := by
          simpa [div_eq_mul_inv, one_div, mul_comm] using hscaled
        have hh := (div_le_iff₀ hmr).mp hscaled'
        simpa [mul_comm] using hh
      have hmle : (half_iter n (i + 1) : ℕ) ≤ n := Nat.div_le_self n _
      refine ⟨hmpos, hmN, ?_⟩
      exact hblock.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hmle) hδ.le)
    have hend : ∀ᶠ n : ℕ in atTop, (t : ℝ) ≤ ε / 4 * (n : ℝ) := by
      have hh := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (4 * (t : ℝ) / ε)
      filter_upwards [hh] with n hn
      have hn' : 4 * (t : ℝ) ≤ (n : ℝ) * ε := by
        have hh' := (div_le_iff₀ hε).mp hn
        nlinarith
      nlinarith
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hblocks.and (hend.and (eventually_ge_atTop 1)))
    refine ⟨N₀, ?_⟩
    intro j n hn hn1
    obtain ⟨hbl, hendn, hn1'⟩ := hN₀ n hn
    have hNr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hinitPow : 1 / (2 : ℝ) ^ t ≤ ε / 4 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
      have hh := (div_lt_iff₀ hε).mp hpow
      nlinarith
    have hh : (half_iter n t : ℕ) ≤ ε / 4 * (n : ℝ) := by
      have hc : (half_iter n t : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ t := by
        dsimp [half_iter]
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using Nat.cast_div_le (m := n) (n := 2 ^ t)
      calc
        (half_iter n t : ℕ) ≤ (n : ℝ) / (2 : ℝ) ^ t := hc
        _ ≤ (n : ℝ) * (ε / 4) := by
          have hp' : ((2 : ℝ) ^ t)⁻¹ ≤ ε / 4 := by simpa only [one_div] using hinitPow
          exact mul_le_mul_of_nonneg_left hp' (by positivity)
        _ = ε / 4 * (n : ℝ) := by ring
    have hsum : (∑ i ∈ range t, ‖dyadic_block (b j) (half_iter n (i + 1))‖) ≤
        (ε / 2) * (n : ℝ) := by
      calc
        (∑ i ∈ range t, ‖dyadic_block (b j) (half_iter n (i + 1))‖) ≤
            ∑ _i ∈ range t, δ * (n : ℝ) := by
          apply Finset.sum_le_sum
          intro i hi
          exact (hbl j i hi).2.2
        _ = (t : ℝ) * (δ * (n : ℝ)) := by simp
        _ ≤ (ε / 2) * (n : ℝ) := by
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc
            (t : ℝ) * δ = ((t : ℝ) * ε) / (2 * ((t : ℝ) + 1)) := by
              dsimp [δ]
              ring
            _ ≤ (((t : ℝ) + 1) * ε) / (2 * ((t : ℝ) + 1)) := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              nlinarith
            _ = ε / 2 := by field_simp
    have hmain := prefix_sum_norm_le_of_depth (b j) (hb j) n t
    have hinit := prefix_sum_norm_initial (b j) (hb j) n t
    have hraw : ‖prefix_sum (b j) n‖ ≤ ε * (n : ℝ) := by
      have hendn' : (t : ℝ) ≤ ε / 4 * (n : ℝ) := hendn
      nlinarith [hmain, hinit]
    calc
      ‖(1 / (n : ℂ)) * prefix_sum (b j) n‖ =
          (1 / (n : ℝ)) * ‖prefix_sum (b j) n‖ := by
        rw [norm_mul, norm_div, norm_one, norm_natCast]
      _ ≤ (1 / (n : ℝ)) * (ε * n) :=
        mul_le_mul_of_nonneg_left hraw (by positivity)
      _ = ε := by field_simp

end MobiusHeisenberg.Heisenberg.Skew.Assembly
