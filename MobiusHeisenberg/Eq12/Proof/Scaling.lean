import MobiusHeisenberg.External.KMT
import Mathlib
import MobiusHeisenberg.Defs
import MobiusHeisenberg.Theta.Eq5
import MobiusHeisenberg.Eq12.Window

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace MobiusHeisenberg.ModelComparison

lemma nat_floor_mul_bounds {d : ℕ} (hd : 0 < d) {y : ℝ} (hy : 0 ≤ y) :
    d * ⌊y / (d : ℝ)⌋₊ ≤ y ∧ y < d * (⌊y / (d : ℝ)⌋₊ + 1) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h₁ := Nat.floor_le (div_nonneg hy hdR.le)
  have h₂ := Nat.lt_floor_add_one (y / (d : ℝ))
  constructor
  · exact_mod_cast (show d * ⌊y / (d : ℝ)⌋₊ ≤ y by
      simpa [mul_comm] using (le_div_iff₀ hdR).mp h₁)
  · have h₂' : y < (⌊y / (d : ℝ)⌋₊ + 1) * d := (div_lt_iff₀ hdR).mp h₂
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm] using h₂'

lemma nat_floor_lt_mul_iff {d m : ℕ} (hd : 0 < d) {y : ℝ} (hy : 0 ≤ y) :
    ⌊y⌋₊ < d * m ↔ ⌊y / (d : ℝ)⌋₊ < m := by
  obtain ⟨hlo, hhi⟩ := nat_floor_mul_bounds hd hy
  constructor
  · intro hm
    by_contra hnot
    have hmq : m ≤ ⌊y / (d : ℝ)⌋₊ := Nat.le_of_not_gt hnot
    have hdy : (d * m : ℝ) ≤ y := by
      have hn : d * m ≤ d * ⌊y / (d : ℝ)⌋₊ := Nat.mul_le_mul_left d hmq
      exact (by exact_mod_cast hn : (d * m : ℝ) ≤ d * ⌊y / (d : ℝ)⌋₊).trans hlo
    have hnle : d * m ≤ ⌊y⌋₊ :=
      Nat.le_floor (by simpa [Nat.cast_mul] using hdy)
    have hle : (d * m : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast hnle
    have hmR : (⌊y⌋₊ : ℝ) < (d * m : ℝ) := by exact_mod_cast hm
    exact (not_le_of_gt hmR) hle
  · intro hm
    have hm' : ⌊y / (d : ℝ)⌋₊ + 1 ≤ m := hm
    have hmul : (d : ℝ) * (⌊y / (d : ℝ)⌋₊ + 1) ≤ d * m := by
      exact_mod_cast Nat.mul_le_mul_left d hm'
    have hlt : (⌊y⌋₊ : ℝ) < (d * m : ℝ) :=
      (Nat.floor_le hy).trans_lt (hhi.trans_le hmul)
    exact_mod_cast hlt

lemma nat_mul_le_floor_iff {d m : ℕ} (hd : 0 < d) {y : ℝ} (hy : 0 ≤ y) :
    d * m ≤ ⌊y⌋₊ ↔ m ≤ ⌊y / (d : ℝ)⌋₊ := by
  constructor
  · intro hm
    by_contra hnot
    have hqm : ⌊y / (d : ℝ)⌋₊ < m := Nat.lt_of_not_ge hnot
    have hfy : ⌊y⌋₊ < d * m := (nat_floor_lt_mul_iff hd hy).mpr hqm
    exact (not_le_of_gt hfy) hm
  · intro hm
    have hn : d * m ≤ d * ⌊y / (d : ℝ)⌋₊ := Nat.mul_le_mul_left d hm
    have hdy : (d * m : ℝ) ≤ y :=
      (by exact_mod_cast hn : (d * m : ℝ) ≤ d * ⌊y / (d : ℝ)⌋₊).trans
        (nat_floor_mul_bounds hd hy).1
    exact Nat.le_floor (by simpa [Nat.cast_mul] using hdy)

lemma win_sum_scale {d r b : ℕ} (hd : 0 < d) (hb : b < r) (f : ℕ → ℝ)
    {x H : ℝ} (hx : 0 ≤ x) (hH : 0 ≤ H) :
    MobiusHeisenberg.Literature.KMT.window_residue_sum f (d * r) (d * b) x H =
      MobiusHeisenberg.Literature.KMT.window_residue_sum (fun m => f (d * m)) r b (x / d) (H / d) := by
  classical
  unfold MobiusHeisenberg.Literature.KMT.window_residue_sum
  rw [show x / (d : ℝ) + H / d = (x + H) / d by ring]
  simp only [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun m _ => d * m)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm ⊢
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply (nat_floor_lt_mul_iff hd hx).mpr
      exact hm.1.1
    · apply (nat_mul_le_floor_iff hd (by linarith : 0 ≤ x + H)).mpr
      exact hm.1.2
    · rw [Nat.mul_mod_mul_left, hm.2]
  · intro m₁ hm₁ m₂ hm₂ heq
    exact Nat.eq_of_mul_eq_mul_left hd heq
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
    have hdn : d ∣ n := by
      apply (Nat.dvd_mod_iff (dvd_mul_right d r)).mp
      rw [hn.2]
      exact dvd_mul_right d b
    have hn' : n = d * (n / d) := by
      rw [Nat.mul_comm, Nat.div_mul_cancel hdn]
    refine ⟨n / d, ?_, hn'.symm⟩
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply (nat_floor_lt_mul_iff hd hx).mp
      calc
        ⌊x⌋₊ < n := hn.1.1
        _ = d * (n / d) := hn'
    · apply (nat_mul_le_floor_iff hd (by linarith : 0 ≤ x + H)).mp
      calc
        d * (n / d) = n := hn'.symm
        _ ≤ ⌊x + H⌋₊ := hn.1.2
    · have hh := hn.2
      rw [hn', Nat.mul_mod_mul_left] at hh
      exact Nat.eq_of_mul_eq_mul_left hd hh
  · intro m hm
    simp only [Finset.mem_filter] at hm
    simp [ ]

lemma win_count_eq_win_sum_one (k a : ℕ) (x h : ℝ) :
    window_count k a x h = MobiusHeisenberg.Literature.KMT.window_residue_sum (fun _ => (1 : ℝ)) k a x h := by
  simp [window_count, MobiusHeisenberg.Literature.KMT.window_residue_sum]

lemma win_count_scale {d r b : ℕ} (hd : 0 < d) (hb : b < r) {x H : ℝ}
    (hx : 0 ≤ x) (hH : 0 ≤ H) :
    (window_count (d * r) (d * b) x H : ℝ) =
      (window_count r b (x / d) (H / d) : ℝ) := by
  rw [win_count_eq_win_sum_one, win_count_eq_win_sum_one, win_sum_scale hd hb _ hx hH]

end MobiusHeisenberg.ModelComparison
