import MobiusHeisenberg.External.KMT
import Mathlib
import MobiusHeisenberg.Defs
import MobiusHeisenberg.Theta.Eq5
import MobiusHeisenberg.Eq12.Window

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace MobiusHeisenberg.ModelComparison

lemma unit_res_card (r : ℕ) : (MobiusHeisenberg.Literature.KMT.reduced_residues r).card = Nat.totient r := by
  simp [MobiusHeisenberg.Literature.KMT.reduced_residues, Nat.totient_eq_card_coprime, Nat.Coprime, Nat.gcd_comm]

lemma unit_res_mem {r b : ℕ} : b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues r ↔ b < r ∧ Nat.Coprime b r := by
  simp [MobiusHeisenberg.Literature.KMT.reduced_residues]

lemma sum_gcd_range (q : ℕ) (hq : 0 < q) (F : ℕ → ℝ) :
    (∑ a ∈ range q, F (Nat.gcd a q)) =
      ∑ d ∈ q.divisors, ∑ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues (q / d), F d := by
  classical
  let D : Finset ℕ := q.divisors
  have hmaps : ∀ a ∈ range q, Nat.gcd a q ∈ D := by
    intro a ha
    have har : a < q := Finset.mem_range.mp ha
    simp only [D, Nat.mem_divisors]
    exact ⟨Nat.gcd_dvd_right a q, ne_of_gt hq⟩
  have h := Finset.sum_fiberwise_of_maps_to hmaps (fun a => F (Nat.gcd a q))
  change (∑ d ∈ D, ∑ a ∈ (range q).filter (fun a => Nat.gcd a q = d),
      F (Nat.gcd a q)) = _ at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [D, Nat.mem_divisors] at hd
  obtain ⟨hddiv, hdne⟩ := hd
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hddiv hq
  apply Finset.sum_bij (fun a _ => a / d)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    have hgd : Nat.gcd a q = d := ha.2
    rw [unit_res_mem]
    have hc := Nat.coprime_div_gcd_div_gcd (m := a) (n := q)
      (by rw [hgd]; exact hdpos)
    rw [hgd] at hc
    constructor
    · rw [Nat.div_lt_iff_lt_mul hdpos]
      simpa [Nat.div_mul_cancel hddiv] using ha.1
    · exact hc
  · intro a₁ ha₁ a₂ ha₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
    have hd₁ : d ∣ a₁ := by rw [← ha₁.2]; exact Nat.gcd_dvd_left a₁ q
    have hd₂ : d ∣ a₂ := by rw [← ha₂.2]; exact Nat.gcd_dvd_left a₂ q
    have ha₁' := Nat.div_mul_cancel hd₁
    have ha₂' := Nat.div_mul_cancel hd₂
    rw [← ha₁', ← ha₂', heq]
  · intro b hb
    rw [unit_res_mem] at hb
    refine ⟨d * b, ?_, Nat.mul_div_right b hdpos⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · have hqr : q = d * (q / d) := by rw [Nat.mul_comm, Nat.div_mul_cancel hddiv]
      rw [hqr]
      exact Nat.mul_lt_mul_of_pos_left hb.1 hdpos
    · have hqr : q = d * (q / d) := by rw [Nat.mul_comm, Nat.div_mul_cancel hddiv]
      rw [hqr, Nat.gcd_mul_left, hb.2.gcd_eq_one, Nat.mul_one]
  · intro a ha
    simp only [Finset.mem_filter] at ha
    rw [ha.2]

lemma sum_range_by_gcd (q : ℕ) (hq : 0 < q) (G : ℕ → ℝ) :
    (∑ a ∈ range q, G a) =
      ∑ d ∈ q.divisors, ∑ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues (q / d), G (d * b) := by
  classical
  let D : Finset ℕ := q.divisors
  have hmaps : ∀ a ∈ range q, Nat.gcd a q ∈ D := by
    intro a ha
    simp only [D, Nat.mem_divisors]
    exact ⟨Nat.gcd_dvd_right a q, ne_of_gt hq⟩
  have h := Finset.sum_fiberwise_of_maps_to hmaps G
  change (∑ d ∈ D, ∑ a ∈ (range q).filter (fun a => Nat.gcd a q = d), G a) = _ at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [D, Nat.mem_divisors] at hd
  obtain ⟨hddiv, hdne⟩ := hd
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hddiv hq
  apply Finset.sum_bij (fun a _ => a / d)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    have hgd : Nat.gcd a q = d := ha.2
    rw [unit_res_mem]
    have hc := Nat.coprime_div_gcd_div_gcd (m := a) (n := q)
      (by rw [hgd]; exact hdpos)
    rw [hgd] at hc
    constructor
    · rw [Nat.div_lt_iff_lt_mul hdpos]
      simpa [Nat.div_mul_cancel hddiv] using ha.1
    · exact hc
  · intro a₁ ha₁ a₂ ha₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
    have hd₁ : d ∣ a₁ := by rw [← ha₁.2]; exact Nat.gcd_dvd_left a₁ q
    have hd₂ : d ∣ a₂ := by rw [← ha₂.2]; exact Nat.gcd_dvd_left a₂ q
    have ha₁' := Nat.div_mul_cancel hd₁
    have ha₂' := Nat.div_mul_cancel hd₂
    rw [← ha₁', ← ha₂', heq]
  · intro b hb
    rw [unit_res_mem] at hb
    refine ⟨d * b, ?_, Nat.mul_div_right b hdpos⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · have hqr : q = d * (q / d) := by rw [Nat.mul_comm, Nat.div_mul_cancel hddiv]
      rw [hqr]
      exact Nat.mul_lt_mul_of_pos_left hb.1 hdpos
    · have hqr : q = d * (q / d) := by rw [Nat.mul_comm, Nat.div_mul_cancel hddiv]
      rw [hqr, Nat.gcd_mul_left, hb.2.gcd_eq_one, Nat.mul_one]
  · intro a ha
    simp only [Finset.mem_filter] at ha
    have hda : d ∣ a := by rw [← ha.2]; exact Nat.gcd_dvd_left a q
    exact congrArg G (Nat.mul_div_cancel' hda).symm

lemma sum_divisors_totient_div (q : ℕ) :
    (∑ d ∈ q.divisors, Nat.totient (q / d)) = q := by
  rw [Nat.sum_div_divisors, Nat.sum_totient]

end MobiusHeisenberg.ModelComparison
