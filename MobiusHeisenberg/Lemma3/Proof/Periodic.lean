import MobiusHeisenberg.Defs
import MobiusHeisenberg.External
import Mathlib
import MobiusHeisenberg.External.GreenTao
import MobiusHeisenberg.Eq12.Proof
import MobiusHeisenberg.Theorem1.Proof
import MobiusHeisenberg.Theta.Eq5

open Finset

open scoped ArithmeticFunction.Moebius

namespace MobiusHeisenberg.Nilsequence.GrowthComparison

open MobiusHeisenberg.Literature.GreenTao

lemma periodic_eq_of_mod_eq {θ : ℕ → ℝ} {l a b : ℕ}
    (hθ : ∀ n, θ (n + l) = θ n) (hab : a ≡ b [MOD l]) : θ a = θ b := by
  have hp : Function.Periodic θ l := hθ
  rcases le_total a b with hab' | hba
  · have hd := (Nat.modEq_iff_dvd' hab').mp hab
    obtain ⟨k, hk⟩ := hd
    have hb : b = a + l * k := by omega
    have h := hp.nat_mul k a
    rw [hb]
    simpa [Nat.mul_comm] using h.symm
  · have hd := (Nat.modEq_iff_dvd' hba).mp hab.symm
    obtain ⟨k, hk⟩ := hd
    have ha : a = b + l * k := by omega
    have h := hp.nat_mul k b
    rw [ha]
    simpa [Nat.mul_comm] using h

lemma ioc_filter_mod_eq_eq_image {l a A B a₀ : ℕ} (hl : 0 < l)
    (ha₀ : a₀ ∈ (Ioc A B).filter (fun n => n ≡ a [MOD l]))
    (hmin : ∀ n ∈ (Ioc A B).filter (fun n => n ≡ a [MOD l]), a₀ ≤ n) :
    (Ioc A B).filter (fun n => n ≡ a [MOD l]) =
      (range ((B - a₀) / l + 1)).image (fun j => a₀ + l * j) := by
  classical
  have ha₀' := Finset.mem_filter.mp ha₀
  have ha₀ioc := Finset.mem_Ioc.mp ha₀'.1
  have ha₀mod := ha₀'.2
  ext n
  constructor
  · intro hn
    have hn' := Finset.mem_filter.mp hn
    have hnmod := hn'.2
    have hle : a₀ ≤ n := hmin n hn
    have hd : l ∣ n - a₀ := (Nat.modEq_iff_dvd' hle).mp (ha₀mod.trans hnmod.symm)
    let j := (n - a₀) / l
    have hj : l * j = n - a₀ := by
      simpa [j, Nat.mul_comm] using Nat.div_mul_cancel hd
    refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_, ?_⟩
    · rw [Nat.lt_succ_iff]
      apply (Nat.le_div_iff_mul_le hl).mpr
      calc
        j * l = l * j := Nat.mul_comm _ _
        _ = n - a₀ := hj
        _ ≤ B - a₀ := Nat.sub_le_sub_right (Finset.mem_Ioc.mp hn'.1).2 a₀
    · omega
  · intro hn
    rcases Finset.mem_image.mp hn with ⟨j, hj, rfl⟩
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_Ioc.mpr
      constructor
      · omega
      · have hj' : j < (B - a₀) / l + 1 := Finset.mem_range.mp hj
        have hjl : l * j ≤ B - a₀ := by
          simpa [Nat.mul_comm] using
            (Nat.le_div_iff_mul_le hl).mp (Nat.le_sub_one_of_lt hj')
        have ha₀B := ha₀ioc.2
        omega
    · have hz : l * j ≡ (0 : ℕ) [MOD l] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right l j)
      have hz' : a₀ + l * j ≡ a₀ [MOD l] := by
        simp [Nat.add_comm]
      exact hz'.trans ha₀mod

lemma sum_ioc_filter_mod_eq {X : Type*} [AddCommMonoid X] {f : ℕ → X} {l a A B a₀ : ℕ}
    (hl : 0 < l) (ha₀ : a₀ ∈ (Ioc A B).filter (fun n => n ≡ a [MOD l]))
    (hmin : ∀ n ∈ (Ioc A B).filter (fun n => n ≡ a [MOD l]), a₀ ≤ n) :
    (∑ n ∈ (Ioc A B).filter (fun n => n ≡ a [MOD l]), f n) =
      ∑ j ∈ range ((B - a₀) / l + 1), f (a₀ + l * j) := by
  classical
  rw [ioc_filter_mod_eq_eq_image hl ha₀ hmin, Finset.sum_image]
  intro j hj k hjk heq
  have hl' : 0 < l := hl
  exact Nat.mul_left_cancel hl' (Nat.add_left_cancel heq)

lemma periodic_weight_prop (d m C₀ : ℕ) : periodic_weight_equidistribution d m C₀ := by
  intro X Q D δ L N₀ l a A₀ B₀ o F θ hθ hl hB₀ htot hLip hmean hcard
  classical
  let s := (Ioc A₀ B₀).filter (fun n => n ≡ a [MOD l])
  change δ * (N₀ : ℝ) ≤ (s.card : ℝ) at hcard
  change ‖∑ n ∈ s, (θ n : ℂ) * F (o (n : ℤ))‖ ≤ |θ a| * δ * L * s.card
  by_cases hs : s.Nonempty
  · let a₀ := s.min' hs
    have ha₀ : a₀ ∈ s := Finset.min'_mem s hs
    have hK : 0 < s.card := Finset.card_pos.mpr hs
    have hl' : 0 < l := Nat.lt_of_lt_of_le Nat.zero_lt_one hl
    have hmin : ∀ n ∈ (Ioc A₀ B₀).filter (fun n => n ≡ a [MOD l]), a₀ ≤ n := by
      intro n hn
      change s.min' hs ≤ n
      exact Finset.min'_le _ n hn
    have hcard_eq : s.card = (B₀ - a₀) / l + 1 := by
      change ((Ioc A₀ B₀).filter (fun n => n ≡ a [MOD l])).card = _
      rw [ioc_filter_mod_eq_eq_image hl' ha₀ hmin, Finset.card_image_of_injOn, Finset.card_range]
      intro j hj k hjk heq
      exact Nat.mul_left_cancel hl' (Nat.add_left_cancel heq)
    have hs_eq : s = (range s.card).image (fun j => a₀ + l * j) := by
      calc
        s = (Ioc A₀ B₀).filter (fun n => n ≡ a [MOD l]) := rfl
        _ = (range ((B₀ - a₀) / l + 1)).image (fun j => a₀ + l * j) :=
          ioc_filter_mod_eq_eq_image hl' ha₀ hmin
        _ = (range s.card).image (fun j => a₀ + l * j) := by rw [hcard_eq]
    have hsum : (∑ n ∈ s, F (o (n : ℤ))) =
        ∑ j ∈ range s.card, F (o ((a₀ + l * j : ℕ) : ℤ)) := by
      calc
        (∑ n ∈ s, F (o (n : ℤ))) =
            ∑ n ∈ (Ioc A₀ B₀).filter (fun n => n ≡ a [MOD l]), F (o (n : ℤ)) := rfl
        _ = ∑ j ∈ range ((B₀ - a₀) / l + 1), F (o ((a₀ + l * j : ℕ) : ℤ)) :=
          sum_ioc_filter_mod_eq hl' ha₀ hmin
        _ = ∑ j ∈ range s.card, F (o ((a₀ + l * j : ℕ) : ℤ)) := by rw [hcard_eq]
    have ha₀ioc := (Finset.mem_filter.mp ha₀).1
    have ha₀pos : 1 ≤ a₀ := by have := (Finset.mem_Ioc.mp ha₀ioc).1; omega
    have ha₀mod := (Finset.mem_filter.mp ha₀).2
    have hlast : a₀ + l * (s.card - 1) ≤ N₀ := by
      have him' : a₀ + l * (s.card - 1) ∈
          (range s.card).image (fun j => a₀ + l * j) := by
        exact Finset.mem_image.mpr
          ⟨s.card - 1, Finset.mem_range.mpr (Nat.sub_lt hK Nat.zero_lt_one), rfl⟩
      have him : a₀ + l * (s.card - 1) ∈ s :=
        Eq.mp (congrArg (fun t : Finset ℕ => a₀ + l * (s.card - 1) ∈ t) hs_eq.symm) him'
      exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp him).1).2.trans hB₀
    have hb := htot F L hLip a₀ l s.card ha₀pos hl hK hlast hcard
    rw [hmean, mul_zero, sub_zero, ← hsum] at hb
    have hθsum : (∑ n ∈ s, (θ n : ℂ) * F (o (n : ℤ))) =
        (θ a : ℂ) * ∑ n ∈ s, F (o (n : ℤ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      rw [periodic_eq_of_mod_eq hθ (Finset.mem_filter.mp hn).2]
    rw [hθsum, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      |θ a| * ‖∑ n ∈ s, F (o (n : ℤ))‖ ≤
          |θ a| * (δ * L * s.card) :=
        mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = |θ a| * δ * L * s.card := by ring
  · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [hs0 ]

end MobiusHeisenberg.Nilsequence.GrowthComparison
