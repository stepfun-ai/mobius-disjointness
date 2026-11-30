import Mathlib
import MobiusHeisenberg.Theorem1.ArithCore
import MobiusHeisenberg.Theorem1.Heisenberg
import MobiusHeisenberg.Theorem1.Proof.Averaging

open scoped ArithmeticFunction.Moebius NNReal
open scoped MobiusHeisenberg.Heisenberg.Metric
open Finset

namespace MobiusHeisenberg.Heisenberg.Skew.Assembly

lemma bad_starts_card_le_volume
    (Ψ : MobiusHeisenberg.Heisenberg.Nilmanifold × UnitAddCircle × UnitAddCircle → ℂ)
    (N H : ℕ) (τ R : ℝ)
    (hvol : MeasureTheory.volume {u : ℝ | (N : ℝ) ≤ u ∧ u ≤ 2 * N ∧
      ∃ o ∈ MobiusHeisenberg.Heisenberg.Skew.orbit_nilmanifold_circle_sq,
        τ * H < ‖∑ n ∈ Ioc ⌊u⌋₊ (⌊u⌋₊ + H),
          ((μ n : ℤ) : ℂ) * Ψ (o n)‖} ≤ ENNReal.ofReal R) :
    ((MobiusHeisenberg.Heisenberg.Skew.bad_starts MobiusHeisenberg.Heisenberg.Skew.orbit_nilmanifold_circle_sq Ψ N H τ).card : ℝ) ≤ max R 0 := by
  classical
  let bad := MobiusHeisenberg.Heisenberg.Skew.bad_starts MobiusHeisenberg.Heisenberg.Skew.orbit_nilmanifold_circle_sq Ψ N H τ
  let U : Set ℝ := {u : ℝ | (N : ℝ) ≤ u ∧ u ≤ 2 * N ∧
    ∃ o ∈ MobiusHeisenberg.Heisenberg.Skew.orbit_nilmanifold_circle_sq,
      τ * H < ‖∑ n ∈ Ioc ⌊u⌋₊ (⌊u⌋₊ + H),
        ((μ n : ℤ) : ℂ) * Ψ (o n)‖}
  have hsubset : (⋃ M ∈ bad, Set.Ico (M : ℝ) (M + 1 : ℝ)) ⊆ U := by
    intro u hu
    simp only [Set.mem_iUnion] at hu
    obtain ⟨M, hMb, huM⟩ := hu
    have hMb' : M ∈ Finset.Ico N (2 * N) ∧ ∃ o ∈ MobiusHeisenberg.Heisenberg.Skew.orbit_nilmanifold_circle_sq,
        τ * H < ‖∑ n ∈ Ioc M (M + H), ((μ n : ℤ) : ℂ) * Ψ (o n)‖ := by
      simpa [bad, MobiusHeisenberg.Heisenberg.Skew.bad_starts] using hMb
    have hfloor : ⌊u⌋₊ = M := by
      rw [Set.mem_Ico] at huM
      rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg M) huM.1)]
      exact ⟨huM.1, by simpa only [Nat.cast_add, Nat.cast_one] using huM.2⟩
    refine ⟨?_, ?_, ?_⟩
    · have hMlo : (N : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (Finset.mem_Ico.mp hMb'.1).1
      exact hMlo.trans huM.1
    · have hMhi : (M : ℝ) < 2 * (N : ℝ) := by
        exact_mod_cast (Finset.mem_Ico.mp hMb'.1).2
      have hMn : M + 1 ≤ 2 * N := by
        have := (Finset.mem_Ico.mp hMb'.1).2
        omega
      exact huM.2.le.trans (by exact_mod_cast hMn)
    · simpa only [hfloor] using hMb'.2
  have hdisj : (↑bad : Set ℕ).PairwiseDisjoint (fun M : ℕ => Set.Ico (M : ℝ) (M + 1 : ℝ)) := by
    intro M hM K hK hne
    change Disjoint (Set.Ico (M : ℝ) (M + 1 : ℝ)) (Set.Ico (K : ℝ) (K + 1 : ℝ))
    rw [Set.disjoint_left]
    intro u huM huK
    rw [Set.mem_Ico] at huM huK
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hh : (M : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
    · have hh : (K : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
  have hmeasure : MeasureTheory.volume (⋃ M ∈ bad, Set.Ico (M : ℝ) (M + 1 : ℝ)) =
      (bad.card : ENNReal) := by
    rw [MeasureTheory.measure_biUnion_finset hdisj (by intro M hM; exact measurableSet_Ico)]
    simp [Real.volume_Ico]
  have hcardENN : (bad.card : ENNReal) ≤ MeasureTheory.volume U := by
    rw [← hmeasure]
    exact MeasureTheory.measure_mono hsubset
  have hUfin : MeasureTheory.volume U ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol
  have hcardR : (bad.card : ℝ) ≤ (MeasureTheory.volume U).toReal := by
    have hh := (ENNReal.toReal_le_toReal (by simp) hUfin).2 hcardENN
    simpa only [ENNReal.toReal_natCast] using hh
  change (bad.card : ℝ) ≤ max R 0
  calc
    (bad.card : ℝ) ≤ (MeasureTheory.volume U).toReal := hcardR
    _ ≤ (ENNReal.ofReal R).toReal := by
      apply (ENNReal.toReal_le_toReal hUfin ENNReal.ofReal_ne_top).2
      exact hvol
    _ = max R 0 := ENNReal.toReal_ofReal'

end MobiusHeisenberg.Heisenberg.Skew.Assembly
