import MobiusHeisenberg.Defs
import MobiusHeisenberg.External
import MobiusHeisenberg.Lemma2.CharSum.CRT
import Mathlib
import MobiusHeisenberg.External.Weil
import MobiusHeisenberg.Lemma2.Eq10
import MobiusHeisenberg.Lemma2.Eq8.Weight


section

namespace MobiusHeisenberg.PeriodicModel.CharacterMoment

/-- Estimate (8), in interface form, from the quadratic Weil input. -/
theorem shifted_real_character_bound [Fact MobiusHeisenberg.Literature.Weil.quadratic_character_bound] : MobiusHeisenberg.PeriodicModel.moment_bound := by
  intro k hk
  let C : ℝ :=
    (max 1 (11 * ((2 * k : ℕ) : ℝ))) ^
      (Nat.ceil ((11 * ((2 * k : ℕ) : ℝ)) ^ 4) + 1) + 1
  refine ⟨C, ?_⟩
  intro Q hQ χ L h hh hodd a Y
  let : NeZero Q := ⟨by omega⟩
  have hL : 1 ≤ L := by
    let j : Fin (2 * k) := ⟨0, by omega⟩
    have hj := Finset.mem_Icc.mp (hh j)
    omega
  have hn : Even (2 * k) := ⟨k, by ring⟩
  have hp := interval_moment_final χ h hn hL hh hodd a Y
  have hexp : (2 * k) * (2 * k - 1) / 2 = k * (2 * k - 1) := by
    rw [show (2 * k) * (2 * k - 1) = 2 * (k * (2 * k - 1)) by ring]
    exact Nat.mul_div_right _ (by decide)
  simpa only [C, hexp, Nat.cast_ofNat] using hp

end MobiusHeisenberg.PeriodicModel.CharacterMoment

end
