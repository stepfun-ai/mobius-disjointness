import Mathlib


open Polynomial

namespace MobiusHeisenberg.Literature.Weil

/-- The quadratic Weil bound [5, Chapter 11]: a shifted quadratic-character product with an odd-multiplicity shift has prime-field sum at most `10n√p + n`. -/
def quadratic_character_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (h : Fin n → ZMod p),
    (∃ v, Odd (Finset.univ.filter (fun j => h j = v)).card) →
    |∑ x : ZMod p, ∏ j, ((quadraticChar (ZMod p) (x + h j) : ℤ) : ℝ)| ≤
      10 * n * Real.sqrt p + n

variable {p : ℕ} [hp : Fact p.Prime]

/-- Exposes the assumed Weil input `hWeil` at one prime. -/
theorem weil_split [hW : Fact quadratic_character_bound] (n : ℕ) (h : Fin n → ZMod p)
    (hodd : ∃ v, Odd (Finset.univ.filter (fun j => h j = v)).card) :
    |∑ x : ZMod p, ∏ j, ((quadraticChar (ZMod p) (x + h j) : ℤ) : ℝ)| ≤
      10 * n * Real.sqrt p + n := hW.out p n h hodd

end MobiusHeisenberg.Literature.Weil
