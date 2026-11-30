import MobiusHeisenberg.Defs
import MobiusHeisenberg.External
import MobiusHeisenberg.Lemma5.ContFrac
import MobiusHeisenberg.Lemma5.ContinuedFractions.CFAux


section

open GenContFract Int

open GenContFract (of)

namespace MobiusHeisenberg

namespace Heisenberg.ContinuedFraction

theorem dens_eq (v : ℝ) (n : ℕ) : (of v).dens n = (den v n : ℝ) := by
  exact Convergents.den_eq_aux v n

theorem den_pos (v : ℝ) (n : ℕ) : 0 < den v n := by
  exact Convergents.den_pos_aux v n

theorem dens_pos (v : ℝ) (n : ℕ) : 0 < (of v).dens n := by
  exact Convergents.dens_pos_aux v n

/-- Between consecutive convergent denominators, every nonzero frequency of modulus at most `2K` has `‖exp(2πikα)-1‖` at least the reciprocal of the next denominator. -/
theorem small_divisors {α : ℝ} {n K : ℕ} (h1 : den α n ≤ 2 * K) (h2 : 2 * K < den α (n + 1))
    (k : ℤ) (hk0 : k ≠ 0) (hk : |k| ≤ 2 * (K : ℤ)) :
    1 ≤ (den α (n + 1) : ℝ) *
      ‖Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) * α : ℝ) : ℂ)) - 1‖ := by
  exact Convergents.small_divisors_aux h1 h2 k hk0 hk

/-- Best approximation by a convergent: `|α-p/q| ≤ 1/(q q')` for successive denominators `q<q'`. -/
theorem abs_sub_le_of_den_lt {α : ℝ} {n : ℕ} (h : den α n < den α (n + 1)) :
    |α - (num α n : ℝ) / (den α n : ℝ)| ≤ 1 / ((den α n : ℝ) * (den α (n + 1) : ℝ)) := by
  exact Convergents.abs_sub_le_aux h

/-- Below a fixed cutoff, either `α` is represented by a reduced fraction or the cutoff lies strictly before the next convergent denominator. -/
theorem dichotomy' (α : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    (∃ (p : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ M ∧ IsCoprime p (q : ℤ) ∧ α = (p : ℝ) / (q : ℝ)) ∨
      (∃ n, den α n ≤ M ∧ M < den α (n + 1)) := by
  exact Convergents.dichotomy_aux α hM

end Heisenberg.ContinuedFraction

end MobiusHeisenberg

end
