import MobiusHeisenberg.Lemma5.Cohomological

import MobiusHeisenberg.Lemma5.FourierTail

open scoped Real

open Complex

noncomputable section

namespace MobiusHeisenberg.Heisenberg.Fourier.Decay

open MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial

/-- Fourier coefficients of the truncation to `|k| ≤ K`. -/
def truncation_coefficient (K : ℕ) (a : UnitAddCircle → ℝ) : ℤ →₀ ℂ :=
  Finsupp.onFinset (Finset.Icc (-(K : ℤ)) K)
    (fun k => if |k| ≤ (K : ℤ) then fourierCoeff (fun t => (a t : ℂ)) k else 0)
    (by
      intro k hk
      by_contra h
      apply hk
      have h' : ¬ |k| ≤ (K : ℤ) := fun hk => h (Finset.mem_Icc.mpr (abs_le.mp hk))
      simp only [if_neg h'])

lemma truncation_coefficient_apply (K : ℕ) (a : UnitAddCircle → ℝ) (k : ℤ) :
    truncation_coefficient K a k = if |k| ≤ (K : ℤ) then fourierCoeff (fun t => (a t : ℂ)) k else 0 := rfl

end MobiusHeisenberg.Heisenberg.Fourier.Decay
