import Mathlib

open scoped Real

open Complex Filter Topology

noncomputable section

namespace MobiusHeisenberg.Heisenberg.Fourier.Decay

def fourier_truncation (K : ℕ) (a : UnitAddCircle → ℝ) (t : UnitAddCircle) : ℝ :=
  (∑ k ∈ Finset.Icc (-(K : ℤ)) K, fourierCoeff (fun t => (a t : ℂ)) k * fourier k t).re

end MobiusHeisenberg.Heisenberg.Fourier.Decay
