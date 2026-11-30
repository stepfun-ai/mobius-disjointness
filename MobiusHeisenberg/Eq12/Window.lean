import MobiusHeisenberg.External.KMT

import Mathlib

open Finset MeasureTheory

namespace MobiusHeisenberg.ModelComparison

/-- Number of integers in `(x,x+h]` lying in the residue class `a mod k`. -/
noncomputable def window_count (k a : ℕ) (x h : ℝ) : ℕ :=
  #{n ∈ Ioc ⌊x⌋₊ ⌊x + h⌋₊ | n % k = a}

end MobiusHeisenberg.ModelComparison
