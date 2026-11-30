import Mathlib

import MobiusHeisenberg.Defs

import MobiusHeisenberg.Lemma6.Proof

namespace MobiusHeisenberg

namespace Heisenberg.Skew.ProductEstimates

open MobiusHeisenberg.Heisenberg.RationalPeriod

section GSkew

variable {Y : Type*}

/-- Skew product over an arbitrary right action of the Heisenberg group. -/
def generalized_skew_product (act : Y → MobiusHeisenberg.Heisenberg.Group → Y) (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (α : ℝ) (p : UnitAddCircle × Y) :
    UnitAddCircle × Y :=
  (p.1 + (α : UnitAddCircle), act p.2 (φ p.1))

lemma skew_eq_gskew (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (α : ℝ) : MobiusHeisenberg.Heisenberg.Skew.skew_product φ α = MobiusHeisenberg.Heisenberg.Skew.ProductEstimates.generalized_skew_product MobiusHeisenberg.Heisenberg.Nilmanifold.rmul φ α := rfl

end GSkew

end Heisenberg.Skew.ProductEstimates

end MobiusHeisenberg
