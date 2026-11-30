import Mathlib

import MobiusHeisenberg.Defs

import MobiusHeisenberg.Lemma6.Algebra

import MobiusHeisenberg.Lemma6.Bounds

import MobiusHeisenberg.Lemma6.Lipschitz

import MobiusHeisenberg.Lemma6.Observable

namespace MobiusHeisenberg

namespace Heisenberg.RationalPeriod

open Function

/-- The ordered period product `A_t = ∏_{j<Q} φ(t+jP/Q)`. -/
noncomputable def Construction.period_product (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (P Q : ℕ) (t : ℝ) : MobiusHeisenberg.Heisenberg.Group :=
  Construction.lifted_product (Construction.lift φ) ((P : ℝ) / Q) Q t

end Heisenberg.RationalPeriod

end MobiusHeisenberg
