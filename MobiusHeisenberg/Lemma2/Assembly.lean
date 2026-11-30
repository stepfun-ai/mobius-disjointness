import Mathlib

import MobiusHeisenberg.Defs

import MobiusHeisenberg.Lemma2.Eq10

import MobiusHeisenberg.Lemma2.Eq6

import MobiusHeisenberg.Theta.Eq5

open Finset Filter

open scoped NNReal ENNReal ArithmeticFunction.Moebius

namespace MobiusHeisenberg.PeriodicModel

noncomputable def small_divisors (q : ℕ) (D : ℝ) : Finset ℕ :=
  q.divisors.filter (fun d : ℕ => Squarefree d ∧ (d : ℝ) ≤ D)

end MobiusHeisenberg.PeriodicModel
