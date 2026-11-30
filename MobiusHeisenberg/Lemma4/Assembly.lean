import MobiusHeisenberg.External.MRSTT

import Mathlib

import MobiusHeisenberg.Defs

import MobiusHeisenberg.Lemma4.TuranKubilius

import MobiusHeisenberg.Lemma4.TKParameters

open Finset Complex

open scoped ArithmeticFunction.Moebius

namespace MobiusHeisenberg

namespace ShortInterval

/-- A start is bad when some adapted polynomial orbit has Möbius correlation exceeding `τH` on `(M,M+H]`. -/
def bad_start (Z : MobiusHeisenberg.Nilmanifold.Filtered) (Ψ : Z.group ⧸ Z.lattice_group → ℂ) (H : ℕ) (τ : ℝ) (M : ℕ) : Prop :=
  ∃ g : ℤ → Z.group, Z.IsPolynomial g ∧
    τ * H < ‖∑ n ∈ Ioc M (M + H), ((μ n : ℤ) : ℂ) * Ψ ((g (n : ℤ) : Z.group) : Z.group ⧸ Z.lattice_group)‖

end ShortInterval

end MobiusHeisenberg
