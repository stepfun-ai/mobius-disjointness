import Mathlib


open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace MobiusHeisenberg.Literature.KMT

/-- Sum of `f` over integers `x < n ≤ x+h` lying in the residue class `a mod k`. -/
noncomputable def window_residue_sum (f : ℕ → ℝ) (k a : ℕ) (x h : ℝ) : ℝ :=
  ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + h⌋₊, if n % k = a then f n else 0

/-- The arithmetic weight `μ(n) 1_{(n,d)=1}`. -/
noncomputable def moebius_coprime_weight (d : ℕ) (m : ℕ) : ℝ := if Nat.Coprime m d then ((μ m : ℤ) : ℝ) else 0

/-- Natural representatives of the units modulo `k`. -/
def reduced_residues (k : ℕ) : Finset ℕ := (range k).filter (fun a => Nat.Coprime a k)

/-- Equation (11) from KMT [4, Corollary 1.6], specialized to `μ 1_{(·,d)=1}` and to the short-window range used for (12). -/
def hybrid_subpower : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 100 ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∀ r d : ℕ, 1 ≤ r → 1 ≤ d → ((r * d : ℕ) : ℝ) ≤ X ^ ρ →
      ∃ (χ : DirichletCharacter ℝ r) (δ : ℝ), (δ = 0 ∨ δ = 1) ∧
        ∀ h : ℝ, X ^ (1 - ρ) ≤ h → h ≤ X →
          ∫ y in X..2 * X, ∑ a ∈ reduced_residues r,
            (window_residue_sum (moebius_coprime_weight d) r a y h - δ * (χ ((a : ℕ) : ZMod r) * h / (Nat.totient r : ℝ) *
              (1 / (3 * X)) * ∑ n ∈ Icc 1 ⌊3 * X⌋₊, moebius_coprime_weight d n * χ ((n : ℕ) : ZMod r))) ^ 2 ≤
            ε * (Nat.totient r : ℝ) * X * (h / r) ^ 2

end MobiusHeisenberg.Literature.KMT
