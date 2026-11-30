import Mathlib

import MobiusHeisenberg.Defs

namespace MobiusHeisenberg

noncomputable section

namespace Heisenberg.Fourier.TrigonometricPolynomial

open Complex Finset

/-- The circle character `x ↦ exp(2πix)`. -/
def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

/-- Wiener `W¹` norm `∑ₖ(1+|k|)‖cₖ‖`. -/
def wnorm (c : ℤ →₀ ℂ) : ℝ := c.sum fun k a => (1 + |(k : ℝ)|) * ‖a‖

lemma smul_apply (m : ℤ → ℂ) (c : ℤ →₀ ℂ) (k : ℤ) : (m • c) k = m k * c k := rfl

/-- Multiply the `k`-th Fourier coefficient by `e(kα)`, corresponding to translation by `α`. -/
def shift (α : ℝ) (c : ℤ →₀ ℂ) : ℤ →₀ ℂ := (fun k : ℤ => e (k * α)) • c

/-- Formal zero-mean solution of `u(t+α)-u(t)=f(t)-mean f`, with denominator `e(kα)-1`. -/
def solve (α : ℝ) (c : ℤ →₀ ℂ) : ℤ →₀ ℂ :=
  (fun k : ℤ => if k = 0 then 0 else (e (k * α) - 1)⁻¹) • c

/-- Convolution of finitely supported coefficient families. -/
def conv (c d : ℤ →₀ ℂ) : ℤ →₀ ℂ :=
  ∑ k ∈ c.support, ∑ l ∈ d.support, Finsupp.single (k + l) (c k * d l)

/-- Every frequency outside `[-M,M]` has coefficient zero. -/
def deg_le (c : ℤ →₀ ℂ) (M : ℕ) : Prop := ∀ k : ℤ, (M : ℤ) < |k| → c k = 0

/-- Fourier coefficients of the complex conjugate function. -/
def cstar (c : ℤ →₀ ℂ) : ℤ →₀ ℂ :=
  (c.equivMapDomain (Equiv.neg ℤ)).mapRange (starRingEnd ℂ) (map_zero _)

/-- Fourier coefficients of the real part. -/
def herm (c : ℤ →₀ ℂ) : ℤ →₀ ℂ := (1 / 2 : ℂ) • (c + cstar c)

lemma e_def (x : ℝ) : e x = Complex.exp (2 * Real.pi * Complex.I * x) := rfl

/-- Evaluate a finitely supported Fourier series at a circle point. -/
def eval_t (c : ℤ →₀ ℂ) (t : UnitAddCircle) : ℂ := c.sum fun k a => a * fourier k t

lemma eval_t_eq_sum (c : ℤ →₀ ℂ) (t : UnitAddCircle) :
    eval_t c t = ∑ k ∈ c.support, c k * fourier k t := rfl

/-- A real trigonometric polynomial of bandwidth `K` and Wiener norm at most `M`. -/
def is_trig_poly_le (f : UnitAddCircle → ℝ) (K : ℕ) (M : ℝ) : Prop :=
  ∃ c : ℤ →₀ ℂ, deg_le c K ∧ wnorm c ≤ M ∧ ∀ t : UnitAddCircle, (f t : ℂ) = eval_t c t

end Heisenberg.Fourier.TrigonometricPolynomial

end

end MobiusHeisenberg
