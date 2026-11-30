import Mathlib

import MobiusHeisenberg.Defs

import MobiusHeisenberg.Heisenberg.QuotientMetric

import MobiusHeisenberg.Lemma5.Assembly

import MobiusHeisenberg.Lemma5.Cohomological

import MobiusHeisenberg.Lemma5.ContinuedFractions

import MobiusHeisenberg.Lemma5.AnalyticFourierDecay

import MobiusHeisenberg.Lemma5.FourierTail

import MobiusHeisenberg.Lemma5.FourierTruncPoly

open scoped NNReal

open scoped MobiusHeisenberg.Heisenberg.Metric

namespace MobiusHeisenberg

namespace Heisenberg.Fourier

open Decay

/-- Real-valued trigonometric polynomials, expressed as finite sums of circle characters. -/
def IsFiniteFourierTrigonometricPolynomial (f : UnitAddCircle → ℝ) : Prop :=
  ∃ (S : Finset ℤ) (c : ℤ → ℂ), ∀ t, (f t : ℂ) = ∑ k ∈ S, c k * fourier k t

end Heisenberg.Fourier

end MobiusHeisenberg
