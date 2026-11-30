import MobiusHeisenberg.Theorem1.ArithCore
import MobiusHeisenberg.Theorem1.Interfaces
import Mathlib
import MobiusHeisenberg.Theorem1.LipschitzApprox

import MobiusHeisenberg.Theta.Eq5

import MobiusHeisenberg.Heisenberg.Algebra

import MobiusHeisenberg.Heisenberg.QuotientMetric

import MobiusHeisenberg.Heisenberg.TopologyAndChains

import MobiusHeisenberg.Heisenberg.ProductEstimates

import MobiusHeisenberg.Lemma5.Proof

import MobiusHeisenberg.Lemma6.Proof

open scoped NNReal ArithmeticFunction.Moebius Topology

open scoped MobiusHeisenberg.Heisenberg.Metric

open Finset Filter

namespace MobiusHeisenberg

namespace Heisenberg.Skew

/-- Linear orbits `m ↦ (t+mσ, Γgc^m)` produced by (18). -/
def orbit_circle_nilmanifold : Set (ℕ → UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold) :=
  {o | ∃ (t σ : UnitAddCircle) (y : MobiusHeisenberg.Heisenberg.Nilmanifold) (c : MobiusHeisenberg.Heisenberg.Group),
    ∀ m : ℕ, o m = (t + m • σ, y.rmul (c ^ m))}

/-- Linear orbits `h ↦ (Γg r^h, s+hσ, t)` produced by (19). -/
def orbit_nilmanifold_circle_sq : Set (ℕ → MobiusHeisenberg.Heisenberg.Nilmanifold × UnitAddCircle × UnitAddCircle) :=
  {o | ∃ (y : MobiusHeisenberg.Heisenberg.Nilmanifold) (r : MobiusHeisenberg.Heisenberg.Group) (s σ t : UnitAddCircle),
    ∀ h : ℕ, o h = (y.rmul (r ^ h), s + h • σ, t)}

def lemma3_ytt : Prop := growth_comparison (MobiusHeisenberg.Heisenberg.Nilmanifold × UnitAddCircle × UnitAddCircle) orbit_nilmanifold_circle_sq

def lemma4_ytt : Prop := short_interval_exceptional_measure (MobiusHeisenberg.Heisenberg.Nilmanifold × UnitAddCircle × UnitAddCircle) orbit_nilmanifold_circle_sq

/-- The conclusion of Lemma 2 at fixed continuously differentiable Heisenberg entries. -/
def theta_removal_heisenberg (a b c : UnitAddCircle → ℝ) : Prop :=
  ∀ F : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → ℂ, Continuous F →
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
      ∀ θ ∈ MobiusHeisenberg.PeriodicModel.theta_class N q, ∀ (α : ℝ) (x : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold),
        ‖(1 / (N : ℂ)) * ∑ n ∈ Finset.Ioc N (2 * N),
          (θ n : ℂ) * F ((skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[n] x)‖ ≤ ε

/-- Lemma 2 with the regularity hypotheses on its cocycle. -/
def lemma2_heis : Prop :=
  ∀ (a b c : UnitAddCircle → ℝ), ContDiff ℝ 1 (fun s : ℝ => a (s : UnitAddCircle)) →
    ContDiff ℝ 1 (fun s : ℝ => b (s : UnitAddCircle)) →
    ContDiff ℝ 1 (fun s : ℝ => c (s : UnitAddCircle)) → theta_removal_heisenberg a b c

end Heisenberg.Skew

end MobiusHeisenberg
