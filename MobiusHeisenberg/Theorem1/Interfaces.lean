import MobiusHeisenberg.Defs

import MobiusHeisenberg.Lemma5.ContinuedFractions

open scoped NNReal ArithmeticFunction.Moebius Topology

open Finset Filter

namespace MobiusHeisenberg

namespace Heisenberg.Skew

variable {ι : Type*}

/-- Lemma 3 for a model space: against one-bounded observables with Lipschitz constant at most `N^ρ`, `μ` is uniformly approximable by a periodic model. -/
def growth_comparison (Z : Type*) [PseudoEMetricSpace Z] (𝒪 : Set (ℕ → Z)) : Prop :=
  ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ ρ : ℝ, 0 < ρ ∧ ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (Ψ : Z → ℂ) (K : ℝ≥0), (∀ z, ‖Ψ z‖ ≤ 1) → (K : ℝ) ≤ (N : ℝ) ^ ρ → LipschitzWith K Ψ →
    ∀ o ∈ 𝒪, ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) ∧ ∃ θ ∈ MobiusHeisenberg.PeriodicModel.theta_class N q,
      ‖∑ n ∈ Ioc N (2 * N), (((μ n : ℤ) : ℂ) - (θ n : ℂ)) * Ψ (o n)‖ ≤
        (C * Real.sqrt ε + δ) * N

/-- Lemma 4 for a model space: bound starts with a large short-window correlation by `C N/(log N)²`, uniformly in the window and observable. -/
def short_interval_exceptional_measure (Z : Type*) [PseudoEMetricSpace Z] (𝒪 : Set (ℕ → Z)) : Prop :=
  ∀ B : ℝ, 0 < B → ∀ ϵ : ℝ, 0 < ϵ → ϵ < 1 / 2 → ∀ τ : ℝ, 0 < τ → ∃ (C : ℝ) (N₀ : ℕ), ∀ N ≥ N₀,
    ∀ H : ℕ, (N : ℝ) ^ ϵ ≤ H → (H : ℝ) ≤ (N : ℝ) ^ (1 - ϵ) →
    ∀ (Ψ : Z → ℂ) (K : ℝ≥0), (∀ z, ‖Ψ z‖ ≤ 1) → (K : ℝ) ≤ Real.log N ^ B → LipschitzWith K Ψ →
      MeasureTheory.volume {u : ℝ | (N : ℝ) ≤ u ∧ u ≤ 2 * N ∧ ∃ o ∈ 𝒪,
          τ * H < ‖∑ n ∈ Ioc ⌊u⌋₊ (⌊u⌋₊ + H), ((μ n : ℤ) : ℂ) * Ψ (o n)‖} ≤
        ENNReal.ofReal (C * N / Real.log N ^ 2)

/-- Pointwise approximation on `(N,2N]` by a one-bounded nilsequence whose observable has Lipschitz constant at most `R`. -/
def global_model (b : ℕ → ℂ) (Z : Type*) [PseudoEMetricSpace Z] (𝒪 : Set (ℕ → Z)) (N : ℕ)
    (R δ : ℝ) : Prop :=
  ∃ (Ψ : Z → ℂ) (K : ℝ≥0), (∀ z, ‖Ψ z‖ ≤ 1) ∧ (K : ℝ) ≤ R ∧ LipschitzWith K Ψ ∧
    ∃ o ∈ 𝒪, ∀ m ∈ Ioc N (2 * N), ‖b m - Ψ (o m)‖ ≤ δ

section Dynamics

variable {X : Type*}

/-- The orbit class is invariant under changing the time origin. -/
def shift_closed {Z : Type*} (𝒪 : Set (ℕ → Z)) : Prop :=
  ∀ o ∈ 𝒪, ∀ M : ℕ, ∃ o' ∈ 𝒪, ∀ h : ℕ, o' (M + h) = o h

end Dynamics

end Heisenberg.Skew

end MobiusHeisenberg
