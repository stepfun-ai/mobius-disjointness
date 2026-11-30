import MobiusHeisenberg.Defs

import MobiusHeisenberg.Theorem1.Proof

open scoped NNReal ENNReal ArithmeticFunction.Moebius Topology

open Finset Filter

namespace MobiusHeisenberg

namespace Nilmanifold.HeisenbergModel

/-- The comparison conclusion of Lemma 3, packaged for transfer to a model space. -/
def lemma3_statement (Z : MobiusHeisenberg.Nilmanifold.Filtered) : Prop :=
  ∃ CZ : ℝ, ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ ρ : ℝ, 0 < ρ ∧ ∃ err : ℕ → ℝ,
    Filter.Tendsto err Filter.atTop (nhds 0) ∧
    ∀ N : ℕ, 1 ≤ N → ∀ Ψ : Z.group ⧸ Z.lattice_group → ℂ, (∀ p, ‖Ψ p‖ ≤ 1) →
      MobiusHeisenberg.Heisenberg.lip_norm_le Z.quotient_distance Ψ ((N : ℝ) ^ ρ) → ∀ g : ℤ → Z.group, Z.IsPolynomial g →
        ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) ∧ ∃ θ ∈ MobiusHeisenberg.PeriodicModel.theta_class N q,
          ‖(1 / (N : ℂ)) * ∑ n ∈ Finset.Ioc N (2 * N),
              (((μ n : ℤ) : ℂ) - (θ n : ℂ)) * Ψ ((g (n : ℤ) : Z.group) : Z.group ⧸ Z.lattice_group)‖
            ≤ CZ * Real.sqrt ε + err N

/-- The exceptional-measure conclusion of Lemma 4, packaged for transfer to a model space. -/
def lemma4_statement (Z : MobiusHeisenberg.Nilmanifold.Filtered) (B ϵ τ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ H : ℕ, (N : ℝ) ^ ϵ ≤ H → (H : ℝ) ≤ (N : ℝ) ^ (1 - ϵ) →
    ∀ Ψ : Z.group ⧸ Z.lattice_group → ℂ, (∀ p, ‖Ψ p‖ ≤ 1) → MobiusHeisenberg.Heisenberg.lip_norm_le Z.quotient_distance Ψ ((Real.log N) ^ B) →
      MeasureTheory.volume {u : ℝ | u ∈ Set.Icc (N : ℝ) (2 * N) ∧
          ∃ g : ℤ → Z.group, Z.IsPolynomial g ∧
            τ * H < ‖∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊u + H⌋₊,
              ((μ n : ℤ) : ℂ) * Ψ ((g (n : ℤ) : Z.group) : Z.group ⧸ Z.lattice_group)‖}
        ≤ ENNReal.ofReal (C * N * (Real.log N) ^ (-2 : ℝ))

end Nilmanifold.HeisenbergModel

end MobiusHeisenberg
