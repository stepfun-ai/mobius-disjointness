import MobiusHeisenberg.Defs
import MobiusHeisenberg.External
import Mathlib
import MobiusHeisenberg.External.GreenTao
import MobiusHeisenberg.Eq12.Proof
import MobiusHeisenberg.Theorem1.Proof
import MobiusHeisenberg.Theta.Eq5
import MobiusHeisenberg.Lemma3.Proof.Main

/-! Assembly of Lemma 3 from factorization, Möbius orthogonality, and (12). -/


section

open Finset

open scoped ArithmeticFunction.Moebius

namespace MobiusHeisenberg.ModelComparison

variable {X : Type*} {d m C₀ : ℕ} {Q : ℝ}

theorem periodic_weight_equidistribution_bound (d m C₀ : ℕ) : MobiusHeisenberg.Nilsequence.GrowthComparison.periodic_weight_equidistribution d m C₀ := by
  exact MobiusHeisenberg.Nilsequence.GrowthComparison.periodic_weight_prop d m C₀

end MobiusHeisenberg.ModelComparison

end

section

open Finset Filter

open scoped ArithmeticFunction.Moebius Topology

namespace MobiusHeisenberg

namespace Nilsequence.GrowthComparison

/-- Assemble Lemma 3: factorization gives local models, (12) compares short windows, and Möbius orthogonality removes the centered model. -/
theorem periodic_model_of_factorization (Z : MobiusHeisenberg.Nilmanifold.Filtered) {d m C₀ : ℕ}
    (hfac : factorization_model (MobiusHeisenberg.Heisenberg.lip_norm_le Z.quotient_distance) (MobiusHeisenberg.Nilmanifold.Filtered.polynomial_orbits Z) d m C₀)
    (hmob : moebius_orthogonality_prefix d m C₀) (hper : periodic_weight_equidistribution d m C₀) (h12 : windowed_average_comparison) :
    ∃ CZ : ℝ, ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ ρ : ℝ, 0 < ρ ∧ ∃ err : ℕ → ℝ,
      Filter.Tendsto err Filter.atTop (nhds 0) ∧
      ∀ N : ℕ, 1 ≤ N → ∀ Ψ : Z.group ⧸ Z.lattice_group → ℂ, (∀ p, ‖Ψ p‖ ≤ 1) →
        MobiusHeisenberg.Heisenberg.lip_norm_le Z.quotient_distance Ψ ((N : ℝ) ^ ρ) → ∀ g : ℤ → Z.group, Z.IsPolynomial g →
          ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) ∧ ∃ θ ∈ MobiusHeisenberg.PeriodicModel.theta_class N q,
            ‖(1 / (N : ℂ)) * ∑ n ∈ Finset.Ioc N (2 * N),
                (((μ n : ℤ) : ℂ) - (θ n : ℂ)) * Ψ ((g (n : ℤ) : Z.group) : Z.group ⧸ Z.lattice_group)‖
              ≤ CZ * Real.sqrt ε + err N := by
  exact lemma_3_of_factor_model_aux Z hfac hmob hper h12

end Nilsequence.GrowthComparison

end MobiusHeisenberg

end
