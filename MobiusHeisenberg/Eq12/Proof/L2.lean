import MobiusHeisenberg.Eq12.Proof.Integrability
import MobiusHeisenberg.Eq12.Proof.Parameters

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace MobiusHeisenberg.ModelComparison

lemma l2_sum_bound {N q : ℕ} {θ : ℕ → ℝ} {H : ℝ}
    (hθ : θ ∈ MobiusHeisenberg.PeriodicModel.theta_class N q) (hN : 1 ≤ N) (hq : 1 ≤ q) (hqN : q ≤ 3 * N)
    (hH : 0 ≤ H) (hHN : H ≤ (N : ℝ)) (F : ℕ → ℝ)
    (hper : ∀ a < q,
      (∫ x in (N : ℝ)..2 * (N : ℝ),
        (MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x H -
          θ a * (H / (q : ℝ) - (window_count q a x H : ℝ))) ^ 2) ≤
        F (Nat.gcd a q)) :
    (∫ x in (N : ℝ)..2 * (N : ℝ), ∑ a ∈ range q,
      (MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x H -
        θ a * (H / (q : ℝ) - (window_count q a x H : ℝ))) ^ 2) ≤
      ∑ a ∈ range q, F (Nat.gcd a q) := by
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_le_sum
    intro a ha
    exact hper a (Finset.mem_range.mp ha)
  · intro a ha
    exact interval_integrable_residual_sq a (Finset.mem_range.mp ha)
      hθ hN hq hqN hH hHN

end MobiusHeisenberg.ModelComparison
