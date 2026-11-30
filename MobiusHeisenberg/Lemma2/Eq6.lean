import MobiusHeisenberg.Defs
import MobiusHeisenberg.External
import MobiusHeisenberg.Lemma2.GcdLog
import MobiusHeisenberg.Lemma2.Eq6.Auxiliary


section

open Finset Real

namespace MobiusHeisenberg.PeriodicModel.Gcd

/-- Markov′s inequality for (6): `#{N<n≤2N : (n,q)>D} ≤ (C N log log(3q) + log q)/log D`. -/
theorem card_gcd_gt_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (N q : ℕ) (D : ℝ), 1 ≤ q → 1 < D →
      (#{n ∈ Ioc N (2 * N) | D < (Nat.gcd n q : ℝ)} : ℝ) ≤
        (C * N * Real.log (Real.log (3 * q)) + Real.log q) / Real.log D := by
  refine ⟨512, by norm_num, ?_⟩
  intro N q D hq hD
  exact card_gcd_gt_le_aux N q D hq hD

end MobiusHeisenberg.PeriodicModel.Gcd

end
