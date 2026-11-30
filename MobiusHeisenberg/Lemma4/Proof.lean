import MobiusHeisenberg.Defs
import MobiusHeisenberg.External
import MobiusHeisenberg.Lemma4.TuranKubilius
import MobiusHeisenberg.Lemma4.TKParameters
import MobiusHeisenberg.Lemma4.Assembly
import MobiusHeisenberg.Lemma4.Proof.Assembly

/-! Lemma 4 from the common-frequency inverse input and the major-arc estimate. -/


section

open Finset Complex

open scoped ArithmeticFunction.Moebius

namespace MobiusHeisenberg

namespace Nilsequence.ShortInterval

/-- Lemma 4 for degree at most two, combining the Turán–Kubilius estimate with the common-frequency inverse input and the major-arc estimate. -/
theorem degree_two_measure_bound_of_inverse_and_major_arc (Z : MobiusHeisenberg.Nilmanifold.Filtered)
    (hINV : ∀ ϵ κ : ℝ, 0 < ϵ → ϵ < 1 / 2 → 0 < κ → κ < ϵ / 20 → MobiusHeisenberg.ShortInterval.common_frequency_inverse Z ϵ κ)
    (hMAJ : ∀ ϵ κ : ℝ, 0 < ϵ → ϵ < 1 / 2 → 0 < κ → κ < ϵ / 20 → MobiusHeisenberg.ShortInterval.major_arc_bound ϵ κ)
    (B ϵ τ : ℝ) (_hB : 0 < B) (hϵ : 0 < ϵ) (hϵ' : ϵ < 1 / 2) (hτ : 0 < τ) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ H : ℕ, (N : ℝ) ^ ϵ ≤ H → (H : ℝ) ≤ (N : ℝ) ^ (1 - ϵ) →
      ∀ Ψ : Z.group ⧸ Z.lattice_group → ℂ, (∀ p, ‖Ψ p‖ ≤ 1) → MobiusHeisenberg.Heisenberg.lip_norm_le Z.quotient_distance Ψ ((Real.log N) ^ B) →
        MeasureTheory.volume {u : ℝ | u ∈ Set.Icc (N : ℝ) (2 * N) ∧
            ∃ g : ℤ → Z.group, Z.IsPolynomial g ∧
              τ * H < ‖∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊u + H⌋₊,
                ((μ n : ℤ) : ℂ) * Ψ ((g (n : ℤ) : Z.group) : Z.group ⧸ Z.lattice_group)‖}
          ≤ ENNReal.ofReal (C * N * (Real.log N) ^ (-2 : ℝ)) := by
  classical
  obtain ⟨Cm, N₀, hlarge⟩ :=
    MobiusHeisenberg.ShortInterval.TuranKubilius.exists_large_constant Z hINV hMAJ B ϵ τ _hB hϵ hϵ' hτ
  let M := max 2 N₀
  let C : ℝ := max Cm (2 * (Real.log M) ^ 2)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hCmC : Cm ≤ C := le_max_left _ _
  have hCsC : 2 * (Real.log M) ^ 2 ≤ C := le_max_right _ _
  refine ⟨C, ?_⟩
  intro N hN H hHl hHu Ψ hΨ hLip
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hfac : 0 ≤ (N : ℝ) * (Real.log N) ^ (-2 : ℝ) := by positivity
  by_cases hN₀N : N₀ ≤ N
  · apply (hlarge N hN₀N H hHl hHu Ψ hΨ hLip).trans
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_nonneg (sub_nonneg.mpr hCmC) hfac]
  · have hNM : N ≤ M := by dsimp [M]; omega
    apply (MobiusHeisenberg.ShortInterval.TuranKubilius.volume_bad_small_bound Z Ψ H τ M hM2 N hN hNM).trans
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_nonneg (sub_nonneg.mpr hCsC) hfac]

end Nilsequence.ShortInterval

end MobiusHeisenberg

end
