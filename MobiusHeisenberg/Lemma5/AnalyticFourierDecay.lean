import MobiusHeisenberg.Defs
import MobiusHeisenberg.External
import Mathlib
import MobiusHeisenberg.Lemma5.AnalyticFourierDecay.FourierIntegral


section

open scoped ENNReal NNReal Topology

open Set Metric

namespace MobiusHeisenberg

namespace Heisenberg.Fourier.Decay

/-- Real-analytic circle functions have exponentially decaying Fourier coefficients, the `β = 1` case of Corollary 7. -/
theorem exists_fourier_coefficient_decay_rpow_one {a : UnitAddCircle → ℝ}
    (ha : ∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ => a (s : UnitAddCircle)) t) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ k : ℤ,
      ‖fourierCoeff (fun t => (a t : ℂ)) k‖ ≤ C * Real.exp (-c * |(k : ℝ)| ^ (1 : ℝ)) := by
  let f : ℝ → ℝ := fun x => a (x : UnitAddCircle)
  have hf : AnalyticOnNhd ℝ f Set.univ := fun x _ => ha x
  have hfper : ∀ x : ℝ, f (x + 1) = f x := by
    intro x
    simp [f ]
  obtain ⟨b, hb, F, hF, hreal, hper⟩ :=
    exists_strip_extension hf hfper
  exact fourier_coefficient_norm_exp_bound a b hb F hF hper hreal (fun _ => rfl)

theorem continuous_of_analytic_at {a : UnitAddCircle → ℝ}
    (ha : ∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ => a (s : UnitAddCircle)) t) : Continuous a := by
  have hf : Continuous (fun x : ℝ => a (x : UnitAddCircle)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (ha x).continuousAt
  apply (isQuotientMap_quotient_mk'.continuous_iff).mpr
  exact hf

end Heisenberg.Fourier.Decay

end MobiusHeisenberg

end
