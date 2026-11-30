import MobiusHeisenberg.Lemma5.Proof.Orbit

open scoped NNReal Real
open scoped MobiusHeisenberg.Heisenberg.Metric

noncomputable section

namespace MobiusHeisenberg.Heisenberg.Fourier.Construction.Assembly

open MobiusHeisenberg MobiusHeisenberg.Heisenberg.Fourier MobiusHeisenberg.Heisenberg.Fourier.Construction MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer MobiusHeisenberg.Heisenberg.Fourier.Construction.Lipschitz MobiusHeisenberg.Heisenberg.Fourier.Construction.Orbit

lemma transfer_model {a b c : UnitAddCircle → ℝ} {C c₀ β : ℝ}
    (hc₀ : 0 < c₀) (hβ : 0 < β)
    (hda : ∀ k : ℤ, ‖fourierCoeff (fun t => (a t : ℂ)) k‖ ≤ C * Real.exp (-c₀ * |(k : ℝ)| ^ β))
    (hdb : ∀ k : ℤ, ‖fourierCoeff (fun t => (b t : ℂ)) k‖ ≤ C * Real.exp (-c₀ * |(k : ℝ)| ^ β))
    (hdc : ∀ k : ℤ, ‖fourierCoeff (fun t => (c t : ℂ)) k‖ ≤ C * Real.exp (-c₀ * |(k : ℝ)| ^ β))
    (K : ℕ) (α : ℝ) (n : ℕ)
    (h1 : (GenContFract.of α).dens n ≤ 2 * (K : ℝ))
    (h2 : 2 * (K : ℝ) < (GenContFract.of α).dens (n + 1)) :
    ∃ (B : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (CK : MobiusHeisenberg.Heisenberg.Group),
      MobiusHeisenberg.Heisenberg.Fourier.IsFiniteFourierTrigonometricPolynomial (fun t => (B t).x) ∧ MobiusHeisenberg.Heisenberg.Fourier.IsFiniteFourierTrigonometricPolynomial (fun t => (B t).y) ∧
      MobiusHeisenberg.Heisenberg.Fourier.IsFiniteFourierTrigonometricPolynomial (fun t => (B t).z) ∧
      (∀ t : UnitAddCircle,
        MobiusHeisenberg.Heisenberg.Cocycle.of_components (MobiusHeisenberg.Heisenberg.Fourier.truncation K a) (MobiusHeisenberg.Heisenberg.Fourier.truncation K b) (MobiusHeisenberg.Heisenberg.Fourier.truncation K c) t *
          B (t + (α : UnitAddCircle)) = B t * CK) ∧
      ∀ (F : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → ℂ),
        (∀ (R : ℝ), (∀ p, ‖F p‖ ≤ R) →
          ∀ p : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold, ‖F (p.1, p.2.rmul (B p.1)⁻¹)‖ ≤ R) ∧
        ∀ L : ℝ≥0, LipschitzWith L F →
          LipschitzWith (((Real.toNNReal (1 + 2 + 12 * Real.pi) *
              (Real.toNNReal (1 + (∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 1 C c₀ β k))) ^ 4) *
              Real.toNNReal ((GenContFract.of α).dens (n + 1)) ^ 2 * L))
            (fun p : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold => F (p.1, p.2.rmul (B p.1)⁻¹)) := by
  let W := ∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 1 C c₀ β k
  let Q := (GenContFract.of α).dens (n + 1)
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    rw [MobiusHeisenberg.Heisenberg.ContinuedFraction.dens_eq]
    exact_mod_cast MobiusHeisenberg.Heisenberg.ContinuedFraction.den_pos α (n + 1)
  have hW : 0 ≤ W := tsum_nonneg (by intro k; unfold MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight; positivity)
  let B := MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.bmap K a b c α
  let CK' := MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.ck K a b c α
  have hB1 : ∀ t, (B t).x = MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.u K a α t := fun t => rfl
  have hB2 : ∀ t, (B t).y = MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.v K b α t := fun t => rfl
  have hB3 : ∀ t, (B t).z = MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.w K a b c α t := fun t => rfl
  refine ⟨B, CK', ?_, ?_, ?_, ?_, ?_⟩
  · change MobiusHeisenberg.Heisenberg.Fourier.IsFiniteFourierTrigonometricPolynomial (MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.u K a α)
    exact MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.u_is_trig_poly h1 h2 a hc₀ hβ hda
  · change MobiusHeisenberg.Heisenberg.Fourier.IsFiniteFourierTrigonometricPolynomial (MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.v K b α)
    exact MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.v_is_trig_poly h1 h2 b hc₀ hβ hdb
  · change MobiusHeisenberg.Heisenberg.Fourier.IsFiniteFourierTrigonometricPolynomial (MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.w K a b c α)
    exact MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.w_is_trig_poly h1 h2 a b c hc₀ hβ hda hdb hdc
  · exact MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.cocycle_equation h1 h2 a b c
  · intro F
    constructor
    · intro R hR p
      exact hR (p.1, p.2.rmul (B p.1)⁻¹)
    · intro L hLip
      obtain ⟨P, hP0, hP, hψ⟩ := MobiusHeisenberg.Heisenberg.Fourier.Construction.Lipschitz.transfer_lipschitz hQ hW
        (MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.u_coef_bound h1 h2 a hc₀ hβ hda)
        (MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.v_coef_bound h1 h2 b hc₀ hβ hdb)
        (MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.w_coef_bound h1 h2 a b c hc₀ hβ hda hdb hdc)
      have hψ' : LipschitzWith (Real.toNNReal (((1 + 2 + 12 * Real.pi) * (1 + W) ^ 4) * Q ^ 2))
          (fun p : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold => (p.1, p.2.rmul (B p.1)⁻¹)) := by
        apply LipschitzWith.of_dist_le_mul
        intro x y
        have hto : Real.toNNReal P ≤ Real.toNNReal (((1 + 2 + 12 * Real.pi) * (1 + W) ^ 4) * Q ^ 2) := by
          apply Real.toNNReal_le_toNNReal
          nlinarith
        exact (hψ.dist_le_mul x y).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hto) dist_nonneg)
      have hcomp := hLip.comp hψ'
      have hconst : L * Real.toNNReal (((1 + 2 + 12 * Real.pi) * (1 + W) ^ 4) * Q ^ 2) ≤
          ((Real.toNNReal (1 + 2 + 12 * Real.pi) *
              (Real.toNNReal (1 + (∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 1 C c₀ β k))) ^ 4) *
              Real.toNNReal ((GenContFract.of α).dens (n + 1)) ^ 2 * L) := by
        dsimp [W, Q]
        have hA : (0 : ℝ) ≤ 1 + W := by linarith
        have hcst : (0 : ℝ) ≤ 1 + 2 + 12 * Real.pi := by positivity
        have hQ0 : 0 ≤ Q := by linarith
        apply NNReal.coe_le_coe.mp
        simp only [NNReal.coe_mul, NNReal.coe_pow]
        rw [Real.coe_toNNReal _ (by positivity :
            0 ≤ (1 + 2 + 12 * Real.pi) * (1 + W) ^ 4 * Q ^ 2),
          Real.coe_toNNReal _ hcst, Real.coe_toNNReal _ hA, Real.coe_toNNReal _ hQ0]
        rw [mul_comm (L : ℝ)]
      apply LipschitzWith.of_dist_le_mul
      intro x y
      exact (hcomp.dist_le_mul x y).trans
        (mul_le_mul_of_nonneg_right hconst dist_nonneg)

end MobiusHeisenberg.Heisenberg.Fourier.Construction.Assembly
