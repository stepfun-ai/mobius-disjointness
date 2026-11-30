import Mathlib

open scoped NNReal ENNReal

namespace MobiusHeisenberg.PeriodicModel

/-- Bounded Lipschitz functions approximate `F` uniformly on `X`. -/
def is_uniform_limit_of_lipschitz {X : Type*} [PseudoEMetricSpace X] (F : X → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (G : X → ℂ) (K : ℝ≥0) (M : ℝ),
    LipschitzWith K G ∧ (∀ x, ‖G x‖ ≤ M) ∧ ∀ x, ‖F x - G x‖ ≤ ε

section

variable (X : Type*) [EMetricSpace X] [CompactSpace X]

lemma lipschitz_with_mul_of_bounded {Y : Type*} [PseudoEMetricSpace Y] {f g : Y → ℂ}
    {Kf Kg Mf Mg : ℝ≥0} (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hMf : ∀ x, ‖f x‖₊ ≤ Mf) (hMg : ∀ x, ‖g x‖₊ ≤ Mg) :
    LipschitzWith (Mf * Kg + Mg * Kf) (fun x => f x * g x) := by
  intro x y
  rw [edist_nndist (f x * g x) (f y * g y), nndist_eq_nnnorm]
  rw [show f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) by ring]
  refine (ENNReal.coe_le_coe.mpr (nnnorm_add_le _ _)).trans ?_
  rw [ENNReal.coe_add, nnnorm_mul, nnnorm_mul, ENNReal.coe_mul,
    ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul]
  have hf' : ((‖f x - f y‖₊ : ℝ≥0) : ℝ≥0∞) ≤ (Kf : ℝ≥0∞) * edist x y := by
    simpa only [edist_nndist, nndist_eq_nnnorm] using hf.edist_le_mul x y
  have hg' : ((‖g x - g y‖₊ : ℝ≥0) : ℝ≥0∞) ≤ (Kg : ℝ≥0∞) * edist x y := by
    simpa only [edist_nndist, nndist_eq_nnnorm] using hg.edist_le_mul x y
  have hMg' : ((‖g x‖₊ : ℝ≥0) : ℝ≥0∞) ≤ (Mg : ℝ≥0∞) :=
    ENNReal.coe_le_coe.mpr (hMg x)
  have hMf' : ((‖f y‖₊ : ℝ≥0) : ℝ≥0∞) ≤ (Mf : ℝ≥0∞) :=
    ENNReal.coe_le_coe.mpr (hMf y)
  calc
    _ ≤ ((Kf : ℝ≥0∞) * edist x y) * (Mg : ℝ≥0∞) +
        (Mf : ℝ≥0∞) * ((Kg : ℝ≥0∞) * edist x y) :=
      add_le_add (mul_le_mul hf' hMg' (by positivity) (by positivity))
        (mul_le_mul hMf' hg' (by positivity) (by positivity))
    _ = _ := by ring

/-- The complex Lipschitz functions form a star subalgebra; compactness supplies boundedness in the product estimate. -/
def lipschitz_star_subalgebra : StarSubalgebra ℂ C(X, ℂ) where
  carrier := {f | ∃ K : ℝ≥0, LipschitzWith K f}
  mul_mem' := by
    rintro f g ⟨Kf, hf⟩ ⟨Kg, hg⟩
    have hfb : ∀ x, ‖(f x)‖₊ ≤ ‖f‖₊ := fun x => f.norm_coe_le_norm x
    have hgb : ∀ x, ‖(g x)‖₊ ≤ ‖g‖₊ := fun x => g.norm_coe_le_norm x
    exact ⟨‖f‖₊ * Kg + ‖g‖₊ * Kf, lipschitz_with_mul_of_bounded hf hg hfb hgb⟩
  one_mem' := ⟨0, by intro x y; simp⟩
  add_mem' := by
    rintro f g ⟨Kf, hf⟩ ⟨Kg, hg⟩
    refine ⟨Kf + Kg, ?_⟩
    exact hf.add hg
  zero_mem' := ⟨0, by intro x y; simp⟩
  algebraMap_mem' := fun r => ⟨0, by intro x y; simp⟩
  star_mem' := by
    rintro f ⟨Kf, hf⟩
    refine ⟨Kf, fun x y => ?_⟩
    have hstar : edist ((star f) x) ((star f) y) = edist (f x) (f y) := by
      simp only [edist_nndist, nndist_eq_nnnorm]
      change ((‖star (f x) - star (f y)‖₊ : ℝ≥0) : ℝ≥0∞) =
        ((‖f x - f y‖₊ : ℝ≥0) : ℝ≥0∞)
      rw [← star_sub, nnnorm_star]
    rw [hstar]
    exact hf x y

end

end MobiusHeisenberg.PeriodicModel
