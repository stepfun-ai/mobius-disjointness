import Mathlib

open scoped NNReal

namespace MobiusHeisenberg.Heisenberg.LipschitzApproximation

section Density

variable (X : Type*) [MetricSpace X] [CompactSpace X] (𝕜 : Type*) [RCLike 𝕜]

/-- Lipschitz functions form a scalar star subalgebra of the continuous functions on a compact metric space. -/
def lipschitz_star_subalgebra : StarSubalgebra 𝕜 C(X, 𝕜) where
  carrier := {f | ∃ K : ℝ≥0, LipschitzWith K f}
  mul_mem' := by
    rintro f g ⟨Kf, hf⟩ ⟨Kg, hg⟩
    refine ⟨‖f‖₊ * Kg + ‖g‖₊ * Kf, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    calc
      dist (f x * g x) (f y * g y) = ‖f x * g x - f y * g y‖ := dist_eq_norm _ _
      _ = ‖f x * (g x - g y) + g y * (f x - f y)‖ := by congr 1 <;> ring
      _ ≤ ‖f x * (g x - g y)‖ + ‖g y * (f x - f y)‖ := norm_add_le _ _
      _ = ‖f x‖ * ‖g x - g y‖ + ‖g y‖ * ‖f x - f y‖ := by rw [norm_mul, norm_mul]
      _ = ‖f x‖ * dist (g x) (g y) + ‖g y‖ * dist (f x) (f y) := by
        rw [dist_eq_norm, dist_eq_norm]
      _ ≤ ‖f x‖ * (Kg * dist x y) + ‖g y‖ * (Kf * dist x y) := by
        gcongr
        · exact hg.dist_le_mul x y
        · exact hf.dist_le_mul x y
      _ ≤ ‖f‖ * (Kg * dist x y) + ‖g‖ * (Kf * dist x y) := by
        gcongr <;> first | exact f.norm_coe_le_norm x | exact g.norm_coe_le_norm y
      _ = ((‖f‖₊ * Kg + ‖g‖₊ * Kf : ℝ≥0) : ℝ) * dist x y := by
        push_cast
        ring
  one_mem' := ⟨0, by intro x y; simp⟩
  add_mem' := by
    rintro f g ⟨Kf, hf⟩ ⟨Kg, hg⟩
    refine ⟨Kf + Kg, ?_⟩
    exact hf.add hg
  zero_mem' := ⟨0, by intro x y; simp⟩
  algebraMap_mem' := fun r => ⟨0, by intro x y; simp⟩
  star_mem' := by
    rintro f ⟨Kf, hf⟩
    refine ⟨Kf, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simp only [dist_eq_norm]
    change ‖star (f x) - star (f y)‖ ≤ _
    rw [← star_sub, norm_star]
    simpa only [dist_eq_norm] using hf.dist_le_mul x y

variable {X 𝕜}

theorem mem_lipschitz_star_subalgebra {f : C(X, 𝕜)} :
    f ∈ lipschitz_star_subalgebra X 𝕜 ↔ ∃ K : ℝ≥0, LipschitzWith K f := by
  exact Iff.rfl

end Density

end MobiusHeisenberg.Heisenberg.LipschitzApproximation
