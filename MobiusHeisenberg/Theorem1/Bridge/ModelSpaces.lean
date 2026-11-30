import MobiusHeisenberg.Defs
import MobiusHeisenberg.External
import MobiusHeisenberg.Theorem1.Bridge.Model
import MobiusHeisenberg.Theorem1.Bridge.Maps
import MobiusHeisenberg.Theorem1.Bridge.ModelSpaces.Auxiliary

/-! The matrix model of `Y × 𝕋²` as a filtered nilmanifold and the metric comparison for its quotient. -/


section

open Matrix

namespace MobiusHeisenberg

namespace Nilmanifold.HeisenbergModel

theorem mat_g_one : mat_g 0 0 1 = 1 := by
  apply Subtype.ext
  exact mat_u_one

theorem mat_g_zpow (s t : ℝ) (g : MobiusHeisenberg.Heisenberg.Group) (k : ℤ) :
    mat_g s t g ^ k = mat_g (k * s) (k * t) (g ^ k) := by
  induction k using Int.induction_on with
  | zero => simpa using mat_g_one.symm
  | succ n ih =>
      change mat_g s t g ^ ((n : ℤ) + 1) = mat_g (((n + 1 : ℕ) : ℤ) * s) (((n + 1 : ℕ) : ℤ) * t) (g ^ ((n + 1 : ℕ) : ℤ))
      have hn : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
      rw [hn, _root_.zpow_add_one, ih, mat_g_mul]
      congr 1 <;> push_cast <;> ring
  | pred n ih =>
      simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast]
      have hinv : (mat_g s t g)⁻¹ = mat_g (-s) (-t) g⁻¹ := by
        apply inv_eq_of_mul_eq_one_right
        rw [mat_g_mul]
        simp [mat_g_one]
      rw [_root_.zpow_sub_one, ih, hinv, mat_g_mul]
      congr 1
      · push_cast; ring
      · push_cast; ring
      · exact (_root_.zpow_sub_one g (-(n : ℤ))).symm

theorem coe_mat_g_eq_malcev_prod (s t : ℝ) (g : MobiusHeisenberg.Heisenberg.Group) :
    (((mat_g s t g : model_z.group) : (Matrix (Fin 5) (Fin 5) ℝ)ˣ) : Matrix (Fin 5) (Fin 5) ℝ)
      = MobiusHeisenberg.Nilmanifold.malcev_product model_z.X (coords_of s t g) := by
  change mat s t g = MobiusHeisenberg.Nilmanifold.malcev_product model_z.X (coords_of s t g)
  rw [show model_z.X = basis_x from rfl, malcev_prod_basis_x]
  congr 1
  ext <;> simp [coords_of, heis_of]

end Nilmanifold.HeisenbergModel

end MobiusHeisenberg

end

section

open scoped NNReal ENNReal MobiusHeisenberg.Heisenberg.Metric

namespace MobiusHeisenberg

namespace Nilmanifold.HeisenbergModel

theorem edist_xi_le (p q : model_z.group ⧸ model_z.lattice_group) :
    edist (xi p) (xi q) ≤ (3 : ℝ≥0) * ENNReal.ofReal (model_z.quotient_distance p q) := by
  exact Metric.edist_xi_le_aux p q

end Nilmanifold.HeisenbergModel

end MobiusHeisenberg

end
