import MobiusHeisenberg.Theorem1.Bridge.Model

import MobiusHeisenberg.Heisenberg.Algebra

import MobiusHeisenberg.Heisenberg.QuotientMetric

open scoped NNReal ENNReal MobiusHeisenberg.Heisenberg.Metric

namespace MobiusHeisenberg

namespace Nilmanifold.HeisenbergModel

def to_mat (u : model_z.group) : Matrix (Fin 5) (Fin 5) ℝ :=
  ((u : (Matrix (Fin 5) (Fin 5) ℝ)ˣ) : Matrix (Fin 5) (Fin 5) ℝ)

@[simp] theorem to_mat_mat_g (s t : ℝ) (g : MobiusHeisenberg.Heisenberg.Group) : to_mat (mat_g s t g) = mat s t g := rfl

def s_of (u : model_z.group) : ℝ := to_mat u 0 3

def t_of (u : model_z.group) : ℝ := to_mat u 0 4

def g_of (u : model_z.group) : MobiusHeisenberg.Heisenberg.Group := ⟨to_mat u 0 1, to_mat u 1 2, to_mat u 0 2⟩

@[simp] theorem s_of_mat_g (s t : ℝ) (g : MobiusHeisenberg.Heisenberg.Group) : s_of (mat_g s t g) = s := by
  rfl

@[simp] theorem t_of_mat_g (s t : ℝ) (g : MobiusHeisenberg.Heisenberg.Group) : t_of (mat_g s t g) = t := by
  rfl

@[simp] theorem g_of_mat_g (s t : ℝ) (g : MobiusHeisenberg.Heisenberg.Group) : g_of (mat_g s t g) = g := by
  rfl

/-- Send `(s,t,g)` to `(Γg⁻¹,s,t)` on `Y × 𝕋²`. -/
noncomputable def xi_g (u : model_z.group) : MobiusHeisenberg.Heisenberg.Nilmanifold × UnitAddCircle × UnitAddCircle :=
  (MobiusHeisenberg.Heisenberg.Nilmanifold.mk (g_of u)⁻¹, ((s_of u : ℝ) : UnitAddCircle), ((t_of u : ℝ) : UnitAddCircle))

theorem xi_g_mat_g (s t : ℝ) (g : MobiusHeisenberg.Heisenberg.Group) :
    xi_g (mat_g s t g) = (MobiusHeisenberg.Heisenberg.Nilmanifold.mk g⁻¹, (s : UnitAddCircle), (t : UnitAddCircle)) := by
  rfl

theorem xi_g_mul_of_mem_upper_bracket (u γ : model_z.group) (hγ : γ ∈ model_z.lattice_group) : xi_g (u * γ) = xi_g u := by
  obtain ⟨s, t, g, rfl⟩ := exists_eq_mat_g u
  obtain ⟨s', t', g', rfl⟩ := exists_eq_mat_g γ
  obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, hg'⟩ := (mat_g_mem_upper_bracket_iff s' t' g').mp hγ
  have ha : ((a : ℝ) : UnitAddCircle) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.intCast_mem_zmultiples_one a)
  have hb : ((b : ℝ) : UnitAddCircle) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.intCast_mem_zmultiples_one b)
  rw [mat_g_mul, xi_g_mat_g, xi_g_mat_g]
  simp only [ AddCircle.coe_add, ha, hb ]
  congr 1
  · apply Quotient.sound
    change (QuotientGroup.rightRel MobiusHeisenberg.Heisenberg.lattice) ((g * g')⁻¹) g⁻¹
    rw [QuotientGroup.rightRel_apply]
    simpa using hg'
  · simp

/-- The lattice-invariant map on quotients induced by `xi_g`. -/
noncomputable def xi (p : model_z.group ⧸ model_z.lattice_group) : MobiusHeisenberg.Heisenberg.Nilmanifold × UnitAddCircle × UnitAddCircle :=
  Quotient.liftOn' p xi_g (by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab
    have hc := xi_g_mul_of_mem_upper_bracket a (a⁻¹ * b) hab
    simpa only [mul_inv_cancel_left] using hc.symm)

@[simp] theorem xi_mk (u : model_z.group) : xi (u : model_z.group ⧸ model_z.lattice_group) = xi_g u := rfl

end Nilmanifold.HeisenbergModel

end MobiusHeisenberg
