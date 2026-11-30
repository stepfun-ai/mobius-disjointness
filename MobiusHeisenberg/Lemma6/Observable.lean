import Mathlib

import MobiusHeisenberg.Defs

import MobiusHeisenberg.Lemma6.Algebra

import MobiusHeisenberg.Lemma6.Bounds

import MobiusHeisenberg.Lemma6.Lipschitz

namespace MobiusHeisenberg

namespace Heisenberg.RationalPeriod.Construction

open Function

/-- Lift a circle cocycle to the real line. -/
def lift (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (t : ℝ) : MobiusHeisenberg.Heisenberg.Group := φ (t : UnitAddCircle)

lemma lift_add_one (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (t : ℝ) : lift φ (t + 1) = lift φ t := by
  simp [lift]

section dc

variable (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (α : ℝ) (Q : ℕ)

lemma d_periodic_right (t : ℝ) : Periodic (d (lift φ) α Q t) 1 := by
  intro s
  exact d_add_one_right (lift φ) α Q t s

/-- View `D_t(s)` as a function of `s ∈ 𝕋`, with real `t`. -/
noncomputable def dc1 (t : ℝ) : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group := (d_periodic_right φ α Q t).lift

lemma dc1_coe (t s : ℝ) : dc1 φ α Q t (s : UnitAddCircle) = d (lift φ) α Q t s := by
  exact (d_periodic_right φ α Q t).lift_coe s

lemma dc1_periodic : Periodic (dc1 φ α Q) 1 := by
  intro t
  funext s
  obtain ⟨v, rfl⟩ := Quotient.exists_rep s
  rw [dc1_coe, dc1_coe]
  exact d_add_one_left (lift φ) (lift_add_one φ) α Q t v

/-- The correction `D_t(s)` as a function of `(t,s) ∈ 𝕋²`. -/
noncomputable def dc : UnitAddCircle → UnitAddCircle → MobiusHeisenberg.Heisenberg.Group := (dc1_periodic φ α Q).lift

end dc

section Obs

variable {Y : Type*} (act : Y → MobiusHeisenberg.Heisenberg.Group → Y) (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (P Q : ℕ)

/-- The observable `F_{P,Q}(y,s,t) = F(t+Ps, y·D_t(s))`. -/
noncomputable def observable (F : UnitAddCircle × Y → ℂ) (p : Y × UnitAddCircle × UnitAddCircle) : ℂ :=
  F (p.2.2 + P • p.2.1, act p.1 (dc φ ((P : ℝ) / Q) Q p.2.2 p.2.1))

end Obs

end Heisenberg.RationalPeriod.Construction

end MobiusHeisenberg
