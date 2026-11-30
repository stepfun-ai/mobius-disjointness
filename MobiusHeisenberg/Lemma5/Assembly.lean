import Mathlib

import MobiusHeisenberg.Defs

open scoped NNReal

namespace MobiusHeisenberg

namespace Heisenberg.Fourier

def group_norm (g : MobiusHeisenberg.Heisenberg.Group) : ℝ := |g.x| + |g.y| + |g.z|

@[simp] theorem rmul_mk (g h : MobiusHeisenberg.Heisenberg.Group) : (MobiusHeisenberg.Heisenberg.Nilmanifold.mk g).rmul h = MobiusHeisenberg.Heisenberg.Nilmanifold.mk (g * h) := rfl

def cocycle_product (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (α : ℝ) : ℕ → UnitAddCircle → MobiusHeisenberg.Heisenberg.Group
  | 0, _ => 1
  | m + 1, t => cocycle_product φ α m t * φ (t + m • (α : UnitAddCircle))

@[simp] theorem coc_prod_zero (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (α : ℝ) (t : UnitAddCircle) :
    cocycle_product φ α 0 t = 1 := rfl

theorem coc_prod_succ (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (α : ℝ) (m : ℕ) (t : UnitAddCircle) :
    cocycle_product φ α (m + 1) t = cocycle_product φ α m t * φ (t + m • (α : UnitAddCircle)) := rfl

/-- Pull back an observable by right translation through `B(t)⁻¹`. -/
def transferred_observable (B : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (F : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → ℂ) :
    UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → ℂ :=
  fun p => F (p.1, p.2.rmul (B p.1)⁻¹)

set_option linter.concreteInstances false

/-- The two translating elements in a right-translation distance estimate are compared by their `ℓ¹` relative size. -/
def right_translation_bound [PseudoMetricSpace MobiusHeisenberg.Heisenberg.Nilmanifold] : Prop :=
  ∀ (y y' : MobiusHeisenberg.Heisenberg.Nilmanifold) (b c : MobiusHeisenberg.Heisenberg.Group),
    dist (y.rmul b) (y'.rmul c) ≤ (1 + |b.x| + |b.y|) * dist y y' + group_norm (b⁻¹ * c)

end Heisenberg.Fourier

end MobiusHeisenberg
