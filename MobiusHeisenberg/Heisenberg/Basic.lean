import Mathlib

import MobiusHeisenberg.Defs

open Finset

open scoped commutatorElement

noncomputable section

namespace MobiusHeisenberg

namespace Heisenberg.Group

@[simp] theorem mk_mul_mk (x y z x' y' z' : ℝ) :
    (⟨x, y, z⟩ : Group) * ⟨x', y', z'⟩ = ⟨x + x', y + y', z + z' + x * y'⟩ := rfl

@[simp] theorem inv_mk (x y z : ℝ) : (⟨x, y, z⟩ : Group)⁻¹ = ⟨-x, -y, x * y - z⟩ := rfl

theorem one_def : (1 : Group) = ⟨0, 0, 0⟩ := rfl

theorem mul_def (g h : Group) : g * h = ⟨g.x + h.x, g.y + h.y, g.z + h.z + g.x * h.y⟩ := rfl

theorem inv_def (g : Group) : g⁻¹ = ⟨-g.x, -g.y, g.x * g.y - g.z⟩ := rfl

@[simp] theorem mk_eta (g : Group) : (⟨g.x, g.y, g.z⟩ : Group) = g := rfl

def ordered_product (f : ℕ → Group) (n : ℕ) : Group := ((List.range n).map f).prod

theorem ordered_product_def (f : ℕ → Group) (n : ℕ) : ordered_product f n = ((List.range n).map f).prod := rfl

@[simp] theorem ordered_product_zero (f : ℕ → Group) : ordered_product f 0 = 1 := rfl

def rpow (g : Group) (s : ℝ) : Group :=
  ⟨s * g.x, s * g.y, s * g.z + (s ^ 2 - s) / 2 * g.x * g.y⟩

@[simp] theorem rpow_x (g : Group) (s : ℝ) : (rpow g s).x = s * g.x := rfl

@[simp] theorem rpow_y (g : Group) (s : ℝ) : (rpow g s).y = s * g.y := rfl

@[simp] theorem rpow_z (g : Group) (s : ℝ) :
    (rpow g s).z = s * g.z + (s ^ 2 - s) / 2 * g.x * g.y := rfl

end Heisenberg.Group

theorem Heisenberg.Lattice.mem_iff {g : Heisenberg.Group} : g ∈ Heisenberg.lattice ↔ ∃ a b c : ℤ, g = ⟨a, b, c⟩ := by
  rfl

namespace Heisenberg.Nilmanifold

@[elab_as_elim]
theorem ind {p : MobiusHeisenberg.Heisenberg.Nilmanifold → Prop} (h : ∀ g : MobiusHeisenberg.Heisenberg.Group, p (mk g)) (y : MobiusHeisenberg.Heisenberg.Nilmanifold) : p y := by
  exact Quotient.inductionOn y h

@[simp] theorem rmul_mk (g h : MobiusHeisenberg.Heisenberg.Group) : (mk g).rmul h = mk (g * h) := rfl

@[simp] theorem rmul_one (y : MobiusHeisenberg.Heisenberg.Nilmanifold) : y.rmul 1 = y := by
  refine Quotient.inductionOn y ?_
  intro g
  change (mk g).rmul 1 = mk g
  rw [rmul_mk, mul_one]

theorem rmul_rmul (y : MobiusHeisenberg.Heisenberg.Nilmanifold) (g h : MobiusHeisenberg.Heisenberg.Group) : (y.rmul g).rmul h = y.rmul (g * h) := by
  refine Quotient.inductionOn y ?_
  intro a
  change ((mk a).rmul g).rmul h = (mk a).rmul (g * h)
  rw [rmul_mk, rmul_mk, rmul_mk, mul_assoc]

@[simp] theorem rmul_rmul_inv (y : MobiusHeisenberg.Heisenberg.Nilmanifold) (g : MobiusHeisenberg.Heisenberg.Group) : (y.rmul g).rmul g⁻¹ = y := by
  rw [rmul_rmul, mul_inv_cancel, rmul_one]

@[simp] theorem rmul_inv_rmul (y : MobiusHeisenberg.Heisenberg.Nilmanifold) (g : MobiusHeisenberg.Heisenberg.Group) : (y.rmul g⁻¹).rmul g = y := by
  rw [rmul_rmul, inv_mul_cancel, rmul_one]

end Heisenberg.Nilmanifold

def Heisenberg.Group.cocycle_product (φ : UnitAddCircle → Heisenberg.Group) (α : ℝ) (m : ℕ) (t : UnitAddCircle) : Heisenberg.Group :=
  Heisenberg.Group.ordered_product (fun j => φ (t + j • (α : UnitAddCircle))) m

theorem Heisenberg.Group.cocycle_product_def (φ : UnitAddCircle → Heisenberg.Group) (α : ℝ) (m : ℕ) (t : UnitAddCircle) :
    Heisenberg.Group.cocycle_product φ α m t =
      ((List.range m).map fun j : ℕ => φ (t + j • (α : UnitAddCircle))).prod := rfl

@[simp] theorem Heisenberg.Group.cocycle_product_zero (φ : UnitAddCircle → Heisenberg.Group) (α : ℝ) (t : UnitAddCircle) :
    Heisenberg.Group.cocycle_product φ α 0 t = 1 := rfl

theorem Heisenberg.Skew.skew_product_apply (φ : UnitAddCircle → Heisenberg.Group) (α : ℝ) (p : UnitAddCircle × Heisenberg.Nilmanifold) :
    Heisenberg.Skew.skew_product φ α p = (p.1 + (α : UnitAddCircle), p.2.rmul (φ p.1)) := rfl

@[simp] theorem Heisenberg.Skew.skew_product_mk (φ : UnitAddCircle → Heisenberg.Group) (α : ℝ) (t : UnitAddCircle) (g : Heisenberg.Group) :
    Heisenberg.Skew.skew_product φ α (t, Heisenberg.Nilmanifold.mk g) = (t + (α : UnitAddCircle), Heisenberg.Nilmanifold.mk (g * φ t)) := rfl

end MobiusHeisenberg
