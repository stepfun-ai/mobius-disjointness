import Mathlib

open Finset

namespace MobiusHeisenberg.PeriodicModel.CharacterMoment

variable {R : Type*} [CommRing R]

section CRT

variable {m n : ℕ} (hmn : m.Coprime n)

noncomputable def crt_fst (χ : DirichletCharacter R (m * n)) : DirichletCharacter R m where
  toFun u := χ ((ZMod.chineseRemainder hmn).symm (u, 1))
  map_one' := by
    have h : ((ZMod.chineseRemainder hmn).symm ((1 : ZMod m), (1 : ZMod n))) = 1 :=
      (ZMod.chineseRemainder hmn).symm.map_one
    rw [h, map_one]
  map_mul' u v := by
    rw [← map_mul, ← map_mul]
    congr 2
    simp [Prod.mul_def]
  map_nonunit' u hu := by
    apply χ.map_nonunit
    intro h
    apply hu
    have hc : IsUnit ((u, 1) : ZMod m × ZMod n) := by
      have := h.map (ZMod.chineseRemainder hmn)
      simpa using this
    exact (Prod.isUnit_iff.mp hc).1

noncomputable def crt_snd (χ : DirichletCharacter R (m * n)) : DirichletCharacter R n where
  toFun v := χ ((ZMod.chineseRemainder hmn).symm (1, v))
  map_one' := by
    have h : ((ZMod.chineseRemainder hmn).symm ((1 : ZMod m), (1 : ZMod n))) = 1 :=
      (ZMod.chineseRemainder hmn).symm.map_one
    rw [h, map_one]
  map_mul' u v := by
    rw [← map_mul, ← map_mul]
    congr 2
    simp [Prod.mul_def]
  map_nonunit' v hv := by
    apply χ.map_nonunit
    intro h
    apply hv
    have hc : IsUnit ((1, v) : ZMod m × ZMod n) := by
      have := h.map (ZMod.chineseRemainder hmn)
      simpa using this
    exact (Prod.isUnit_iff.mp hc).2

lemma crt_fst_apply (χ : DirichletCharacter R (m * n)) (u : ZMod m) :
    crt_fst hmn χ u = χ ((ZMod.chineseRemainder hmn).symm (u, 1)) := rfl

lemma crt_snd_apply (χ : DirichletCharacter R (m * n)) (v : ZMod n) :
    crt_snd hmn χ v = χ ((ZMod.chineseRemainder hmn).symm (1, v)) := rfl

end CRT

end MobiusHeisenberg.PeriodicModel.CharacterMoment
