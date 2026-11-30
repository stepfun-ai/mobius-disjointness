import Mathlib

import MobiusHeisenberg.Defs

open Topology Filter Set

namespace MobiusHeisenberg.Heisenberg

namespace Group

def coord_equiv : Group ≃ ℝ × ℝ × ℝ where
  toFun g := (g.x, g.y, g.z)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem is_inducing_coord : IsInducing (fun g : Group => (g.x, g.y, g.z)) := by
  exact ⟨rfl⟩

def coord_homeomorph : Group ≃ₜ ℝ × ℝ × ℝ :=
  coord_equiv.toHomeomorphOfIsInducing is_inducing_coord

@[simp] theorem coord_homeomorph_apply (g : Group) : coord_homeomorph g = (g.x, g.y, g.z) := rfl

@[simp] theorem coord_homeomorph_symm_apply (p : ℝ × ℝ × ℝ) :
    coord_homeomorph.symm p = ⟨p.1, p.2.1, p.2.2⟩ := rfl

theorem continuous_coord : Continuous (fun g : Group => (g.x, g.y, g.z)) := by
  exact coord_homeomorph.continuous

@[fun_prop] theorem continuous_x : Continuous (fun g : Group => g.x) := by
  exact continuous_coord.fst

@[fun_prop] theorem continuous_y : Continuous (fun g : Group => g.y) := by
  exact continuous_coord.snd.fst

@[fun_prop] theorem continuous_z : Continuous (fun g : Group => g.z) := by
  exact continuous_coord.snd.snd

theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → Group} :
    Continuous f ↔ Continuous (fun a => (f a).x) ∧ Continuous (fun a => (f a).y) ∧
      Continuous (fun a => (f a).z) := by
  constructor
  · intro h
    have hc := continuous_coord.comp h
    exact ⟨hc.fst, hc.snd.fst, hc.snd.snd⟩
  · rintro ⟨hx, hy, hz⟩
    have h := coord_homeomorph.symm.continuous.comp (hx.prodMk (hy.prodMk hz))
    convert h using 1
    funext a
    simp

instance instIsTopologicalGroup : IsTopologicalGroup Group where
  continuous_mul := by
    rw [continuous_iff]
    change Continuous (fun p : Group × Group => (p.1 * p.2).x) ∧
      Continuous (fun p : Group × Group => (p.1 * p.2).y) ∧
      Continuous (fun p : Group × Group => (p.1 * p.2).z)
    refine ⟨?_, ?_, ?_⟩
    · convert (continuous_x.comp continuous_fst).add (continuous_x.comp continuous_snd) using 1
      ext p
      simp [mul_x]
    · convert (continuous_y.comp continuous_fst).add (continuous_y.comp continuous_snd) using 1
      ext p
      simp [mul_y]
    · convert (((continuous_z.comp continuous_fst).add (continuous_z.comp continuous_snd)).add
        ((continuous_x.comp continuous_fst).mul (continuous_y.comp continuous_snd))) using 1
      ext p
      simp [mul_z]
  continuous_inv := by
    rw [continuous_iff]
    exact ⟨continuous_x.neg, continuous_y.neg,
      (continuous_x.mul continuous_y).sub continuous_z⟩

instance instT2Space : T2Space Group := coord_homeomorph.symm.t2Space

instance instLocallyCompactSpace : LocallyCompactSpace Group :=
  coord_homeomorph.isClosedEmbedding.locallyCompactSpace

instance instSecondCountableTopology : SecondCountableTopology Group := coord_homeomorph.secondCountableTopology

end Group

theorem is_closed_lattice : IsClosed (lattice : Set Group) := by
  have hInt (x : ℝ) : (∃ a : ℤ, x = a) ↔ Real.sin (Real.pi * x) = 0 := by
    constructor
    · rintro ⟨a, rfl⟩
      rw [mul_comm, Real.sin_int_mul_pi]
    · intro h
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h
      refine ⟨n, ?_⟩
      exact mul_right_cancel₀ Real.pi_ne_zero ((mul_comm _ _).trans hn.symm)
  have hcx : Continuous (fun g : Group => Real.sin (Real.pi * g.x)) :=
    Real.continuous_sin.comp (continuous_const.mul Group.continuous_x)
  have hcy : Continuous (fun g : Group => Real.sin (Real.pi * g.y)) :=
    Real.continuous_sin.comp (continuous_const.mul Group.continuous_y)
  have hcz : Continuous (fun g : Group => Real.sin (Real.pi * g.z)) :=
    Real.continuous_sin.comp (continuous_const.mul Group.continuous_z)
  have hs : (lattice : Set Group) =
      {g | Real.sin (Real.pi * g.x) = 0 ∧ Real.sin (Real.pi * g.y) = 0 ∧
        Real.sin (Real.pi * g.z) = 0} := by
    ext g
    change (∃ a b c : ℤ, g = ⟨a, b, c⟩) ↔ _
    constructor
    · rintro ⟨a, b, c, rfl⟩
      refine ⟨?_, ?_, ?_⟩ <;> rw [mul_comm, Real.sin_int_mul_pi]
    · rintro ⟨hx, hy, hz⟩
      obtain ⟨a, ha⟩ := (hInt g.x).mpr hx
      obtain ⟨b, hb⟩ := (hInt g.y).mpr hy
      obtain ⟨c, hc⟩ := (hInt g.z).mpr hz
      refine ⟨a, b, c, ?_⟩
      ext <;> assumption
  rw [hs]
  exact (isClosed_eq hcx continuous_const).inter
    ((isClosed_eq hcy continuous_const).inter (isClosed_eq hcz continuous_const))

namespace Nilmanifold

theorem mk_eq_mk_iff_mul_inv_mem {g h : MobiusHeisenberg.Heisenberg.Group} : mk g = mk h ↔ h * g⁻¹ ∈ MobiusHeisenberg.Heisenberg.lattice := by
  change Quotient.mk (QuotientGroup.rightRel MobiusHeisenberg.Heisenberg.lattice) g =
    Quotient.mk (QuotientGroup.rightRel MobiusHeisenberg.Heisenberg.lattice) h ↔ _
  rw [Quotient.eq'', QuotientGroup.rightRel_apply]

private theorem mk_mul_of_mem' {γ : MobiusHeisenberg.Heisenberg.Group} (hγ : γ ∈ MobiusHeisenberg.Heisenberg.lattice) (g : MobiusHeisenberg.Heisenberg.Group) : mk (γ * g) = mk g := by
  apply Quotient.sound
  change QuotientGroup.rightRel MobiusHeisenberg.Heisenberg.lattice (γ * g) g
  rw [QuotientGroup.rightRel_apply]
  simpa using MobiusHeisenberg.Heisenberg.lattice.inv_mem hγ

theorem surjective_mk : Function.Surjective mk := by
  exact Quotient.mk_surjective

theorem is_open_quotient_map_mk : IsOpenQuotientMap mk := by
  refine ⟨surjective_mk, ?_, ?_⟩
  · exact continuous_quot_mk
  · intro U hU
    change IsOpen (Quotient.mk (QuotientGroup.rightRel MobiusHeisenberg.Heisenberg.lattice) '' U)
    change IsOpen (Quotient.mk (QuotientGroup.rightRel MobiusHeisenberg.Heisenberg.lattice) ⁻¹'
      (Quotient.mk (QuotientGroup.rightRel MobiusHeisenberg.Heisenberg.lattice) '' U))
    have heq : Quotient.mk (QuotientGroup.rightRel MobiusHeisenberg.Heisenberg.lattice) ⁻¹'
        (Quotient.mk (QuotientGroup.rightRel MobiusHeisenberg.Heisenberg.lattice) '' U) =
        ⋃ γ : MobiusHeisenberg.Heisenberg.lattice, (fun g : MobiusHeisenberg.Heisenberg.Group => (γ : MobiusHeisenberg.Heisenberg.Group) * g) ⁻¹' U := by
      ext g
      constructor
      · rintro ⟨u, hu, hg⟩
        have hrel : mk u = mk g := hg
        have hm : u * g⁻¹ ∈ MobiusHeisenberg.Heisenberg.lattice := by
          simpa only [mul_inv_rev, inv_inv] using MobiusHeisenberg.Heisenberg.lattice.inv_mem
            (mk_eq_mk_iff_mul_inv_mem.mp hrel)
        refine Set.mem_iUnion.mpr ⟨⟨u * g⁻¹, hm⟩, ?_⟩
        change (u * g⁻¹ : MobiusHeisenberg.Heisenberg.Group) * g ∈ U
        simpa [mul_assoc] using hu
      · intro hg
        obtain ⟨γ, hγ⟩ := Set.mem_iUnion.mp hg
        change (γ : MobiusHeisenberg.Heisenberg.Group) * g ∈ U at hγ
        exact ⟨(γ : MobiusHeisenberg.Heisenberg.Group) * g, hγ, mk_mul_of_mem' γ.property g⟩
    rw [heq]
    exact isOpen_iUnion fun γ => (continuous_const_mul (γ : MobiusHeisenberg.Heisenberg.Group)).isOpen_preimage _ hU

theorem continuous_mk : Continuous mk := by
  exact is_open_quotient_map_mk.continuous

instance instT2Space : T2Space MobiusHeisenberg.Heisenberg.Nilmanifold := by
  rw [t2Space_iff_of_isOpenQuotientMap is_open_quotient_map_mk]
  convert MobiusHeisenberg.Heisenberg.is_closed_lattice.preimage
    (continuous_snd.mul continuous_fst.inv) using 1
  ext q
  exact mk_eq_mk_iff_mul_inv_mem

theorem exists_rep_unit_cube (g : MobiusHeisenberg.Heisenberg.Group) :
    ∃ h : MobiusHeisenberg.Heisenberg.Group, mk h = mk g ∧ h.x ∈ Ico (0:ℝ) 1 ∧ h.y ∈ Ico (0:ℝ) 1 ∧ h.z ∈ Ico (0:ℝ) 1 := by
  let a : ℤ := -⌊g.x⌋
  let b : ℤ := -⌊g.y⌋
  let c : ℤ := -⌊g.z + (a : ℝ) * g.y⌋
  let k : MobiusHeisenberg.Heisenberg.Group := ⟨a, b, c⟩
  have hk : k ∈ MobiusHeisenberg.Heisenberg.lattice := ⟨a, b, c, rfl⟩
  refine ⟨k * g, ?_, ?_, ?_, ?_⟩
  · apply Quotient.sound
    change QuotientGroup.rightRel MobiusHeisenberg.Heisenberg.lattice (k * g) g
    rw [QuotientGroup.rightRel_apply]
    simpa [k] using MobiusHeisenberg.Heisenberg.lattice.inv_mem hk
  · change (a : ℝ) + g.x ∈ Set.Ico (0 : ℝ) 1
    have ha : (a : ℝ) + g.x = Int.fract g.x := by
      dsimp only [a]
      rw [Int.cast_neg, add_comm, ← sub_eq_add_neg]
      exact Int.self_sub_floor g.x
    rw [ha]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  · change (b : ℝ) + g.y ∈ Set.Ico (0 : ℝ) 1
    have hb : (b : ℝ) + g.y = Int.fract g.y := by
      dsimp only [b]
      rw [Int.cast_neg, add_comm, ← sub_eq_add_neg]
      exact Int.self_sub_floor g.y
    rw [hb]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  · change (c : ℝ) + g.z + (a : ℝ) * g.y ∈ Set.Ico (0 : ℝ) 1
    have hc : (c : ℝ) + g.z + (a : ℝ) * g.y =
        Int.fract (g.z + (a : ℝ) * g.y) := by
      calc
        (c : ℝ) + g.z + (a : ℝ) * g.y =
            (c : ℝ) + (g.z + (a : ℝ) * g.y) := by ac_rfl
        _ = Int.fract (g.z + (a : ℝ) * g.y) := by
          dsimp only [c]
          rw [Int.cast_neg]
          calc
            -(⌊g.z + (a : ℝ) * g.y⌋ : ℝ) + (g.z + (a : ℝ) * g.y) =
                (g.z + (a : ℝ) * g.y) - (⌊g.z + (a : ℝ) * g.y⌋ : ℝ) := by
              rw [add_comm, ← sub_eq_add_neg]
            _ = Int.fract (g.z + (a : ℝ) * g.y) :=
              Int.self_sub_floor (g.z + (a : ℝ) * g.y)
    rw [hc]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

def unit_cube : Set MobiusHeisenberg.Heisenberg.Group :=
  MobiusHeisenberg.Heisenberg.Group.coord_homeomorph.symm '' (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)

theorem is_compact_unit_cube : IsCompact unit_cube := by
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image
    MobiusHeisenberg.Heisenberg.Group.coord_homeomorph.symm.continuous

theorem mk_image_unit_cube : mk '' unit_cube = univ := by
  apply Set.eq_univ_of_forall
  intro y
  obtain ⟨g, rfl⟩ := surjective_mk y
  obtain ⟨h, hh, hx, hy, hz⟩ := exists_rep_unit_cube g
  refine ⟨h, ?_, hh⟩
  change h ∈ MobiusHeisenberg.Heisenberg.Group.coord_homeomorph.symm ''
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
  refine ⟨(h.x, h.y, h.z), ?_, ?_⟩
  · exact ⟨⟨hx.1, hx.2.le⟩, ⟨hy.1, hy.2.le⟩, ⟨hz.1, hz.2.le⟩⟩
  · rw [MobiusHeisenberg.Heisenberg.Group.coord_homeomorph_symm_apply]

instance instCompactSpace : CompactSpace MobiusHeisenberg.Heisenberg.Nilmanifold :=
  ⟨mk_image_unit_cube ▸ is_compact_unit_cube.image continuous_mk⟩

instance instSecondCountableTopology : SecondCountableTopology MobiusHeisenberg.Heisenberg.Nilmanifold :=
  is_open_quotient_map_mk.secondCountableTopology

instance instMetrizableSpace : TopologicalSpace.MetrizableSpace MobiusHeisenberg.Heisenberg.Nilmanifold :=
  TopologicalSpace.metrizableSpace_of_t3_secondCountable MobiusHeisenberg.Heisenberg.Nilmanifold

end Nilmanifold

instance instCompactSpaceCircleNilmanifold : CompactSpace (UnitAddCircle × Nilmanifold) := inferInstance

instance instT2SpaceCircleNilmanifold : T2Space (UnitAddCircle × Nilmanifold) := inferInstance

instance instSecondCountableTopologyCircleNilmanifold : SecondCountableTopology (UnitAddCircle × Nilmanifold) := inferInstance

instance instMetrizableSpaceCircleNilmanifold : TopologicalSpace.MetrizableSpace (UnitAddCircle × Nilmanifold) := inferInstance

end MobiusHeisenberg.Heisenberg
