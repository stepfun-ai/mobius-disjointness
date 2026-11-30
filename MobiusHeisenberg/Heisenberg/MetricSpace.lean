import MobiusHeisenberg.Heisenberg.Metric

import MobiusHeisenberg.Heisenberg.TopologyAndChains

open scoped NNReal

namespace MobiusHeisenberg

namespace Heisenberg.Group

lemma continuous_nrm : Continuous (fun g : Group ↦ (nrm g : ℝ)) := by
  simp only [coe_nrm]
  fun_prop

private lemma nrm_le_mul_coord_dist (g h : Group) :
    (nrm (g⁻¹ * h) : ℝ) ≤
      (3 + |g.x|) * dist (coord_homeomorph h) (coord_homeomorph g) := by
  simp only [coord_homeomorph_apply, Prod.dist_eq, Real.dist_eq, coe_nrm,
    mul_x, mul_y, mul_z, inv_x, inv_y, inv_z]
  have hx : |h.x - g.x| = |-g.x + h.x| := by rw [show h.x - g.x = -g.x + h.x by ring]
  have hy : |h.y - g.y| = |-g.y + h.y| := by rw [show h.y - g.y = -g.y + h.y by ring]
  rw [hx, hy]
  let D : ℝ := max |-g.x + h.x| (max |-g.y + h.y| |h.z - g.z|)
  have hx' : |-g.x + h.x| ≤ D := le_max_left _ _
  have hy' : |-g.y + h.y| ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hz' : |h.z - g.z| ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hzrel : g.x * g.y - g.z + h.z + -g.x * h.y =
      (h.z - g.z) + g.x * (g.y - h.y) := by ring
  rw [hzrel]
  have hztri := abs_add_le (h.z - g.z) (g.x * (g.y - h.y))
  have hzprod : |g.x * (g.y - h.y)| ≤ |g.x| * D := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [abs_sub_comm g.y h.y]
    have heq : -g.y + h.y = h.y - g.y := by ring
    simpa only [heq] using hy'
  have hzbound : |(h.z - g.z) + g.x * (g.y - h.y)| ≤ D + |g.x| * D := by
    linarith only [hztri, hzprod, hz']
  calc
    |-g.x + h.x| + |-g.y + h.y| + |(h.z - g.z) + g.x * (g.y - h.y)|
        ≤ D + D + (D + |g.x| * D) := by
      exact add_le_add (add_le_add hx' hy') hzbound
    _ = (3 + |g.x|) * D := by ring

private lemma coord_dist_le_of_cdist_lt (g h : Group)
    (hh : (cdist g h : ℝ) < 1 / (2 * (1 + |g.x|))) :
    dist (coord_homeomorph h) (coord_homeomorph g) ≤
      2 * (1 + |g.x|) * (cdist g h : ℝ) := by
  have Hz := min_one_abs_z_sub_le g h
  have hC : 0 < 2 * (1 + |g.x|) := by positivity
  have hmin : min 1 |h.z - g.z| < 1 := by
    have hh' : (cdist g h : ℝ) * (2 * (1 + |g.x|)) < 1 :=
      (lt_div_iff₀ hC).mp hh
    nlinarith
  have hzsmall : |h.z - g.z| < 1 := by
    rcases min_lt_iff.mp hmin with H | H
    · norm_num at H
    · exact H
  have hz : |h.z - g.z| ≤ 2 * (1 + |g.x|) * (cdist g h : ℝ) := by
    rwa [min_eq_right hzsmall.le] at Hz
  have hx : |h.x - g.x| ≤ 2 * (1 + |g.x|) * (cdist g h : ℝ) := by
    have H := abs_x_sub_le_cdist g h
    rw [abs_sub_comm g.x h.x] at H
    have hC : 1 ≤ 2 * (1 + |g.x|) := by have := abs_nonneg g.x; linarith
    exact H.trans (le_mul_of_one_le_left (NNReal.coe_nonneg _) hC)
  have hy : |h.y - g.y| ≤ 2 * (1 + |g.x|) * (cdist g h : ℝ) := by
    have H := abs_y_sub_le_cdist g h
    rw [abs_sub_comm g.y h.y] at H
    have hC : 1 ≤ 2 * (1 + |g.x|) := by have := abs_nonneg g.x; linarith
    exact H.trans (le_mul_of_one_le_left (NNReal.coe_nonneg _) hC)
  simpa only [coord_homeomorph_apply, Prod.dist_eq, Real.dist_eq] using
    max_le hx (max_le hy hz)

lemma is_open_iff_cdist (s : Set Group) :
    IsOpen s ↔ ∀ g ∈ s, ∃ ε > (0 : ℝ), ∀ h, (cdist g h : ℝ) < ε → h ∈ s := by
  constructor
  · intro hs g hg
    have hU : IsOpen {p : ℝ × ℝ × ℝ | MobiusHeisenberg.Heisenberg.Group.coord_homeomorph.symm p ∈ s} :=
      MobiusHeisenberg.Heisenberg.Group.coord_homeomorph.symm.continuous.isOpen_preimage s hs
    have hgU : coord_homeomorph g ∈ {p : ℝ × ℝ × ℝ | MobiusHeisenberg.Heisenberg.Group.coord_homeomorph.symm p ∈ s} := by
      simpa using hg
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU (coord_homeomorph g) hgU
    let C : ℝ := 2 * (1 + |g.x|)
    have hC : 0 < C := by dsimp [C]; positivity
    let ε' : ℝ := min ε 1 / (2 * C)
    have hε' : 0 < ε' := by dsimp [ε']; positivity
    refine ⟨ε', hε', ?_⟩
    intro h hh
    have hh' : (cdist g h : ℝ) * (2 * C) < min ε 1 := by
      exact (lt_div_iff₀ (by positivity : 0 < 2 * C)).mp hh
    have hhC : C * (cdist g h : ℝ) < min ε 1 := by nlinarith
    have hlt : (cdist g h : ℝ) < 1 / C := by
      apply (lt_div_iff₀ hC).mpr
      nlinarith [lt_of_lt_of_le hhC (min_le_right ε 1)]
    have hcoord : dist (coord_homeomorph h) (coord_homeomorph g) ≤
        C * (cdist g h : ℝ) := coord_dist_le_of_cdist_lt g h hlt
    have hdist : dist (coord_homeomorph h) (coord_homeomorph g) < ε :=
      hcoord.trans_lt (lt_of_lt_of_le hhC (min_le_left ε 1))
    have hp : coord_homeomorph h ∈ Metric.ball (coord_homeomorph g) ε := hdist
    simpa using hball hp
  · intro hs
    apply MobiusHeisenberg.Heisenberg.Group.coord_homeomorph.symm.isOpen_preimage.mp
    rw [Metric.isOpen_iff]
    intro p hp
    obtain ⟨ε, hε, hεs⟩ := hs (MobiusHeisenberg.Heisenberg.Group.coord_homeomorph.symm p) hp
    let C : ℝ := 3 + |(MobiusHeisenberg.Heisenberg.Group.coord_homeomorph.symm p).x|
    have hC : 0 < C := by dsimp [C]; positivity
    refine ⟨ε / C, by positivity, ?_⟩
    intro q hq
    have hq' : dist (coord_homeomorph (MobiusHeisenberg.Heisenberg.Group.coord_homeomorph.symm q))
        (coord_homeomorph (MobiusHeisenberg.Heisenberg.Group.coord_homeomorph.symm p)) < ε / C := by
      simpa only [Homeomorph.apply_symm_apply, Metric.mem_ball] using hq
    have H : (nrm ((MobiusHeisenberg.Heisenberg.Group.coord_homeomorph.symm p)⁻¹ * MobiusHeisenberg.Heisenberg.Group.coord_homeomorph.symm q) : ℝ) ≤
        C * dist (coord_homeomorph (MobiusHeisenberg.Heisenberg.Group.coord_homeomorph.symm q))
          (coord_homeomorph (MobiusHeisenberg.Heisenberg.Group.coord_homeomorph.symm p)) :=
      nrm_le_mul_coord_dist (MobiusHeisenberg.Heisenberg.Group.coord_homeomorph.symm p) (MobiusHeisenberg.Heisenberg.Group.coord_homeomorph.symm q)
    have hnrm : (nrm ((MobiusHeisenberg.Heisenberg.Group.coord_homeomorph.symm p)⁻¹ * MobiusHeisenberg.Heisenberg.Group.coord_homeomorph.symm q) : ℝ) < ε := by
      apply lt_of_le_of_lt H
      have Hlt := (lt_div_iff₀ hC).mp hq'
      nlinarith
    exact hεs _ (lt_of_le_of_lt (cdist_le_nrm _ _) hnrm)

end Heisenberg.Group

namespace Heisenberg.Nilmanifold

lemma is_open_iff_is_open_preimage_mk (s : Set MobiusHeisenberg.Heisenberg.Nilmanifold) : IsOpen s ↔ IsOpen (mk ⁻¹' s) := by
  exact is_open_quotient_map_mk.isQuotientMap.isOpen_preimage

lemma is_open_iff_ndist (s : Set MobiusHeisenberg.Heisenberg.Nilmanifold) :
    IsOpen s ↔ ∀ y ∈ s, ∃ ε > (0 : ℝ), ∀ y', (ndist y y' : ℝ) < ε → y' ∈ s := by
  constructor
  · intro hs y hy
    obtain ⟨g, rfl⟩ := surjective_mk y
    have hpre : IsOpen (mk ⁻¹' s) := (is_open_iff_is_open_preimage_mk s).mp hs
    have hgpre : g ∈ mk ⁻¹' s := hy
    obtain ⟨ε, hε, hεs⟩ := (MobiusHeisenberg.Heisenberg.Group.is_open_iff_cdist (mk ⁻¹' s)).mp hpre g hgpre
    refine ⟨ε, hε, ?_⟩
    intro y' hy'
    obtain ⟨h, rfl⟩ := surjective_mk y'
    have hy'' : (MobiusHeisenberg.Heisenberg.Group.qdist g h : ℝ) < ε := by
      simpa only [ndist_mk] using hy'
    have hlt : MobiusHeisenberg.Heisenberg.Group.qdist g h < ε.toNNReal := by
      rw [← NNReal.coe_lt_coe]
      simpa only [Real.coe_toNNReal ε hε.le] using hy''
    obtain ⟨γ, hγ⟩ := MobiusHeisenberg.Heisenberg.Group.exists_cdist_lt_of_qdist_lt hlt
    have hcd : MobiusHeisenberg.Heisenberg.Group.cdist g ((γ : MobiusHeisenberg.Heisenberg.Group)⁻¹ * h) = MobiusHeisenberg.Heisenberg.Group.cdist ((γ : MobiusHeisenberg.Heisenberg.Group) * g) h := by
      simpa using (MobiusHeisenberg.Heisenberg.Group.cdist_mul_left (γ : MobiusHeisenberg.Heisenberg.Group) g ((γ : MobiusHeisenberg.Heisenberg.Group)⁻¹ * h)).symm
    have hγR : (MobiusHeisenberg.Heisenberg.Group.cdist ((γ : MobiusHeisenberg.Heisenberg.Group) * g) h : ℝ) < ε := by
      have H := NNReal.coe_lt_coe.mpr hγ
      simpa only [Real.coe_toNNReal ε hε.le] using H
    have hkmem : (γ : MobiusHeisenberg.Heisenberg.Group)⁻¹ * h ∈ mk ⁻¹' s := by
      apply hεs
      rw [hcd]
      exact hγR
    change mk h ∈ s
    rw [show h = (γ : MobiusHeisenberg.Heisenberg.Group) * ((γ : MobiusHeisenberg.Heisenberg.Group)⁻¹ * h) by simp, mk_heis_z_mul]
    exact hkmem
  · intro hs
    apply is_open_iff_is_open_preimage_mk s |>.mpr
    apply MobiusHeisenberg.Heisenberg.Group.is_open_iff_cdist (mk ⁻¹' s) |>.mpr
    intro g hg
    obtain ⟨ε, hε, hεs⟩ := hs (mk g) hg
    refine ⟨ε, hε, ?_⟩
    intro h hh
    apply hεs (mk h)
    change (MobiusHeisenberg.Heisenberg.Group.qdist g h : ℝ) < ε
    have hqc : (MobiusHeisenberg.Heisenberg.Group.qdist g h : ℝ) ≤ (MobiusHeisenberg.Heisenberg.Group.cdist g h : ℝ) := by
      exact_mod_cast MobiusHeisenberg.Heisenberg.Group.qdist_le_cdist g h
    exact hqc.trans_lt hh

/-- The metric structure whose distance is `ndist`, with the quotient topology. -/
@[reducible] noncomputable def metric_space : MetricSpace MobiusHeisenberg.Heisenberg.Nilmanifold :=
  MetricSpace.ofDistTopology (fun y y' ↦ (ndist y y' : ℝ))
    (fun y ↦ by
      change (ndist y y : ℝ) = 0
      rw [ndist_self]
      rfl)
    (fun y y' ↦ by
      change (ndist y y' : ℝ) = (ndist y' y : ℝ)
      rw [ndist_comm])
    (fun y₁ y₂ y₃ ↦ by
      change (ndist y₁ y₃ : ℝ) ≤ (ndist y₁ y₂ : ℝ) + (ndist y₂ y₃ : ℝ)
      exact_mod_cast ndist_triangle y₁ y₂ y₃)
    is_open_iff_ndist
    (fun _ _ hd ↦ ndist_eq_zero_iff.mp (by exact_mod_cast hd : ndist _ _ = 0))

end Heisenberg.Nilmanifold

namespace Heisenberg.Metric

noncomputable scoped instance nilmanifoldMetricSpace : MetricSpace MobiusHeisenberg.Heisenberg.Nilmanifold := MobiusHeisenberg.Heisenberg.Nilmanifold.metric_space

lemma dist_heis_nil (y y' : MobiusHeisenberg.Heisenberg.Nilmanifold) : dist y y' = (MobiusHeisenberg.Heisenberg.Nilmanifold.ndist y y' : ℝ) :=
  rfl

end Heisenberg.Metric

end MobiusHeisenberg
