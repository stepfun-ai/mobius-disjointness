import MobiusHeisenberg.Lemma2.Proof.Continuous
import MobiusHeisenberg.Heisenberg.QuotientMetric

open Finset Set
open scoped NNReal ENNReal MobiusHeisenberg.Heisenberg.Metric

namespace MobiusHeisenberg.PeriodicModel.Removal

noncomputable section

local instance : DecidableEq MobiusHeisenberg.Heisenberg.Nilmanifold := Classical.decEq _

lemma floor_grid_close {K : ℕ} (hK : 0 < K) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ⌊a * (K : ℝ)⌋₊ < K ∧ |a - (⌊a * (K : ℝ)⌋₊ : ℝ) / (K : ℝ)| ≤ 1 / (K : ℝ) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hlt : a * (K : ℝ) < (K : ℝ) := by nlinarith
  have hi : ⌊a * (K : ℝ)⌋₊ < K :=
    (Nat.floor_lt (by positivity : 0 ≤ a * (K : ℝ))).mpr hlt
  constructor
  · exact hi
  · have hlo : (⌊a * (K : ℝ)⌋₊ : ℝ) / (K : ℝ) ≤ a := by
      apply (div_le_iff₀ hKr).mpr
      exact_mod_cast Nat.floor_le (by positivity : 0 ≤ a * (K : ℝ))
    have hhi : a < (⌊a * (K : ℝ)⌋₊ : ℝ) / (K : ℝ) + 1 / (K : ℝ) := by
      have h := Nat.lt_floor_add_one (a * (K : ℝ))
      have h' : a * (K : ℝ) < (⌊a * (K : ℝ)⌋₊ : ℝ) + 1 := by exact_mod_cast h
      calc
        a < ((⌊a * (K : ℝ)⌋₊ : ℝ) + 1) / (K : ℝ) := (lt_div_iff₀ hKr).mpr h'
        _ = (⌊a * (K : ℝ)⌋₊ : ℝ) / (K : ℝ) + 1 / (K : ℝ) := by ring
    rw [abs_of_nonneg (by linarith : 0 ≤ a - (⌊a * (K : ℝ)⌋₊ : ℝ) / (K : ℝ))]
    linarith

lemma circle_grid_net (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ T : Finset UnitAddCircle, (T.card : ℝ) ≤ 5 / δ ∧
      ∀ t, ∃ u ∈ T, edist t u ≤ ENNReal.ofReal δ := by
  classical
  let K := ⌈4 / δ⌉₊
  have hK : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hKbound : (K : ℝ) ≤ 5 / δ := by
    have h : (K : ℝ) ≤ 4 / δ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h1 : 1 ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by simpa using hδ1)
    calc
      (K : ℝ) ≤ 4 / δ + 1 := h
      _ ≤ 4 / δ + 1 / δ := add_le_add le_rfl h1
      _ = 5 / δ := by ring
  let T : Finset UnitAddCircle := (Finset.range K).image
    (fun i : ℕ => (((i : ℝ) / (K : ℝ) : ℝ) : UnitAddCircle))
  refine ⟨T, ?_, ?_⟩
  · calc
      (T.card : ℝ) ≤ (K : ℝ) := by
        dsimp [T]
        have hle := Finset.card_image_le
          (s := Finset.range K)
          (f := fun i : ℕ => (((i : ℝ) / (K : ℝ) : ℝ) : UnitAddCircle))
        have hle' : ((Finset.range K).image
            (fun i : ℕ => (((i : ℝ) / (K : ℝ) : ℝ) : UnitAddCircle))).card ≤ K := by
          simpa using hle
        exact_mod_cast hle'
      _ ≤ 5 / δ := hKbound
  · intro t
    obtain ⟨a, ha, hae⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) t
    have hc := floor_grid_close hK ha.1 ha.2
    let i := ⌊a * (K : ℝ)⌋₊
    let u : UnitAddCircle := (((i : ℝ) / (K : ℝ) : ℝ) : UnitAddCircle)
    refine ⟨u, ?_, ?_⟩
    · apply Finset.mem_image.mpr
      exact ⟨i, Finset.mem_range.mpr hc.1, rfl⟩
    · have hstep : 1 / (K : ℝ) ≤ δ / 4 := by
        have h4 : 4 ≤ (K : ℝ) * δ := by
          have hceil := Nat.le_ceil (4 / δ)
          have hceilr : (4 / δ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hceil
          have h := (div_le_iff₀ hδ).mp hceilr
          nlinarith
        apply (div_le_iff₀ hKr).mpr
        nlinarith
      have hdu : dist t u ≤ δ := by
        rw [← hae]
        change dist (a : UnitAddCircle) u ≤ δ
        rw [dist_eq_norm]
        change ‖(a : UnitAddCircle) - (((i : ℝ) / (K : ℝ) : ℝ) : UnitAddCircle)‖ ≤ δ
        rw [← QuotientAddGroup.mk_sub]
        have hn := QuotientAddGroup.norm_mk_le_norm
          (S := AddSubgroup.zmultiples (1 : ℝ)) (m := a - (i : ℝ) / (K : ℝ))
        have hclose : |a - (i : ℝ) / (K : ℝ)| ≤ δ := by
          calc
            |a - (i : ℝ) / (K : ℝ)| ≤ 1 / (K : ℝ) := by
              simpa [i] using hc.2
            _ ≤ δ / 4 := hstep
            _ ≤ δ := by linarith
        simpa [Real.norm_eq_abs] using hn.trans hclose
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal hdu

noncomputable def heis_grid (K : ℕ) : Finset MobiusHeisenberg.Heisenberg.Nilmanifold :=
  ((Finset.range K) ×ˢ (Finset.range K) ×ˢ (Finset.range K)).image
    (fun p : ℕ × ℕ × ℕ => MobiusHeisenberg.Heisenberg.Nilmanifold.mk
      ⟨(p.1 : ℝ) / K, (p.2.1 : ℝ) / K, (p.2.2 : ℝ) / K⟩)

lemma heis_grid_net (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ T : Finset MobiusHeisenberg.Heisenberg.Nilmanifold, (T.card : ℝ) ≤ (5 / δ) ^ 3 ∧
      ∀ y, ∃ u ∈ T, edist y u ≤ ENNReal.ofReal δ := by
  classical
  let K := ⌈4 / δ⌉₊
  have hK : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hKbound : (K : ℝ) ≤ 5 / δ := by
    have h : (K : ℝ) ≤ 4 / δ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h1 : 1 ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by simpa using hδ1)
    calc
      (K : ℝ) ≤ 4 / δ + 1 := h
      _ ≤ 4 / δ + 1 / δ := add_le_add le_rfl h1
      _ = 5 / δ := by ring
  refine ⟨heis_grid K, ?_, ?_⟩
  · calc
      ((heis_grid K).card : ℝ) ≤ (((Finset.range K) ×ˢ (Finset.range K) ×ˢ (Finset.range K)).card : ℝ) := by
        dsimp [heis_grid]
        exact_mod_cast (Finset.card_image_le)
      _ = (K : ℝ) ^ 3 := by simp [pow_succ]; ring
      _ ≤ (5 / δ) ^ 3 := pow_le_pow_left₀ (by positivity) hKbound 3
  · intro y
    obtain ⟨g, rfl⟩ := MobiusHeisenberg.Heisenberg.Nilmanifold.mk_surjective y
    obtain ⟨h, hh, hhx, hhy, hhz⟩ := MobiusHeisenberg.Heisenberg.Nilmanifold.exists_rep_mem_ico (MobiusHeisenberg.Heisenberg.Nilmanifold.mk g)
    have hx := floor_grid_close hK hhx.1 hhx.2
    have hy := floor_grid_close hK hhy.1 hhy.2
    have hz := floor_grid_close hK hhz.1 hhz.2
    let i := ⌊h.x * (K : ℝ)⌋₊
    let j := ⌊h.y * (K : ℝ)⌋₊
    let k := ⌊h.z * (K : ℝ)⌋₊
    let u : MobiusHeisenberg.Heisenberg.Nilmanifold := MobiusHeisenberg.Heisenberg.Nilmanifold.mk ⟨(i : ℝ) / K, (j : ℝ) / K, (k : ℝ) / K⟩
    refine ⟨u, ?_, ?_⟩
    · dsimp [heis_grid]
      apply Finset.mem_image.mpr
      exact ⟨(i, j, k), by simp [i, j, k, Finset.mem_product, Finset.mem_range, hx.1, hy.1, hz.1], rfl⟩
    · have hstep : 1 / (K : ℝ) ≤ δ / 4 := by
        have h4 : 4 ≤ (K : ℝ) * δ := by
          have hceil := Nat.le_ceil (4 / δ)
          have hceilr : (4 / δ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hceil
          have h := (div_le_iff₀ hδ).mp hceilr
          nlinarith
        apply (div_le_iff₀ hKr).mpr
        nlinarith
      let g' : MobiusHeisenberg.Heisenberg.Group := ⟨(i : ℝ) / K, (j : ℝ) / K, (k : ℝ) / K⟩
      have hclose : (MobiusHeisenberg.Heisenberg.Group.nrm (h⁻¹ * g') : ℝ) ≤ δ := by
        rw [MobiusHeisenberg.Heisenberg.Group.coe_nrm, MobiusHeisenberg.Heisenberg.Group.inv_mul_x, MobiusHeisenberg.Heisenberg.Group.inv_mul_y, MobiusHeisenberg.Heisenberg.Group.inv_mul_z]
        have hcx : |(i : ℝ) / K - h.x| ≤ δ / 4 := by
          calc
            |(i : ℝ) / K - h.x| = |h.x - (i : ℝ) / K| := abs_sub_comm _ _
            _ ≤ 1 / (K : ℝ) := by simpa [i] using hx.2
            _ ≤ δ / 4 := hstep
        have hcy : |(j : ℝ) / K - h.y| ≤ δ / 4 := by
          calc
            |(j : ℝ) / K - h.y| = |h.y - (j : ℝ) / K| := abs_sub_comm _ _
            _ ≤ 1 / (K : ℝ) := by simpa [j] using hy.2
            _ ≤ δ / 4 := hstep
        have hcz : |(k : ℝ) / K - h.z| ≤ δ / 4 := by
          calc
            |(k : ℝ) / K - h.z| = |h.z - (k : ℝ) / K| := abs_sub_comm _ _
            _ ≤ 1 / (K : ℝ) := by simpa [k] using hz.2
            _ ≤ δ / 4 := hstep
        have hhxabs : |h.x| ≤ 1 := by
          rw [abs_of_nonneg hhx.1]
          linarith [hhx.2]
        have hz' : |g'.z - h.z - h.x * (g'.y - h.y)| ≤
            |g'.z - h.z| + |h.x| * |g'.y - h.y| := by
          calc
            _ = |(g'.z - h.z) - h.x * (g'.y - h.y)| := rfl
            _ ≤ |g'.z - h.z| + |h.x * (g'.y - h.y)| := abs_sub _ _
            _ = _ := by rw [abs_mul]
        have hprod : |h.x| * |g'.y - h.y| ≤ 1 * |g'.y - h.y| :=
          mul_le_mul_of_nonneg_right hhxabs (abs_nonneg _)
        have hcx' : |g'.x - h.x| ≤ δ / 4 := hcx
        have hcy' : |g'.y - h.y| ≤ δ / 4 := hcy
        have hcz' : |g'.z - h.z| ≤ δ / 4 := hcz
        linarith
      have hdist : dist (MobiusHeisenberg.Heisenberg.Nilmanifold.mk h) u ≤ δ := by
        rw [MobiusHeisenberg.Heisenberg.Metric.dist_heis_nil]
        calc
          (MobiusHeisenberg.Heisenberg.Nilmanifold.ndist (MobiusHeisenberg.Heisenberg.Nilmanifold.mk h) u : ℝ) = (MobiusHeisenberg.Heisenberg.Group.qdist h g' : ℝ) := rfl
          _ ≤ (MobiusHeisenberg.Heisenberg.Group.cdist h g' : ℝ) := by exact_mod_cast MobiusHeisenberg.Heisenberg.Group.qdist_le_cdist h g'
          _ ≤ (MobiusHeisenberg.Heisenberg.Group.nrm (h⁻¹ * g') : ℝ) := by exact_mod_cast MobiusHeisenberg.Heisenberg.Group.cdist_le_nrm h g'
          _ ≤ δ := hclose
      rw [← hh, edist_dist]
      exact ENNReal.ofReal_le_ofReal hdist

lemma has_poly_cover_heis :
    MobiusHeisenberg.PeriodicModel.has_poly_cover (UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold) 625 4 := by
  intro δ hδ hδ1
  obtain ⟨Tc, hTc, hcovc⟩ := circle_grid_net δ hδ hδ1
  obtain ⟨Ty, hTy, hcovy⟩ := heis_grid_net δ hδ hδ1
  let T := Tc ×ˢ Ty
  refine ⟨T, ?_, ?_⟩
  · calc
      (T.card : ℝ) = (Tc.card : ℝ) * (Ty.card : ℝ) := by simp [T, Finset.card_product]
      _ ≤ (5 / δ) * (5 / δ) ^ 3 := by
        exact mul_le_mul hTc hTy (by positivity) (by positivity)
      _ = 625 * δ ^ (-4 : ℝ) := by
        have hδ0 : δ ≠ 0 := ne_of_gt hδ
        field_simp
        have hpow : (δ ^ 4) * (δ ^ 4)⁻¹ = 1 :=
          mul_inv_cancel₀ (pow_ne_zero 4 hδ0)
        norm_num
        nlinarith [hpow]
  · rintro ⟨t, y⟩
    obtain ⟨u, hu, hcu⟩ := hcovc t
    obtain ⟨v, hv, hcv⟩ := hcovy y
    refine ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, ?_⟩
    rw [Prod.edist_eq]
    exact max_le (by simpa using hcu) (by simpa using hcv)

end

end MobiusHeisenberg.PeriodicModel.Removal
