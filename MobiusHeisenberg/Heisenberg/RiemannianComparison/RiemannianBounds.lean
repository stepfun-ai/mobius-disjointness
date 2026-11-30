import MobiusHeisenberg.Defs
import MobiusHeisenberg.External
import MobiusHeisenberg.Heisenberg.Riemannian

open scoped NNReal Topology Matrix
open Set Filter Matrix

namespace MobiusHeisenberg.Heisenberg.Riemannian

/-- The coordinate `ℓ¹` norm on the Lie algebra. -/
noncomputable def l1norm (v : Fin 3 → ℝ) : ℝ := |v 0| + |v 1| + |v 2|

lemma l1norm_nonneg (v : Fin 3 → ℝ) : 0 ≤ l1norm v := by
  unfold l1norm
  positivity

lemma l1norm_eq_zero_iff (v : Fin 3 → ℝ) : l1norm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    change |v 0| + |v 1| + |v 2| = 0 at h
    have h0 : |v 0| = 0 := by
      apply le_antisymm _ (abs_nonneg _)
      calc
        |v 0| ≤ |v 0| + |v 1| + |v 2| := by linarith [abs_nonneg (v 1), abs_nonneg (v 2)]
        _ = 0 := h
    have h1 : |v 1| = 0 := by
      apply le_antisymm _ (abs_nonneg _)
      calc
        |v 1| ≤ |v 0| + |v 1| + |v 2| := by linarith [abs_nonneg (v 0), abs_nonneg (v 2)]
        _ = 0 := h
    have h2 : |v 2| = 0 := by
      apply le_antisymm _ (abs_nonneg _)
      calc
        |v 2| ≤ |v 0| + |v 1| + |v 2| := by linarith [abs_nonneg (v 0), abs_nonneg (v 1)]
        _ = 0 := h
    funext i
    fin_cases i <;> simpa using (abs_eq_zero.mp (by assumption))
  · rintro rfl
    simp [l1norm]

lemma continuous_l1norm : Continuous l1norm := by
  unfold l1norm
  fun_prop

lemma continuous_quad {B : Matrix (Fin 3) (Fin 3) ℝ} :
    Continuous (fun v : Fin 3 → ℝ ↦ v ⬝ᵥ B.mulVec v) := by
  fun_prop

lemma quad_pos {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.PosDef) {v : Fin 3 → ℝ}
    (hv : v ≠ 0) : 0 < v ⬝ᵥ B.mulVec v := by
  simpa using hB.dotProduct_mulVec_pos hv

lemma quad_smul {B : Matrix (Fin 3) (Fin 3) ℝ} (c : ℝ) (v : Fin 3 → ℝ) :
    (c • v) ⬝ᵥ B.mulVec (c • v) = c ^ 2 * (v ⬝ᵥ B.mulVec v) := by
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
  ring

lemma l1norm_smul (c : ℝ) (v : Fin 3 → ℝ) : l1norm (c • v) = |c| * l1norm v := by
  simp [l1norm, abs_mul]
  ring

/-- Positive definiteness gives norm comparison constants with the coordinate `ℓ¹` norm. -/
theorem exists_metric_bounds_aux {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.PosDef) :
    ∃ κ M : ℝ, 0 < κ ∧ 0 < M ∧ MobiusHeisenberg.Heisenberg.Group.MetricBounds B κ M := by
  classical
  let S : Set (Fin 3 → ℝ) := {v | l1norm v = 1}
  have hSclosed : IsClosed S := isClosed_eq continuous_l1norm continuous_const
  have hSsubset : S ⊆ Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Icc (-1 : ℝ) 1) := by
    intro v hv i hi
    have hsum : l1norm v = 1 := hv
    have hle : |v i| ≤ l1norm v := by
      fin_cases i <;> simp [l1norm] at hsum ⊢ <;>
        nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2)]
    rw [hsum] at hle
    exact abs_le.mp hle
  have hScompact : IsCompact S :=
    IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ : Fin 3 ↦ isCompact_Icc) hSclosed hSsubset
  have hSne : S.Nonempty := by
    refine ⟨fun i => if i = 0 then 1 else 0, ?_⟩
    change l1norm (fun i => if i = 0 then 1 else 0) = 1
    norm_num [l1norm]
  obtain ⟨vmin, hvminS, hvmin⟩ := hScompact.exists_isMinOn hSne (continuous_quad.continuousOn)
  have hvminne : vmin ≠ 0 := by
    intro he
    have : l1norm vmin = 0 := by simp [he, l1norm]
    rw [hvminS] at this
    norm_num at this
  let δ : ℝ := vmin ⬝ᵥ B.mulVec vmin
  have hδ : 0 < δ := quad_pos hB hvminne
  have hδle : ∀ v ∈ S, δ ≤ v ⬝ᵥ B.mulVec v := hvmin
  obtain ⟨vmax, hvmaxS, hvmax⟩ := hScompact.exists_isMaxOn hSne (continuous_quad.continuousOn)
  let C : ℝ := vmax ⬝ᵥ B.mulVec vmax
  have hCpos : 0 < C := hδ.trans_le (hvmax hvminS)
  have hqleC : ∀ v ∈ S, v ⬝ᵥ B.mulVec v ≤ C := hvmax
  have hq_le (v : Fin 3 → ℝ) : v ⬝ᵥ B.mulVec v ≤ C * (l1norm v) ^ 2 := by
    by_cases hv : l1norm v = 0
    · have hv0 : v = 0 := (l1norm_eq_zero_iff v).mp hv
      simp [hv0, l1norm]
    · let c : ℝ := l1norm v
      have hc : 0 < c := lt_of_le_of_ne (l1norm_nonneg v) (Ne.symm hv)
      let u : Fin 3 → ℝ := c⁻¹ • v
      have huS : u ∈ S := by
        change l1norm u = 1
        rw [l1norm_smul, abs_inv, abs_of_pos hc]
        field_simp
        rfl
      have huq := hqleC u huS
      have hhom := quad_smul (B := B) c⁻¹ v
      change (c⁻¹ • v) ⬝ᵥ B.mulVec (c⁻¹ • v) = (c⁻¹) ^ 2 * (v ⬝ᵥ B.mulVec v) at hhom
      dsimp [u] at huq
      rw [hhom] at huq
      have hcinv : c ^ 2 * (c⁻¹) ^ 2 = 1 := by field_simp
      have huq' : v ⬝ᵥ B.mulVec v ≤ C * c ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left huq (sq_nonneg c)
        rw [← mul_assoc, hcinv, one_mul] at hmul
        nlinarith
      simpa [c] using huq'
  have hle_q (v : Fin 3 → ℝ) : δ * (l1norm v) ^ 2 ≤ v ⬝ᵥ B.mulVec v := by
    by_cases hv : l1norm v = 0
    · have hv0 : v = 0 := (l1norm_eq_zero_iff v).mp hv
      simp [hv0, l1norm]
    · let c : ℝ := l1norm v
      have hc : 0 < c := lt_of_le_of_ne (l1norm_nonneg v) (Ne.symm hv)
      let u : Fin 3 → ℝ := c⁻¹ • v
      have huS : u ∈ S := by
        change l1norm u = 1
        rw [l1norm_smul, abs_inv, abs_of_pos hc]
        field_simp
        rfl
      have huq := hδle u huS
      have hhom := quad_smul (B := B) c⁻¹ v
      change (c⁻¹ • v) ⬝ᵥ B.mulVec (c⁻¹ • v) = (c⁻¹) ^ 2 * (v ⬝ᵥ B.mulVec v) at hhom
      dsimp [u] at huq
      rw [hhom] at huq
      have hmul := mul_le_mul_of_nonneg_left huq (sq_nonneg c)
      have hcinv : c ^ 2 * (c⁻¹) ^ 2 = 1 := by field_simp
      rw [← mul_assoc, hcinv, one_mul] at hmul
      simpa [c, mul_comm] using hmul
  refine ⟨1 / Real.sqrt δ, Real.sqrt C, by positivity, Real.sqrt_pos.mpr hCpos, ?_, ?_, ?_, ?_⟩
  · exact (one_div_pos.mpr (Real.sqrt_pos.mpr hδ)).le
  · exact (Real.sqrt_nonneg C)
  · intro v
    change l1norm v ≤ (1 / Real.sqrt δ) * MobiusHeisenberg.Heisenberg.Group.bnorm B v
    unfold MobiusHeisenberg.Heisenberg.Group.bnorm
    have hqn : 0 ≤ v ⬝ᵥ B.mulVec v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact (quad_pos hB hv).le
    have hs := Real.sqrt_le_sqrt (hle_q v)
    have hsd : Real.sqrt δ * l1norm v ≤ Real.sqrt (v ⬝ᵥ B.mulVec v) := by
      rw [Real.sqrt_mul hδ.le, Real.sqrt_sq_eq_abs, abs_of_nonneg (l1norm_nonneg v)] at hs
      exact hs
    have hden : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    nlinarith [hsd]
  · intro v
    change MobiusHeisenberg.Heisenberg.Group.bnorm B v ≤ Real.sqrt C * l1norm v
    unfold MobiusHeisenberg.Heisenberg.Group.bnorm
    have hsq := Real.sqrt_le_sqrt (hq_le v)
    rw [Real.sqrt_mul hCpos.le, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (l1norm_nonneg v)] at hsq
    exact hsq

end MobiusHeisenberg.Heisenberg.Riemannian
