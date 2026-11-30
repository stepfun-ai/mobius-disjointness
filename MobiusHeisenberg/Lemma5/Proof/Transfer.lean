import MobiusHeisenberg.Lemma5.Proof.Trig

open scoped NNReal Real
open Complex Finset

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer

open MobiusHeisenberg MobiusHeisenberg.Heisenberg.Fourier.Construction MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial

abbrev a_coef (K : ℕ) (a : UnitAddCircle → ℝ) : ℤ →₀ ℂ :=
  MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm (MobiusHeisenberg.Heisenberg.Fourier.Decay.truncation_coefficient K a)

abbrev b_coef (K : ℕ) (b : UnitAddCircle → ℝ) : ℤ →₀ ℂ :=
  MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm (MobiusHeisenberg.Heisenberg.Fourier.Decay.truncation_coefficient K b)

abbrev c_coef (K : ℕ) (c : UnitAddCircle → ℝ) : ℤ →₀ ℂ :=
  MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm (MobiusHeisenberg.Heisenberg.Fourier.Decay.truncation_coefficient K c)

def u_coef (K : ℕ) (a : UnitAddCircle → ℝ) (α : ℝ) : ℤ →₀ ℂ :=
  MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.neg_solve α (a_coef K a))

def v_coef (K : ℕ) (b : UnitAddCircle → ℝ) (α : ℝ) : ℤ →₀ ℂ :=
  MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.neg_solve α (b_coef K b))

def a_mean (K : ℕ) (a : UnitAddCircle → ℝ) : ℝ := (a_coef K a 0).re

def b_mean (K : ℕ) (b : UnitAddCircle → ℝ) : ℝ := (b_coef K b 0).re

def force_coef (K : ℕ) (a b c : UnitAddCircle → ℝ) (α : ℝ) : ℤ →₀ ℂ :=
  c_coef K c + MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.conv (a_coef K a) (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.shift α (v_coef K b α)) -
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.conv (u_coef K a α) (Finsupp.single 0 (b_mean K b : ℂ))

def w_coef (K : ℕ) (a b c : UnitAddCircle → ℝ) (α : ℝ) : ℤ →₀ ℂ :=
  MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.neg_solve α (force_coef K a b c α))

def c_mean (K : ℕ) (a b c : UnitAddCircle → ℝ) (α : ℝ) : ℝ :=
  (force_coef K a b c α 0).re

noncomputable def u (K : ℕ) (a : UnitAddCircle → ℝ) (α : ℝ)
    (t : UnitAddCircle) : ℝ := (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (u_coef K a α) t).re

noncomputable def v (K : ℕ) (b : UnitAddCircle → ℝ) (α : ℝ)
    (t : UnitAddCircle) : ℝ := (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (v_coef K b α) t).re

noncomputable def w (K : ℕ) (a b c : UnitAddCircle → ℝ) (α : ℝ)
    (t : UnitAddCircle) : ℝ := (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (w_coef K a b c α) t).re

noncomputable def bmap (K : ℕ) (a b c : UnitAddCircle → ℝ) (α : ℝ)
    (t : UnitAddCircle) : MobiusHeisenberg.Heisenberg.Group :=
  ⟨u K a α t, v K b α t, w K a b c α t⟩

noncomputable def ck (K : ℕ) (a b c : UnitAddCircle → ℝ) (α : ℝ) : MobiusHeisenberg.Heisenberg.Group :=
  ⟨a_mean K a, b_mean K b, c_mean K a b c α⟩

lemma herm_herm (c : ℤ →₀ ℂ) : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm c) = MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm c := by
  ext k
  simp [MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm, Finsupp.smul_apply, Finsupp.add_apply, MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.cstar_apply, map_add, map_mul, Complex.conj_ofNat]
  ring

lemma a_coef_eval (K : ℕ) (a : UnitAddCircle → ℝ) (t : UnitAddCircle) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (a_coef K a) t = (MobiusHeisenberg.Heisenberg.Fourier.Decay.fourier_truncation K a t : ℂ) :=
  (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.coe_fourier_truncation K a t).symm

lemma b_coef_eval (K : ℕ) (b : UnitAddCircle → ℝ) (t : UnitAddCircle) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (b_coef K b) t = (MobiusHeisenberg.Heisenberg.Fourier.Decay.fourier_truncation K b t : ℂ) :=
  (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.coe_fourier_truncation K b t).symm

lemma c_coef_eval (K : ℕ) (c : UnitAddCircle → ℝ) (t : UnitAddCircle) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (c_coef K c) t = (MobiusHeisenberg.Heisenberg.Fourier.Decay.fourier_truncation K c t : ℂ) :=
  (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.coe_fourier_truncation K c t).symm

lemma u_eval (K : ℕ) (a : UnitAddCircle → ℝ) (α : ℝ) (t : UnitAddCircle) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (u_coef K a α) t = (u K a α t : ℂ) := by
  exact (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.coe_re_eval_t_herm (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.neg_solve α (a_coef K a)) t).symm

lemma v_eval (K : ℕ) (b : UnitAddCircle → ℝ) (α : ℝ) (t : UnitAddCircle) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (v_coef K b α) t = (v K b α t : ℂ) := by
  exact (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.coe_re_eval_t_herm (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.neg_solve α (b_coef K b)) t).symm

lemma w_eval (K : ℕ) (a b c : UnitAddCircle → ℝ) (α : ℝ) (t : UnitAddCircle) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (w_coef K a b c α) t = (w K a b c α t : ℂ) := by
  exact (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.coe_re_eval_t_herm (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.neg_solve α (force_coef K a b c α)) t).symm

lemma a_coef_deg (K : ℕ) (a : UnitAddCircle → ℝ) : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.deg_le (a_coef K a) K :=
  MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.deg_le_herm (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.deg_le_truncation_coefficient K a)

lemma b_coef_deg (K : ℕ) (b : UnitAddCircle → ℝ) : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.deg_le (b_coef K b) K :=
  MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.deg_le_herm (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.deg_le_truncation_coefficient K b)

lemma c_coef_deg (K : ℕ) (c : UnitAddCircle → ℝ) : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.deg_le (c_coef K c) K :=
  MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.deg_le_herm (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.deg_le_truncation_coefficient K c)

lemma u_coef_deg (K : ℕ) (a : UnitAddCircle → ℝ) (α : ℝ) : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.deg_le (u_coef K a α) K :=
  MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.deg_le_herm (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.deg_le_neg_solve α (a_coef_deg K a))

lemma v_coef_deg (K : ℕ) (b : UnitAddCircle → ℝ) (α : ℝ) : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.deg_le (v_coef K b α) K :=
  MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.deg_le_herm (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.deg_le_neg_solve α (b_coef_deg K b))

lemma force_coef_deg (K : ℕ) (a b c : UnitAddCircle → ℝ) (α : ℝ) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.deg_le (force_coef K a b c α) (2 * K) := by
  have hc0 : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.deg_le (Finsupp.single (0 : ℤ) (b_mean K b : ℂ)) 0 := by
    intro k hk
    by_cases hk0 : k = 0
    · subst k
      norm_num at hk
    · simp [Finsupp.single_eq_of_ne hk0]
  have h1 : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.deg_le (c_coef K c) (2 * K) := by
    intro k hk
    exact c_coef_deg K c k (by omega)
  have h2 : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.deg_le (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.conv (a_coef K a) (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.shift α (v_coef K b α))) (2 * K) := by
    intro k hk
    apply MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.deg_le_conv (a_coef_deg K a) (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.deg_le_shift (v_coef_deg K b α) α) k
    omega
  have h3 : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.deg_le (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.conv (u_coef K a α) (Finsupp.single 0 (b_mean K b : ℂ))) (2 * K) := by
    have hh : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.deg_le (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.conv (u_coef K a α) (Finsupp.single 0 (b_mean K b : ℂ))) K := by
      simpa using MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.deg_le_conv (u_coef_deg K a α) hc0
    intro k hk
    exact hh k (by omega)
  intro k hk
  change c_coef K c k + MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.conv (a_coef K a) (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.shift α (v_coef K b α)) k -
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.conv (u_coef K a α) (Finsupp.single 0 (b_mean K b : ℂ)) k = 0
  rw [h1 k hk, h2 k hk, h3 k hk]
  simp

lemma w_coef_deg (K : ℕ) (a b c : UnitAddCircle → ℝ) (α : ℝ) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.deg_le (w_coef K a b c α) (2 * K) :=
  MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.deg_le_herm (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.deg_le_neg_solve α (force_coef_deg K a b c α))

lemma a_coef_bound (K : ℕ) (a : UnitAddCircle → ℝ) {C c β : ℝ}
    (hc : 0 < c) (hβ : 0 < β)
    (hdec : ∀ k : ℤ, ‖fourierCoeff (fun t => (a t : ℂ)) k‖ ≤
      C * Real.exp (-c * |(k : ℝ)| ^ β)) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (a_coef K a) ≤ ∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 1 C c β k :=
  (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.wnorm_herm_le _).trans (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.wnorm_truncation_coefficient_le K a hc hβ hdec)

lemma b_coef_bound (K : ℕ) (b : UnitAddCircle → ℝ) {C c β : ℝ}
    (hc : 0 < c) (hβ : 0 < β)
    (hdec : ∀ k : ℤ, ‖fourierCoeff (fun t => (b t : ℂ)) k‖ ≤
      C * Real.exp (-c * |(k : ℝ)| ^ β)) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (b_coef K b) ≤ ∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 1 C c β k :=
  (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.wnorm_herm_le _).trans (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.wnorm_truncation_coefficient_le K b hc hβ hdec)

lemma c_coef_bound (K : ℕ) (c : UnitAddCircle → ℝ) {C c₀ β : ℝ}
    (hc₀ : 0 < c₀) (hβ : 0 < β)
    (hdec : ∀ k : ℤ, ‖fourierCoeff (fun t => (c t : ℂ)) k‖ ≤
      C * Real.exp (-c₀ * |(k : ℝ)| ^ β)) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (c_coef K c) ≤ ∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 1 C c₀ β k :=
  (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.wnorm_herm_le _).trans (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.wnorm_truncation_coefficient_le K c hc₀ hβ hdec)

lemma u_coef_bound {α : ℝ} {n K : ℕ}
    (h1 : (GenContFract.of α).dens n ≤ 2 * (K : ℝ))
    (h2 : 2 * (K : ℝ) < (GenContFract.of α).dens (n + 1))
    (a : UnitAddCircle → ℝ) {C c β : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hdec : ∀ k : ℤ, ‖fourierCoeff (fun t => (a t : ℂ)) k‖ ≤
      C * Real.exp (-c * |(k : ℝ)| ^ β)) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (u_coef K a α) ≤ (GenContFract.of α).dens (n + 1) *
      (∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 1 C c β k) := by
  have hQ : 0 ≤ (GenContFract.of α).dens (n + 1) := by
    have h0 : (0 : ℝ) ≤ 2 * (K : ℝ) := by positivity
    exact h0.trans h2.le
  unfold u_coef
  exact (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.wnorm_herm_le _).trans ((MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.wnorm_neg_solve α (a_coef K a)).le.trans
    ((MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.wnorm_solve_le h1 h2 (a_coef K a) (a_coef_deg K a) (by omega)).trans
      (mul_le_mul_of_nonneg_left (a_coef_bound K a hc hβ hdec) hQ)))

lemma v_coef_bound {α : ℝ} {n K : ℕ}
    (h1 : (GenContFract.of α).dens n ≤ 2 * (K : ℝ))
    (h2 : 2 * (K : ℝ) < (GenContFract.of α).dens (n + 1))
    (b : UnitAddCircle → ℝ) {C c β : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hdec : ∀ k : ℤ, ‖fourierCoeff (fun t => (b t : ℂ)) k‖ ≤
      C * Real.exp (-c * |(k : ℝ)| ^ β)) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (v_coef K b α) ≤ (GenContFract.of α).dens (n + 1) *
      (∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 1 C c β k) := by
  have hQ : 0 ≤ (GenContFract.of α).dens (n + 1) := by
    have h0 : (0 : ℝ) ≤ 2 * (K : ℝ) := by positivity
    exact h0.trans h2.le
  unfold v_coef
  exact (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.wnorm_herm_le _).trans ((MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.wnorm_neg_solve α (b_coef K b)).le.trans
    ((MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.wnorm_solve_le h1 h2 (b_coef K b) (b_coef_deg K b) (by omega)).trans
      (mul_le_mul_of_nonneg_left (b_coef_bound K b hc hβ hdec) hQ)))

lemma wnorm_single_zero (z : ℂ) : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (Finsupp.single 0 z) = ‖z‖ := by
  classical
  by_cases hz : z = 0
  · simp [hz, MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm]
  · simp [MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm ]

lemma abs_mean_le (c : ℤ →₀ ℂ) : |(c 0).re| ≤ MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm c := by
  by_cases h0 : c 0 = 0
  · simp [h0, MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.wnorm_nonneg]
  · calc
      _ ≤ ‖c 0‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ k ∈ c.support, ‖c k‖ := by
        apply Finset.single_le_sum (fun k hk => norm_nonneg _)
        exact Finsupp.mem_support_iff.mpr h0
      _ ≤ MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm c := MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.sum_norm_le_wnorm c

lemma force_coef_bound {α : ℝ} {n K : ℕ}
    (h1 : (GenContFract.of α).dens n ≤ 2 * (K : ℝ))
    (h2 : 2 * (K : ℝ) < (GenContFract.of α).dens (n + 1))
    (a b c : UnitAddCircle → ℝ) {C c₀ β : ℝ} (hc₀ : 0 < c₀) (hβ : 0 < β)
    (hda : ∀ k : ℤ, ‖fourierCoeff (fun t => (a t : ℂ)) k‖ ≤
      C * Real.exp (-c₀ * |(k : ℝ)| ^ β))
    (hdb : ∀ k : ℤ, ‖fourierCoeff (fun t => (b t : ℂ)) k‖ ≤
      C * Real.exp (-c₀ * |(k : ℝ)| ^ β))
    (hdc : ∀ k : ℤ, ‖fourierCoeff (fun t => (c t : ℂ)) k‖ ≤
      C * Real.exp (-c₀ * |(k : ℝ)| ^ β)) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (force_coef K a b c α) ≤
      (∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 1 C c₀ β k) +
        (2 * (GenContFract.of α).dens (n + 1) *
          (∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 1 C c₀ β k) ^ 2) := by
  let Q := (GenContFract.of α).dens (n + 1)
  let W := ∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 1 C c₀ β k
  have hW : 0 ≤ W := tsum_nonneg (by intro k; unfold MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight; positivity)
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    exact (MobiusHeisenberg.Heisenberg.ContinuedFraction.dens_pos α (n + 1)).le
  have hA := a_coef_bound K a hc₀ hβ hda
  have hB := b_coef_bound K b hc₀ hβ hdb
  have hC := c_coef_bound K c hc₀ hβ hdc
  have hU := u_coef_bound h1 h2 a hc₀ hβ hda
  have hV := v_coef_bound h1 h2 b hc₀ hβ hdb
  have hmean : |(b_coef K b 0).re| ≤ W := (abs_mean_le _).trans hB
  have hn : ‖(b_mean K b : ℂ)‖ ≤ W := by
    simpa only [b_mean, Complex.norm_real, Real.norm_eq_abs] using hmean
  calc
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (force_coef K a b c α) ≤ MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (c_coef K c +
        MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.conv (a_coef K a) (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.shift α (v_coef K b α))) +
      MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.conv (u_coef K a α) (Finsupp.single 0 (b_mean K b : ℂ))) := by
        rw [force_coef]
        exact MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.wnorm_sub_le _ _
    _ ≤ (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (c_coef K c) +
        MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.conv (a_coef K a) (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.shift α (v_coef K b α)))) +
      MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.conv (u_coef K a α) (Finsupp.single 0 (b_mean K b : ℂ))) := by
        exact add_le_add
          (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.wnorm_add_le (c_coef K c) (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.conv (a_coef K a) (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.shift α (v_coef K b α))))
          (le_refl (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.conv (u_coef K a α) (Finsupp.single 0 (b_mean K b : ℂ)))))
    _ ≤ (W + Q * W ^ 2) + Q * W ^ 2 := by
      have hA' : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (a_coef K a) ≤ W := hA
      have hV' : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (v_coef K b α) ≤ Q * W := hV
      have hU' : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (u_coef K a α) ≤ Q * W := hU
      have hn' : ‖(b_mean K b : ℂ)‖ ≤ W := hn
      have h1' : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.conv (a_coef K a) (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.shift α (v_coef K b α))) ≤ Q * W ^ 2 := by
        calc
          _ ≤ MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (a_coef K a) * MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.shift α (v_coef K b α)) := MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.wnorm_conv_le _ _
          _ = MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (a_coef K a) * MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (v_coef K b α) := by rw [MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.wnorm_shift]
          _ ≤ W * (Q * W) := mul_le_mul hA' hV' (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.wnorm_nonneg _) hW
          _ = Q * W ^ 2 := by ring
      have h2' : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.conv (u_coef K a α) (Finsupp.single 0 (b_mean K b : ℂ))) ≤ Q * W ^ 2 := by
        calc
          _ ≤ MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (u_coef K a α) * MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (Finsupp.single 0 (b_mean K b : ℂ)) := MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.wnorm_conv_le _ _
          _ = MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (u_coef K a α) * ‖(b_mean K b : ℂ)‖ := by rw [wnorm_single_zero]
          _ ≤ (Q * W) * W := mul_le_mul hU' hn' (norm_nonneg _) (mul_nonneg hQ hW)
          _ = Q * W ^ 2 := by ring
      exact add_le_add (add_le_add hC h1') h2'
    _ = W + 2 * Q * W ^ 2 := by ring

lemma w_coef_bound {α : ℝ} {n K : ℕ}
    (h1 : (GenContFract.of α).dens n ≤ 2 * (K : ℝ))
    (h2 : 2 * (K : ℝ) < (GenContFract.of α).dens (n + 1))
    (a b c : UnitAddCircle → ℝ) {C c₀ β : ℝ} (hc₀ : 0 < c₀) (hβ : 0 < β)
    (hda : ∀ k : ℤ, ‖fourierCoeff (fun t => (a t : ℂ)) k‖ ≤
      C * Real.exp (-c₀ * |(k : ℝ)| ^ β))
    (hdb : ∀ k : ℤ, ‖fourierCoeff (fun t => (b t : ℂ)) k‖ ≤
      C * Real.exp (-c₀ * |(k : ℝ)| ^ β))
    (hdc : ∀ k : ℤ, ‖fourierCoeff (fun t => (c t : ℂ)) k‖ ≤
      C * Real.exp (-c₀ * |(k : ℝ)| ^ β)) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (w_coef K a b c α) ≤
      (GenContFract.of α).dens (n + 1) *
        ((∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 1 C c₀ β k) +
          2 * (GenContFract.of α).dens (n + 1) *
            (∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 1 C c₀ β k) ^ 2) := by
  have hQ : 0 ≤ (GenContFract.of α).dens (n + 1) := by
    have h0 : (0 : ℝ) ≤ 2 * (K : ℝ) := by positivity
    exact h0.trans h2.le
  unfold w_coef
  exact (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.wnorm_herm_le _).trans ((MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.wnorm_neg_solve α (force_coef K a b c α)).le.trans
    ((MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.wnorm_solve_le h1 h2 _ (force_coef_deg K a b c α) (by omega)).trans
      (mul_le_mul_of_nonneg_left (force_coef_bound h1 h2 a b c hc₀ hβ hda hdb hdc) hQ)))

lemma denominator_condition {α : ℝ} {n K L : ℕ}
    (h1 : (GenContFract.of α).dens n ≤ 2 * (K : ℝ))
    (h2 : 2 * (K : ℝ) < (GenContFract.of α).dens (n + 1))
    (c : ℤ →₀ ℂ) (hc : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.deg_le c L) (hL : L ≤ 2 * K) :
    ∀ k ∈ c.support, k ≠ 0 → MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e (k * α) - 1 ≠ 0 := by
  intro k hk hk0 he
  have hd1 : MobiusHeisenberg.Heisenberg.ContinuedFraction.den α n ≤ 2 * K := by
    have hh := h1
    rw [MobiusHeisenberg.Heisenberg.ContinuedFraction.dens_eq] at hh
    exact_mod_cast hh
  have hd2 : 2 * K < MobiusHeisenberg.Heisenberg.ContinuedFraction.den α (n + 1) := by
    have hh := h2
    rw [MobiusHeisenberg.Heisenberg.ContinuedFraction.dens_eq] at hh
    exact_mod_cast hh
  have hk' : |k| ≤ 2 * (K : ℤ) := by
    have hh := MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.support_abs_le hc hk
    have hLL : (L : ℤ) ≤ 2 * (K : ℤ) := by exact_mod_cast hL
    omega
  have hs := MobiusHeisenberg.Heisenberg.ContinuedFraction.small_divisors hd1 hd2 k hk0 hk'
  change 1 ≤ (MobiusHeisenberg.Heisenberg.ContinuedFraction.den α (n + 1) : ℝ) * ‖MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e (k * α) - 1‖ at hs
  rw [he, norm_zero, mul_zero] at hs
  linarith

lemma u_difference {α : ℝ} {n K : ℕ}
    (h1 : (GenContFract.of α).dens n ≤ 2 * (K : ℝ))
    (h2 : 2 * (K : ℝ) < (GenContFract.of α).dens (n + 1))
    (a : UnitAddCircle → ℝ) (t : UnitAddCircle) :
    u K a α (t + (α : UnitAddCircle)) - u K a α t =
      a_mean K a - MobiusHeisenberg.Heisenberg.Fourier.Decay.fourier_truncation K a t := by
  have hden := denominator_condition h1 h2 (a_coef K a) (a_coef_deg K a) (by omega)
  have hh := MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.eval_t_neg_solve_herm_difference α (a_coef K a) hden t
  have hAre : (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm (a_coef K a)) t).re =
      MobiusHeisenberg.Heisenberg.Fourier.Decay.fourier_truncation K a t := by
    rw [herm_herm, a_coef_eval]
    simp
  rw [hAre] at hh
  unfold u u_coef a_mean
  rw [hh]

lemma v_difference {α : ℝ} {n K : ℕ}
    (h1 : (GenContFract.of α).dens n ≤ 2 * (K : ℝ))
    (h2 : 2 * (K : ℝ) < (GenContFract.of α).dens (n + 1))
    (b : UnitAddCircle → ℝ) (t : UnitAddCircle) :
    v K b α (t + (α : UnitAddCircle)) - v K b α t =
      b_mean K b - MobiusHeisenberg.Heisenberg.Fourier.Decay.fourier_truncation K b t := by
  have hden := denominator_condition h1 h2 (b_coef K b) (b_coef_deg K b) (by omega)
  have hh := MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.eval_t_neg_solve_herm_difference α (b_coef K b) hden t
  have hBre : (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm (b_coef K b)) t).re =
      MobiusHeisenberg.Heisenberg.Fourier.Decay.fourier_truncation K b t := by
    rw [herm_herm, b_coef_eval]
    simp
  rw [hBre] at hh
  unfold v v_coef b_mean
  rw [hh]

lemma force_coef_eval (K : ℕ) (a b c : UnitAddCircle → ℝ) (α : ℝ) (t : UnitAddCircle) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (force_coef K a b c α) t =
      (MobiusHeisenberg.Heisenberg.Fourier.Decay.fourier_truncation K c t : ℂ) +
        (MobiusHeisenberg.Heisenberg.Fourier.Decay.fourier_truncation K a t : ℂ) *
          (v K b α (t + (α : UnitAddCircle)) : ℂ) -
        (u K a α t : ℂ) * (b_mean K b : ℂ) := by
  rw [force_coef, MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.eval_t_sub, MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.eval_t_add, MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.eval_t_conv, MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.eval_t_conv,
    MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.eval_t_shift_at, MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.eval_t_single, fourier_zero, mul_one,
    c_coef_eval, a_coef_eval, v_eval, u_eval]

lemma force_real (K : ℕ) (a b c : UnitAddCircle → ℝ) (α : ℝ) (t : UnitAddCircle) :
    (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (force_coef K a b c α) t).re =
      MobiusHeisenberg.Heisenberg.Fourier.Decay.fourier_truncation K c t +
        MobiusHeisenberg.Heisenberg.Fourier.Decay.fourier_truncation K a t * v K b α (t + (α : UnitAddCircle)) -
        u K a α t * b_mean K b := by
  have h := congrArg Complex.re (force_coef_eval K a b c α t)
  simpa only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, mul_zero, add_zero] using h

lemma w_difference {α : ℝ} {n K : ℕ}
    (h1 : (GenContFract.of α).dens n ≤ 2 * (K : ℝ))
    (h2 : 2 * (K : ℝ) < (GenContFract.of α).dens (n + 1))
    (a b c : UnitAddCircle → ℝ) (t : UnitAddCircle) :
    w K a b c α (t + (α : UnitAddCircle)) - w K a b c α t =
      c_mean K a b c α -
        (MobiusHeisenberg.Heisenberg.Fourier.Decay.fourier_truncation K c t +
          MobiusHeisenberg.Heisenberg.Fourier.Decay.fourier_truncation K a t * v K b α (t + (α : UnitAddCircle)) -
          u K a α t * b_mean K b) := by
  have hden := denominator_condition h1 h2 (force_coef K a b c α)
    (force_coef_deg K a b c α) (by omega)
  have hh := MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.eval_t_neg_solve_herm_difference α (force_coef K a b c α) hden t
  have hF : (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm (force_coef K a b c α)) t).re =
      MobiusHeisenberg.Heisenberg.Fourier.Decay.fourier_truncation K c t +
        MobiusHeisenberg.Heisenberg.Fourier.Decay.fourier_truncation K a t * v K b α (t + (α : UnitAddCircle)) -
        u K a α t * b_mean K b := by
    rw [MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.re_eval_t_herm]
    exact force_real K a b c α t
  rw [hF] at hh
  unfold w w_coef c_mean
  rw [hh]

lemma cocycle_equation {α : ℝ} {n K : ℕ}
    (h1 : (GenContFract.of α).dens n ≤ 2 * (K : ℝ))
    (h2 : 2 * (K : ℝ) < (GenContFract.of α).dens (n + 1))
    (a b c : UnitAddCircle → ℝ) (t : UnitAddCircle) :
    MobiusHeisenberg.Heisenberg.Cocycle.of_components (MobiusHeisenberg.Heisenberg.Fourier.Decay.fourier_truncation K a) (MobiusHeisenberg.Heisenberg.Fourier.Decay.fourier_truncation K b)
        (MobiusHeisenberg.Heisenberg.Fourier.Decay.fourier_truncation K c) t * bmap K a b c α (t + (α : UnitAddCircle)) =
      bmap K a b c α t * ck K a b c α := by
  have hu := u_difference h1 h2 a t
  have hv := v_difference h1 h2 b t
  have hw := w_difference h1 h2 a b c t
  have hf := force_real K a b c α t
  dsimp only [a_mean, b_mean, c_mean] at hu hv hw hf
  apply MobiusHeisenberg.Heisenberg.Group.ext <;>
    simp only [MobiusHeisenberg.Heisenberg.Cocycle.of_components, bmap, ck, MobiusHeisenberg.Heisenberg.Group.mul_x, MobiusHeisenberg.Heisenberg.Group.mul_y, MobiusHeisenberg.Heisenberg.Group.mul_z,
      a_mean, b_mean, c_mean]
  · linarith
  · linarith
  · linarith

lemma u_is_trig_poly {α : ℝ} {n K : ℕ}
    (h1 : (GenContFract.of α).dens n ≤ 2 * (K : ℝ))
    (h2 : 2 * (K : ℝ) < (GenContFract.of α).dens (n + 1))
    (a : UnitAddCircle → ℝ) {C c β : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hdec : ∀ k : ℤ, ‖fourierCoeff (fun t => (a t : ℂ)) k‖ ≤
      C * Real.exp (-c * |(k : ℝ)| ^ β)) :
    MobiusHeisenberg.Heisenberg.Fourier.IsFiniteFourierTrigonometricPolynomial (u K a α) := by
  apply MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.is_trig_poly_of_le (K := K) (M :=
    (GenContFract.of α).dens (n + 1) * ∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 1 C c β k)
  refine ⟨u_coef K a α, u_coef_deg K a α, u_coef_bound h1 h2 a hc hβ hdec, ?_⟩
  intro t
  rw [u_eval]

lemma v_is_trig_poly {α : ℝ} {n K : ℕ}
    (h1 : (GenContFract.of α).dens n ≤ 2 * (K : ℝ))
    (h2 : 2 * (K : ℝ) < (GenContFract.of α).dens (n + 1))
    (b : UnitAddCircle → ℝ) {C c β : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hdec : ∀ k : ℤ, ‖fourierCoeff (fun t => (b t : ℂ)) k‖ ≤
      C * Real.exp (-c * |(k : ℝ)| ^ β)) :
    MobiusHeisenberg.Heisenberg.Fourier.IsFiniteFourierTrigonometricPolynomial (v K b α) := by
  apply MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.is_trig_poly_of_le (K := K) (M :=
    (GenContFract.of α).dens (n + 1) * ∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 1 C c β k)
  refine ⟨v_coef K b α, v_coef_deg K b α, v_coef_bound h1 h2 b hc hβ hdec, ?_⟩
  intro t
  rw [v_eval]

lemma w_is_trig_poly {α : ℝ} {n K : ℕ}
    (h1 : (GenContFract.of α).dens n ≤ 2 * (K : ℝ))
    (h2 : 2 * (K : ℝ) < (GenContFract.of α).dens (n + 1))
    (a b c : UnitAddCircle → ℝ) {C c₀ β : ℝ} (hc₀ : 0 < c₀) (hβ : 0 < β)
    (hda : ∀ k : ℤ, ‖fourierCoeff (fun t => (a t : ℂ)) k‖ ≤
      C * Real.exp (-c₀ * |(k : ℝ)| ^ β))
    (hdb : ∀ k : ℤ, ‖fourierCoeff (fun t => (b t : ℂ)) k‖ ≤
      C * Real.exp (-c₀ * |(k : ℝ)| ^ β))
    (hdc : ∀ k : ℤ, ‖fourierCoeff (fun t => (c t : ℂ)) k‖ ≤
      C * Real.exp (-c₀ * |(k : ℝ)| ^ β)) :
    MobiusHeisenberg.Heisenberg.Fourier.IsFiniteFourierTrigonometricPolynomial (w K a b c α) := by
  apply MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.is_trig_poly_of_le (K := 2 * K) (M :=
    (GenContFract.of α).dens (n + 1) *
      ((∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 1 C c₀ β k) +
        2 * (GenContFract.of α).dens (n + 1) *
          (∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 1 C c₀ β k) ^ 2))
  refine ⟨w_coef K a b c α, w_coef_deg K a b c α,
    w_coef_bound h1 h2 a b c hc₀ hβ hda hdb hdc, ?_⟩
  intro t
  rw [w_eval]

end MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer
