import MobiusHeisenberg.Lemma5.Proof.Transfer

open scoped NNReal Real
open scoped MobiusHeisenberg.Heisenberg.Metric
open Complex Finset

noncomputable section

namespace MobiusHeisenberg.Heisenberg.Fourier.Construction.Lipschitz

open MobiusHeisenberg MobiusHeisenberg.Heisenberg.Fourier MobiusHeisenberg.Heisenberg.Fourier.Construction MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer

def real_eval (c : ℤ →₀ ℂ) (r : ℝ) : ℝ := (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t c (r : UnitAddCircle)).re

def d_eval (c : ℤ →₀ ℂ) (r : ℝ) : ℂ :=
  ∑ k ∈ c.support, (c k * (2 * Real.pi * Complex.I * (k : ℂ))) *
    fourier k (r : UnitAddCircle)

lemma has_deriv_at_real_eval (c : ℤ →₀ ℂ) (r : ℝ) :
    HasDerivAt (real_eval c) (d_eval c r).re r := by
  have hs : HasDerivAt (fun r : ℝ => ∑ k ∈ c.support,
      c k * fourier k (r : UnitAddCircle))
      (∑ k ∈ c.support, c k *
        (2 * Real.pi * Complex.I * (k : ℂ) * fourier k (r : UnitAddCircle))) r := by
    have h := HasDerivAt.sum (x := r) (u := c.support)
      (A := fun k x => c k * fourier k (x : UnitAddCircle))
      (A' := fun k => c k * (2 * Real.pi * Complex.I * (k : ℂ) * fourier k (r : UnitAddCircle)))
      (by
        intro k hk
        convert (hasDerivAt_fourier 1 k r).const_mul (c k) using 1 ;
          simp only [Complex.ofReal_one ] ; ring)
    convert h using 1
    ext x
    simp only [Finset.sum_apply]
  have hr := (hasDerivAt_const r Complex.reCLM).clm_apply hs
  convert hr using 1 <;> simp only [ d_eval, mul_assoc, Complex.reCLM_apply, zero_apply, zero_add] ; try (ext y; rfl)

lemma norm_d_eval_le (c : ℤ →₀ ℂ) (r : ℝ) :
    ‖d_eval c r‖ ≤ 2 * Real.pi * MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm c := by
  calc
    _ ≤ ∑ k ∈ c.support, ‖(c k * (2 * Real.pi * Complex.I * (k : ℂ))) *
        fourier k (r : UnitAddCircle)‖ := norm_sum_le _ _
    _ = ∑ k ∈ c.support, ‖c k‖ * ‖(2 * Real.pi * Complex.I * (k : ℂ)) ^ 1‖ := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [pow_one, norm_mul, norm_mul]
      have hf : ‖fourier k (r : UnitAddCircle)‖ = 1 := by
        rw [fourier_coe_apply, Complex.norm_exp]
        simp
      rw [hf, mul_one]
    _ ≤ ∑ k ∈ c.support, ‖c k‖ * (2 * Real.pi * (1 + |(k : ℝ)|)) := by
      apply Finset.sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [pow_one] using MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.norm_freq_pow_le k 1
    _ = 2 * Real.pi * MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm c := by
      unfold MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm
      rw [Finsupp.sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring

lemma real_eval_diff_le (c : ℤ →₀ ℂ) (r s : ℝ) :
    |real_eval c r - real_eval c s| ≤ (2 * Real.pi * MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm c) * |r - s| := by
  have hd : ∀ x : ℝ, DifferentiableAt ℝ (real_eval c) x :=
    fun x => (has_deriv_at_real_eval c x).differentiableAt
  have hb : ∀ x ∈ (Set.univ : Set ℝ), ‖deriv (real_eval c) x‖ ≤ 2 * Real.pi * MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm c := by
    intro x hx
    rw [(has_deriv_at_real_eval c x).deriv]
    simpa only [Real.norm_eq_abs] using (Complex.abs_re_le_norm _).trans (norm_d_eval_le c x)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := real_eval c) (s := Set.univ) (C := 2 * Real.pi * MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm c)
    (fun x hx => hd x) hb convex_univ (Set.mem_univ s) (Set.mem_univ r)
  simpa [real_eval, Real.dist_eq, Real.norm_eq_abs] using h

lemma dist_coe_le (r s : ℝ) : dist (r : UnitAddCircle) (s : UnitAddCircle) ≤ |r - s| := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, QuotientAddGroup.norm_mk]
  simpa only [Real.dist_eq, sub_zero] using
    (Metric.infDist_le_dist_of_mem (x := r - s) (y := 0)
      (AddSubgroup.zero_mem (AddSubgroup.zmultiples (1 : ℝ))))

lemma real_eval_dist_le (c : ℤ →₀ ℂ) (t s : UnitAddCircle) :
    dist ((MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t c t).re) ((MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t c s).re) ≤ (2 * Real.pi * MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm c) * dist t s := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective s
  let n := round (1⁻¹ * (r - q))
  have hn : ((n : ℝ) : UnitAddCircle) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨n, by simp⟩
  have hcast : ((q + (n : ℝ) : ℝ) : UnitAddCircle) = (q : UnitAddCircle) := by
    rw [AddCircle.coe_add, hn, add_zero]
  have habs : |r - (q + (n : ℝ))| = dist (r : UnitAddCircle) (q : UnitAddCircle) := by
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq]
    dsimp [n]
    simp only [inv_one, one_mul, mul_one]
    congr 1
    ring
  have hh := real_eval_diff_le c r (q + (n : ℝ))
  unfold real_eval at hh
  rw [hcast, habs] at hh
  rw [Real.dist_eq]
  exact hh

lemma abs_re_eval_t_le (c : ℤ →₀ ℂ) (t : UnitAddCircle) :
    |(MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t c t).re| ≤ MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm c :=
  (Complex.abs_re_le_norm _).trans (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.norm_eval_t_le c t)

lemma gnorm_relative_le (g h : MobiusHeisenberg.Heisenberg.Group) (d dx dy dz M : ℝ)
    (hd : 0 ≤ d) (hdx : 0 ≤ dx) (hdy : 0 ≤ dy) (hdz : 0 ≤ dz)
    (hx : |g.x - h.x| ≤ dx * d) (hy : |g.y - h.y| ≤ dy * d)
    (hz : |g.z - h.z| ≤ dz * d) (hh : |h.y| ≤ M) :
    MobiusHeisenberg.Heisenberg.Fourier.group_norm (g * h⁻¹) ≤ (dx + dy + dz + M * dx) * d := by
  have hz' : |(g * h⁻¹).z| ≤ (dz + M * dx) * d := by
    have he : (g * h⁻¹).z = g.z - h.z - (g.x - h.x) * h.y := by
      simp only [MobiusHeisenberg.Heisenberg.Group.mul_z, MobiusHeisenberg.Heisenberg.Group.inv_z, MobiusHeisenberg.Heisenberg.Group.inv_y]
      ring
    rw [he]
    calc
      _ ≤ |g.z - h.z| + |(g.x - h.x) * h.y| := abs_sub _ _
      _ = |g.z - h.z| + |g.x - h.x| * |h.y| := by rw [abs_mul]
      _ ≤ dz * d + (dx * d) * M :=
        add_le_add hz (mul_le_mul hx hh (abs_nonneg _) (mul_nonneg hdx hd))
      _ = (dz + M * dx) * d := by ring
  unfold MobiusHeisenberg.Heisenberg.Fourier.group_norm
  rw [MobiusHeisenberg.Heisenberg.Group.mul_x, MobiusHeisenberg.Heisenberg.Group.mul_y, MobiusHeisenberg.Heisenberg.Group.mul_z, MobiusHeisenberg.Heisenberg.Group.inv_x, MobiusHeisenberg.Heisenberg.Group.inv_y, MobiusHeisenberg.Heisenberg.Group.inv_z]
  calc
    _ ≤ dx * d + dy * d + (dz + M * dx) * d :=
      add_le_add (add_le_add hx hy) hz'
    _ = (dx + dy + dz + M * dx) * d := by ring

lemma rmul_bound_holds : MobiusHeisenberg.Heisenberg.Fourier.right_translation_bound := by
  intro y y' b c
  rw [MobiusHeisenberg.Heisenberg.Metric.dist_heis_nil, MobiusHeisenberg.Heisenberg.Metric.dist_heis_nil]
  have h := MobiusHeisenberg.Heisenberg.Nilmanifold.ndist_rmul_rmul_le y y' b c
  exact_mod_cast h

lemma transfer_lipschitz {Q W : ℝ} (hQ : 1 ≤ Q) (hW : 0 ≤ W)
    {K : ℕ} {a b c : UnitAddCircle → ℝ} {α : ℝ}
    (hu : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.u_coef K a α) ≤ Q * W)
    (hv : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.v_coef K b α) ≤ Q * W)
    (hw : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.w_coef K a b c α) ≤ Q * (W + 2 * Q * W ^ 2)) :
    ∃ P : ℝ, 0 ≤ P ∧ P ≤ (1 + 2 + 12 * Real.pi) * Q ^ 2 * (1 + W) ^ 4 ∧
      LipschitzWith (Real.toNNReal P)
        (fun p : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold => (p.1, p.2.rmul (MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.bmap K a b c α p.1)⁻¹)) := by
  let MU := Q * W
  let MV := Q * W
  let MW := Q * (W + 2 * Q * W ^ 2)
  let DU := 2 * Real.pi * MU
  let DV := 2 * Real.pi * MV
  let DW := 2 * Real.pi * MW
  let P := 1 + MU + MV + (DU + DV + DW + MV * DU)
  have hMU : ∀ t, |MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.u K a α t| ≤ MU := by
    intro t
    exact (abs_re_eval_t_le (MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.u_coef K a α) t).trans (by simpa [MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.u, MU] using hu)
  have hMV : ∀ t, |MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.v K b α t| ≤ MV := by
    intro t
    exact (abs_re_eval_t_le (MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.v_coef K b α) t).trans (by simpa [MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.v, MV] using hv)
  have hMW : ∀ t, |MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.w K a b c α t| ≤ MW := by
    intro t
    exact (abs_re_eval_t_le (MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.w_coef K a b c α) t).trans (by simpa [MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.w, MW] using hw)
  have hDU (t s : UnitAddCircle) : |MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.u K a α t - MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.u K a α s| ≤ DU * dist t s := by
    have hh := real_eval_dist_le (MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.u_coef K a α) t s
    rw [Real.dist_eq] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by change 2 * Real.pi * MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.u_coef K a α) ≤ DU; dsimp [DU, MU]; nlinarith [Real.pi_pos])
      (dist_nonneg))
  have hDV (t s : UnitAddCircle) : |MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.v K b α t - MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.v K b α s| ≤ DV * dist t s := by
    have hh := real_eval_dist_le (MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.v_coef K b α) t s
    rw [Real.dist_eq] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by change 2 * Real.pi * MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.v_coef K b α) ≤ DV; dsimp [DV, MV]; nlinarith [Real.pi_pos])
      (dist_nonneg))
  have hDW (t s : UnitAddCircle) : |MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.w K a b c α t - MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.w K a b c α s| ≤ DW * dist t s := by
    have hh := real_eval_dist_le (MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.w_coef K a b c α) t s
    rw [Real.dist_eq] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by change 2 * Real.pi * MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.w_coef K a b c α) ≤ DW; dsimp [DW, MW]; nlinarith [Real.pi_pos])
      (dist_nonneg))
  have hP : 0 ≤ P := by dsimp [P, MU, MV, MW, DU, DV, DW]; positivity
  refine ⟨P, hP, ?_, LipschitzWith.of_dist_le_mul ?_⟩
  · have hA : (1 : ℝ) ≤ (1 + W) ^ 4 := one_le_pow₀ (by linarith)
    have hAx : W ≤ (1 + W) ^ 4 := by
      nlinarith [sq_nonneg W, pow_nonneg hW 4]
    have hAx2 : W ^ 2 ≤ (1 + W) ^ 4 := by
      nlinarith [sq_nonneg W, sq_nonneg (1 + W), pow_nonneg hW 4]
    have hq : Q ≤ Q ^ 2 := by nlinarith
    have hq1 : (1 : ℝ) ≤ Q ^ 2 := by nlinarith
    have h1 : (1 : ℝ) ≤ Q ^ 2 * (1 + W) ^ 4 := by
      calc
        (1 : ℝ) = 1 * 1 := by ring
        _ ≤ Q ^ 2 * (1 + W) ^ 4 := mul_le_mul hq1 hA (by positivity) (by positivity)
    have hx : Q * W ≤ Q ^ 2 * (1 + W) ^ 4 :=
      (mul_le_mul hq hAx hW (sq_nonneg Q)).trans_eq (by ring)
    have hx2 : Q ^ 2 * W ^ 2 ≤ Q ^ 2 * (1 + W) ^ 4 :=
      mul_le_mul_of_nonneg_left hAx2 (sq_nonneg Q)
    have hMUx : MU ≤ Q ^ 2 * (1 + W) ^ 4 := hx
    have hMVx : MV ≤ Q ^ 2 * (1 + W) ^ 4 := hx
    have hMWx : MW ≤ Q * (W + 2 * Q * W ^ 2) := le_rfl
    dsimp [P, MU, MV, MW, DU, DV, DW]
    calc
      _ = 1 + (2 + 6 * Real.pi) * (Q * W) + 6 * Real.pi * (Q ^ 2 * W ^ 2) := by ring
      _ ≤ (Q ^ 2 * (1 + W) ^ 4) + (2 + 6 * Real.pi) * (Q ^ 2 * (1 + W) ^ 4) +
          6 * Real.pi * (Q ^ 2 * (1 + W) ^ 4) :=
        add_le_add (add_le_add h1 (mul_le_mul_of_nonneg_left hx (by positivity)))
          (mul_le_mul_of_nonneg_left hx2 (by positivity))
      _ = _ := by ring
  · intro p q
    have hfiber := rmul_bound_holds p.2 q.2 (MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.bmap K a b c α p.1)⁻¹ (MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.bmap K a b c α q.1)⁻¹
    have hxy : (1 + |(MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.bmap K a b c α p.1)⁻¹.x| + |(MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.bmap K a b c α p.1)⁻¹.y|) ≤ 1 + MU + MV := by
      simp only [MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.bmap, MobiusHeisenberg.Heisenberg.Group.inv_x, MobiusHeisenberg.Heisenberg.Group.inv_y, abs_neg]
      nlinarith [hMU p.1, hMV p.1]
    have hrel : MobiusHeisenberg.Heisenberg.Fourier.group_norm ((MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.bmap K a b c α p.1)⁻¹⁻¹ * (MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.bmap K a b c α q.1)⁻¹) ≤
        (DU + DV + DW + MV * DU) * dist p.1 q.1 := by
      simp only [inv_inv]
      exact gnorm_relative_le _ _ _ DU DV DW MV dist_nonneg (by positivity) (by positivity)
        (by positivity) (hDU _ _) (hDV _ _) (hDW _ _) (hMV _)
    have hmax : dist p.1 q.1 ≤ dist p q ∧ dist p.2 q.2 ≤ dist p q := by
      rw [Prod.dist_eq]
      exact ⟨le_max_left _ _, le_max_right _ _⟩
    have hsecond : dist (p.2.rmul (MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.bmap K a b c α p.1)⁻¹)
        (q.2.rmul (MobiusHeisenberg.Heisenberg.Fourier.Construction.Transfer.bmap K a b c α q.1)⁻¹) ≤ P * dist p q := by
      calc
        _ ≤ (1 + MU + MV) * dist p.2 q.2 +
            (DU + DV + DW + MV * DU) * dist p.1 q.1 :=
          hfiber.trans (add_le_add (mul_le_mul_of_nonneg_right hxy dist_nonneg) hrel)
        _ ≤ (1 + MU + MV) * dist p q +
            (DU + DV + DW + MV * DU) * dist p q :=
          add_le_add (mul_le_mul_of_nonneg_left hmax.2 (by positivity))
            (mul_le_mul_of_nonneg_left hmax.1 (by positivity))
        _ = P * dist p q := by dsimp [P]; ring
    rw [Prod.dist_eq, Prod.dist_eq]
    rw [Real.coe_toNNReal _ hP]
    have hQ0 : 0 ≤ Q := by linarith
    have hMU0 : 0 ≤ MU := mul_nonneg hQ0 hW
    have hMV0 : 0 ≤ MV := mul_nonneg hQ0 hW
    have hMW0 : 0 ≤ MW := mul_nonneg hQ0 (by nlinarith [sq_nonneg W])
    have hR : 0 ≤ DU + DV + DW + MV * DU := by
      dsimp [DU, DV, DW]
      positivity
    have hP1 : (1 : ℝ) ≤ P := by
      change (1 : ℝ) ≤ 1 + MU + MV + (DU + DV + DW + MV * DU)
      linarith
    have hcoord : dist p.1 q.1 ≤ P * dist p q := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hP1) (dist_nonneg : 0 ≤ dist p.1 q.1)]
    exact max_le hcoord hsecond

end MobiusHeisenberg.Heisenberg.Fourier.Construction.Lipschitz
