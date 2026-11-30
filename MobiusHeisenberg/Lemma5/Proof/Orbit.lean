import MobiusHeisenberg.Lemma5.Proof.Tail
import MobiusHeisenberg.Lemma5.Proof.Lipschitz

open scoped NNReal Real
open scoped MobiusHeisenberg.Heisenberg.Metric
open Complex Finset

noncomputable section

namespace MobiusHeisenberg.Heisenberg.Fourier.Construction.Orbit

open MobiusHeisenberg MobiusHeisenberg.Heisenberg.Fourier MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial MobiusHeisenberg.Heisenberg.Fourier.Construction MobiusHeisenberg.Heisenberg.Fourier.Construction.Tail MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier

variable {a b c : UnitAddCircle → ℝ} {C c₀ β : ℝ} {α : ℝ}

lemma coefficient_summable (ha : Continuous a) (hc : 0 < c₀) (hβ : 0 < β)
    (hda : ∀ k : ℤ, ‖fourierCoeff (fun t => (a t : ℂ)) k‖ ≤
      C * Real.exp (-c₀ * |(k : ℝ)| ^ β)) :
    Summable (fourierCoeff (fun t => (a t : ℂ))) :=
  MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.summable_coefficient_of_decay hc hβ hda

lemma original_abs_le (ha : Continuous a) (hc : 0 < c₀) (hβ : 0 < β)
    (hda : ∀ k : ℤ, ‖fourierCoeff (fun t => (a t : ℂ)) k‖ ≤
      C * Real.exp (-c₀ * |(k : ℝ)| ^ β)) (t : UnitAddCircle) :
    |a t| ≤ ∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 1 C c₀ β k := by
  let F : C(UnitAddCircle, ℂ) := ⟨fun u => (a u : ℂ), Complex.continuous_ofReal.comp ha⟩
  have hs := coefficient_summable ha hc hβ hda
  have hsum := hasSum_fourier_series_of_summable (f := F) hs
  have hp := (ContinuousMap.evalCLM ℂ t).hasSum hsum
  have hpf : HasSum (fun k => fourierCoeff (fun u => (a u : ℂ)) k * fourier k t) (a t : ℂ) := by
    simpa [F, smul_eq_mul] using hp
  have hpoint : ∀ k : ℤ, ‖fourierCoeff (fun u => (a u : ℂ)) k * fourier k t‖ ≤
      MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 1 C c₀ β k := by
    intro k
    have hC : 0 ≤ C := by
      have hz : (0 : ℝ) ^ β = 0 := Real.zero_rpow hβ.ne'
      have h := hda 0
      simp only [Int.cast_zero, abs_zero, hz, mul_zero, Real.exp_zero, mul_one] at h
      exact (norm_nonneg _).trans h
    have hf : ‖fourier k t‖ = 1 := by simp [fourier_apply]
    rw [norm_mul, hf, mul_one]
    have hE : 0 ≤ C * Real.exp (-c₀ * |(k : ℝ)| ^ β) := mul_nonneg hC (Real.exp_pos _).le
    have hX : 0 ≤ (1 + |(k : ℝ)|) * (C * Real.exp (-c₀ * |(k : ℝ)| ^ β)) := by positivity
    unfold MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight
    calc
      _ ≤ C * Real.exp (-c₀ * |(k : ℝ)| ^ β) := hda k
      _ ≤ (1 + |(k : ℝ)|) * (C * Real.exp (-c₀ * |(k : ℝ)| ^ β)) := by
        simpa only [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right
          (show (1 : ℝ) ≤ 1 + |(k : ℝ)| by linarith [abs_nonneg (k : ℝ)]) hE
      _ ≤ (2 * Real.pi) * ((1 + |(k : ℝ)|) * (C * Real.exp (-c₀ * |(k : ℝ)| ^ β))) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (show (1 : ℝ) ≤ 2 * Real.pi by linarith [Real.pi_gt_three]) hX
      _ = _ := by rw [abs_of_nonneg hC]; ring
  calc
    |a t| = ‖(a t : ℂ)‖ := by simp
    _ = ‖∑' k : ℤ, fourierCoeff (fun u => (a u : ℂ)) k * fourier k t‖ := by rw [hpf.tsum_eq]
    _ ≤ ∑' k : ℤ, ‖fourierCoeff (fun u => (a u : ℂ)) k * fourier k t‖ :=
      norm_tsum_le_tsum_norm hpf.summable.norm
    _ ≤ ∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 1 C c₀ β k :=
      hpf.summable.norm.tsum_le_tsum hpoint (MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.summable_decay_weight 1 hc hβ)

lemma truncation_abs_le (K : ℕ) (ha : Continuous a) (hc : 0 < c₀) (hβ : 0 < β)
    (hda : ∀ k : ℤ, ‖fourierCoeff (fun t => (a t : ℂ)) k‖ ≤
      C * Real.exp (-c₀ * |(k : ℝ)| ^ β)) (t : UnitAddCircle) :
    |MobiusHeisenberg.Heisenberg.Fourier.truncation K a t| ≤ ∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 1 C c₀ β k := by
  change |(∑ k ∈ Finset.Icc (-(K : ℤ)) K,
    fourierCoeff (fun s => (a s : ℂ)) k * fourier k t).re| ≤ _
  rw [← MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.eval_t_truncation_coefficient]
  exact (Complex.abs_re_le_norm _).trans ((MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.norm_eval_t_le _ t).trans
    (MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial.wnorm_truncation_coefficient_le K a hc hβ hda))

lemma coc_prod_bound (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (M : ℝ)
    (hx : ∀ t, |(φ t).x| ≤ M) (hy : ∀ t, |(φ t).y| ≤ M) (m : ℕ) (t : UnitAddCircle) :
    |(MobiusHeisenberg.Heisenberg.Fourier.cocycle_product φ α m t).x| ≤ (m : ℝ) * M ∧
      |(MobiusHeisenberg.Heisenberg.Fourier.cocycle_product φ α m t).y| ≤ (m : ℝ) * M := by
  induction m generalizing t with
  | zero => simp [MobiusHeisenberg.Heisenberg.Fourier.cocycle_product]
  | succ m ih =>
    have h := ih t
    simp only [MobiusHeisenberg.Heisenberg.Fourier.coc_prod_succ, MobiusHeisenberg.Heisenberg.Group.mul_x, MobiusHeisenberg.Heisenberg.Group.mul_y]
    constructor
    · calc
        _ ≤ |(MobiusHeisenberg.Heisenberg.Fourier.cocycle_product φ α m t).x| + |(φ (t + m • (α : UnitAddCircle))).x| := abs_add_le _ _
        _ ≤ (m : ℝ) * M + M := add_le_add h.1 (hx _)
        _ = ((m + 1 : ℕ) : ℝ) * M := by push_cast; ring
    · calc
        _ ≤ |(MobiusHeisenberg.Heisenberg.Fourier.cocycle_product φ α m t).y| + |(φ (t + m • (α : UnitAddCircle))).y| := abs_add_le _ _
        _ ≤ (m : ℝ) * M + M := add_le_add h.2 (hy _)
        _ = ((m + 1 : ℕ) : ℝ) * M := by push_cast; ring

lemma coc_prod_diff (φ ψ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (M δ : ℝ)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hxφ : ∀ t, |(φ t).x| ≤ M) (hyφ : ∀ t, |(φ t).y| ≤ M)
    (hxψ : ∀ t, |(ψ t).x| ≤ M) (hyψ : ∀ t, |(ψ t).y| ≤ M)
    (hdx : ∀ t, |(φ t).x - (ψ t).x| ≤ δ)
    (hdy : ∀ t, |(φ t).y - (ψ t).y| ≤ δ)
    (hdz : ∀ t, |(φ t).z - (ψ t).z| ≤ δ) (m : ℕ) (t : UnitAddCircle) :
    |(MobiusHeisenberg.Heisenberg.Fourier.cocycle_product φ α m t).x - (MobiusHeisenberg.Heisenberg.Fourier.cocycle_product ψ α m t).x| ≤ (m : ℝ) * δ ∧
    |(MobiusHeisenberg.Heisenberg.Fourier.cocycle_product φ α m t).y - (MobiusHeisenberg.Heisenberg.Fourier.cocycle_product ψ α m t).y| ≤ (m : ℝ) * δ ∧
    |(MobiusHeisenberg.Heisenberg.Fourier.cocycle_product φ α m t).z - (MobiusHeisenberg.Heisenberg.Fourier.cocycle_product ψ α m t).z| ≤ ((m : ℝ) + M * (m : ℝ) * ((m : ℝ) + 1)) * δ := by
  induction m generalizing t with
  | zero => simp [MobiusHeisenberg.Heisenberg.Fourier.cocycle_product]
  | succ m ih =>
    let s := t + m • (α : UnitAddCircle)
    have hi := ih t
    have hQ := coc_prod_bound (α := α) ψ M hxψ hyψ m t
    have hprod : |(MobiusHeisenberg.Heisenberg.Fourier.cocycle_product φ α m t).x * (φ s).y - (MobiusHeisenberg.Heisenberg.Fourier.cocycle_product ψ α m t).x * (ψ s).y| ≤
        2 * (m : ℝ) * M * δ := by
      calc
        _ = |((MobiusHeisenberg.Heisenberg.Fourier.cocycle_product φ α m t).x - (MobiusHeisenberg.Heisenberg.Fourier.cocycle_product ψ α m t).x) * (φ s).y +
            (MobiusHeisenberg.Heisenberg.Fourier.cocycle_product ψ α m t).x * ((φ s).y - (ψ s).y)| := by congr 1; ring
        _ ≤ |((MobiusHeisenberg.Heisenberg.Fourier.cocycle_product φ α m t).x - (MobiusHeisenberg.Heisenberg.Fourier.cocycle_product ψ α m t).x) * (φ s).y| +
            |(MobiusHeisenberg.Heisenberg.Fourier.cocycle_product ψ α m t).x * ((φ s).y - (ψ s).y)| := abs_add_le _ _
        _ = |(MobiusHeisenberg.Heisenberg.Fourier.cocycle_product φ α m t).x - (MobiusHeisenberg.Heisenberg.Fourier.cocycle_product ψ α m t).x| * |(φ s).y| +
            |(MobiusHeisenberg.Heisenberg.Fourier.cocycle_product ψ α m t).x| * |(φ s).y - (ψ s).y| := by rw [abs_mul, abs_mul]
        _ ≤ ((m : ℝ) * δ) * M + ((m : ℝ) * M) * δ := add_le_add
          (mul_le_mul hi.1 (hyφ s) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg m) hδ))
          (mul_le_mul hQ.1 (hdy s) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg m) hM))
        _ = 2 * (m : ℝ) * M * δ := by ring
    simp only [MobiusHeisenberg.Heisenberg.Fourier.coc_prod_succ, MobiusHeisenberg.Heisenberg.Group.mul_x, MobiusHeisenberg.Heisenberg.Group.mul_y, MobiusHeisenberg.Heisenberg.Group.mul_z]
    constructor
    · calc
        _ = |((MobiusHeisenberg.Heisenberg.Fourier.cocycle_product φ α m t).x - (MobiusHeisenberg.Heisenberg.Fourier.cocycle_product ψ α m t).x) + ((φ s).x - (ψ s).x)| := by
          congr 1; dsimp [s]; ring_nf
        _ ≤ |(MobiusHeisenberg.Heisenberg.Fourier.cocycle_product φ α m t).x - (MobiusHeisenberg.Heisenberg.Fourier.cocycle_product ψ α m t).x| + |(φ s).x - (ψ s).x| := abs_add_le _ _
        _ ≤ (m : ℝ) * δ + δ := add_le_add hi.1 (hdx s)
        _ = ((m + 1 : ℕ) : ℝ) * δ := by push_cast; ring
    constructor
    · calc
        _ = |((MobiusHeisenberg.Heisenberg.Fourier.cocycle_product φ α m t).y - (MobiusHeisenberg.Heisenberg.Fourier.cocycle_product ψ α m t).y) + ((φ s).y - (ψ s).y)| := by
          congr 1; dsimp [s]; ring_nf
        _ ≤ |(MobiusHeisenberg.Heisenberg.Fourier.cocycle_product φ α m t).y - (MobiusHeisenberg.Heisenberg.Fourier.cocycle_product ψ α m t).y| + |(φ s).y - (ψ s).y| := abs_add_le _ _
        _ ≤ (m : ℝ) * δ + δ := add_le_add hi.2.1 (hdy s)
        _ = ((m + 1 : ℕ) : ℝ) * δ := by push_cast; ring
    · calc
        _ = |((MobiusHeisenberg.Heisenberg.Fourier.cocycle_product φ α m t).z - (MobiusHeisenberg.Heisenberg.Fourier.cocycle_product ψ α m t).z) +
            (((φ s).z - (ψ s).z) +
              ((MobiusHeisenberg.Heisenberg.Fourier.cocycle_product φ α m t).x * (φ s).y - (MobiusHeisenberg.Heisenberg.Fourier.cocycle_product ψ α m t).x * (ψ s).y))| := by
          congr 1
          dsimp [s]
          ring
        _ ≤ |(MobiusHeisenberg.Heisenberg.Fourier.cocycle_product φ α m t).z - (MobiusHeisenberg.Heisenberg.Fourier.cocycle_product ψ α m t).z| +
            |((φ s).z - (ψ s).z) +
              ((MobiusHeisenberg.Heisenberg.Fourier.cocycle_product φ α m t).x * (φ s).y - (MobiusHeisenberg.Heisenberg.Fourier.cocycle_product ψ α m t).x * (ψ s).y)| := abs_add_le _ _
        _ ≤ |(MobiusHeisenberg.Heisenberg.Fourier.cocycle_product φ α m t).z - (MobiusHeisenberg.Heisenberg.Fourier.cocycle_product ψ α m t).z| +
            (|(φ s).z - (ψ s).z| +
              |(MobiusHeisenberg.Heisenberg.Fourier.cocycle_product φ α m t).x * (φ s).y - (MobiusHeisenberg.Heisenberg.Fourier.cocycle_product ψ α m t).x * (ψ s).y|) :=
          add_le_add le_rfl (abs_add_le _ _)
        _ ≤ ((m : ℝ) + M * (m : ℝ) * ((m : ℝ) + 1)) * δ +
            (δ + 2 * (m : ℝ) * M * δ) := add_le_add hi.2.2 (add_le_add (hdz s) hprod)
        _ ≤ (((m + 1 : ℕ) : ℝ) + M * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)) * δ := by
          push_cast
          ring_nf
          nlinarith [mul_nonneg hM hδ]

lemma gnorm_inv_mul_le (g h : MobiusHeisenberg.Heisenberg.Group) (d dx dy dz M : ℝ)
    (hdx : 0 ≤ dx) (hdy : 0 ≤ dy) (hdz : 0 ≤ dz) (hM : 0 ≤ M)
    (hx : |g.x - h.x| ≤ dx * d) (hy : |g.y - h.y| ≤ dy * d)
    (hz : |g.z - h.z| ≤ dz * d) (hg : |g.x| ≤ M) :
    MobiusHeisenberg.Heisenberg.Fourier.group_norm (g⁻¹ * h) ≤ (dx + dy + dz + M * dy) * d := by
  have hz' : |(g⁻¹ * h).z| ≤ (dz + M * dy) * d := by
    have he : (g⁻¹ * h).z = h.z - g.z + g.x * (g.y - h.y) := by
      simp only [MobiusHeisenberg.Heisenberg.Group.mul_z, MobiusHeisenberg.Heisenberg.Group.inv_z, MobiusHeisenberg.Heisenberg.Group.inv_x]
      ring
    rw [he]
    calc
      _ ≤ |h.z - g.z| + |g.x * (g.y - h.y)| := abs_add_le _ _
      _ = |g.z - h.z| + |g.x| * |g.y - h.y| := by rw [abs_mul, abs_sub_comm h.z g.z]
      _ ≤ dz * d + M * (dy * d) :=
        add_le_add (by simpa only [abs_sub_comm] using hz)
          ((mul_le_mul hg hy (abs_nonneg _) hM).trans_eq (by ring))
      _ = (dz + M * dy) * d := by ring
  unfold MobiusHeisenberg.Heisenberg.Fourier.group_norm
  rw [MobiusHeisenberg.Heisenberg.Group.mul_x, MobiusHeisenberg.Heisenberg.Group.mul_y, MobiusHeisenberg.Heisenberg.Group.inv_x, MobiusHeisenberg.Heisenberg.Group.inv_y]
  change |-g.x + h.x| + |-g.y + h.y| + |(g⁻¹ * h).z| ≤ _
  rw [show -g.x + h.x = h.x - g.x by ring, show -g.y + h.y = h.y - g.y by ring,
    abs_sub_comm h.x g.x, abs_sub_comm h.y g.y]
  calc
    _ ≤ dx * d + dy * d + (dz + M * dy) * d :=
      add_le_add (add_le_add hx hy) hz'
    _ = (dx + dy + dz + M * dy) * d := by ring

noncomputable def orbit_constant (C c₀ β : ℝ) : ℝ :=
  2 * ((27 + 21 * (∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 1 C c₀ β k)) *
    (∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 0 C (c₀ / 2) β k))

lemma orbit_constant_nonneg (C c₀ β : ℝ) : 0 ≤ orbit_constant C c₀ β := by
  have h1 : 0 ≤ ∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 1 C c₀ β k :=
    tsum_nonneg (by intro k; unfold MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight; positivity)
  have h0 : 0 ≤ ∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 0 C (c₀ / 2) β k :=
    tsum_nonneg (by intro k; unfold MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight; positivity)
  unfold orbit_constant
  positivity

theorem orbit_error (K N : ℕ) (α : ℝ) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hc₀ : 0 < c₀) (hβ : 0 < β)
    (hda : ∀ k : ℤ, ‖fourierCoeff (fun t => (a t : ℂ)) k‖ ≤
      C * Real.exp (-c₀ * |(k : ℝ)| ^ β))
    (hdb : ∀ k : ℤ, ‖fourierCoeff (fun t => (b t : ℂ)) k‖ ≤
      C * Real.exp (-c₀ * |(k : ℝ)| ^ β))
    (hdc : ∀ k : ℤ, ‖fourierCoeff (fun t => (c t : ℂ)) k‖ ≤
      C * Real.exp (-c₀ * |(k : ℝ)| ^ β))
    (F : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → ℂ) (L : ℝ≥0) (hLip : LipschitzWith L F)
    (m : ℕ) (hm : m ≤ 3 * N) (x : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold) :
    ‖F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[m] x) -
        F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components (MobiusHeisenberg.Heisenberg.Fourier.truncation K a) (MobiusHeisenberg.Heisenberg.Fourier.truncation K b) (MobiusHeisenberg.Heisenberg.Fourier.truncation K c)) α)^[m] x)‖ ≤
      (L : ℝ) * (orbit_constant C c₀ β * (N : ℝ) ^ 2 *
        Real.exp (-(c₀ / 2) * (K : ℝ) ^ β)) := by
  classical
  let φ := MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c
  let ψ := MobiusHeisenberg.Heisenberg.Cocycle.of_components (MobiusHeisenberg.Heisenberg.Fourier.truncation K a) (MobiusHeisenberg.Heisenberg.Fourier.truncation K b) (MobiusHeisenberg.Heisenberg.Fourier.truncation K c)
  let M := ∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 1 C c₀ β k
  let W₀ := ∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 0 C (c₀ / 2) β k
  have hM : 0 ≤ M := tsum_nonneg (by intro k; unfold MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight; positivity)
  have hW₀ : 0 ≤ W₀ := tsum_nonneg (by intro k; unfold MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight; positivity)
  let E := Real.exp (-(c₀ / 2) * (K : ℝ) ^ β)
  let δ := 2 * E * W₀
  have hδ : 0 ≤ δ := by positivity
  have hφx : ∀ t, |(φ t).x| ≤ M := fun t => original_abs_le ha hc₀ hβ hda t
  have hφy : ∀ t, |(φ t).y| ≤ M := fun t => original_abs_le hb hc₀ hβ hdb t
  have hψx : ∀ t, |(ψ t).x| ≤ M := fun t => truncation_abs_le K ha hc₀ hβ hda t
  have hψy : ∀ t, |(ψ t).y| ≤ M := fun t => truncation_abs_le K hb hc₀ hβ hdb t
  have hdx : ∀ t, |(φ t).x - (ψ t).x| ≤ δ := by
    intro t
    change |a t - MobiusHeisenberg.Heisenberg.Fourier.truncation K a t| ≤ δ
    rw [abs_sub_comm]
    exact MobiusHeisenberg.Heisenberg.Fourier.Construction.Tail.fourier_truncation_error K a ha hc₀ hβ hda t
  have hdy : ∀ t, |(φ t).y - (ψ t).y| ≤ δ := by
    intro t
    change |b t - MobiusHeisenberg.Heisenberg.Fourier.truncation K b t| ≤ δ
    rw [abs_sub_comm]
    exact MobiusHeisenberg.Heisenberg.Fourier.Construction.Tail.fourier_truncation_error K b hb hc₀ hβ hdb t
  have hdz : ∀ t, |(φ t).z - (ψ t).z| ≤ δ := by
    intro t
    change |c t - MobiusHeisenberg.Heisenberg.Fourier.truncation K c t| ≤ δ
    rw [abs_sub_comm]
    exact MobiusHeisenberg.Heisenberg.Fourier.Construction.Tail.fourier_truncation_error K c hc hc₀ hβ hdc t
  have hd := coc_prod_diff (α := α) φ ψ M δ hM hδ hφx hφy hψx hψy hdx hdy hdz m x.1
  have hp := coc_prod_bound (α := α) φ M hφx hφy m x.1
  have hrel : dist (x.2.rmul (MobiusHeisenberg.Heisenberg.Fourier.cocycle_product φ α m x.1)) (x.2.rmul (MobiusHeisenberg.Heisenberg.Fourier.cocycle_product ψ α m x.1)) ≤
      ((m : ℝ) + (m : ℝ) + ((m : ℝ) + M * (m : ℝ) * ((m : ℝ) + 1)) +
        (m : ℝ) * M * (m : ℝ)) * δ := by
    have hh := MobiusHeisenberg.Heisenberg.Fourier.Construction.Lipschitz.rmul_bound_holds x.2 x.2 (MobiusHeisenberg.Heisenberg.Fourier.cocycle_product φ α m x.1) (MobiusHeisenberg.Heisenberg.Fourier.cocycle_product ψ α m x.1)
    have hnorm := gnorm_inv_mul_le (MobiusHeisenberg.Heisenberg.Fourier.cocycle_product φ α m x.1) (MobiusHeisenberg.Heisenberg.Fourier.cocycle_product ψ α m x.1) 1
      ((m : ℝ) * δ) ((m : ℝ) * δ) (((m : ℝ) + M * (m : ℝ) * ((m : ℝ) + 1)) * δ)
      ((m : ℝ) * M) (by positivity) (by positivity) (by positivity)
      (mul_nonneg (Nat.cast_nonneg m) hM) (by simpa using hd.1) (by simpa using hd.2.1)
      (by simpa using hd.2.2) hp.1
    have hh0 : dist (x.2.rmul (MobiusHeisenberg.Heisenberg.Fourier.cocycle_product φ α m x.1)) (x.2.rmul (MobiusHeisenberg.Heisenberg.Fourier.cocycle_product ψ α m x.1)) ≤
        MobiusHeisenberg.Heisenberg.Fourier.group_norm ((MobiusHeisenberg.Heisenberg.Fourier.cocycle_product φ α m x.1)⁻¹ * (MobiusHeisenberg.Heisenberg.Fourier.cocycle_product ψ α m x.1)) := by
      simpa only [dist_self, mul_zero, zero_add] using hh
    have hh1 := hh0.trans hnorm
    convert hh1 using 1 ; ring
  have hstates : dist ((MobiusHeisenberg.Heisenberg.Skew.skew_product φ α)^[m] x) ((MobiusHeisenberg.Heisenberg.Skew.skew_product ψ α)^[m] x) ≤
      ((m : ℝ) + (m : ℝ) + ((m : ℝ) + M * (m : ℝ) * ((m : ℝ) + 1)) +
        (m : ℝ) * M * (m : ℝ)) * δ := by
    rw [MobiusHeisenberg.Heisenberg.Fourier.Construction.iter_skew, MobiusHeisenberg.Heisenberg.Fourier.Construction.iter_skew]
    rw [Prod.dist_eq, dist_self]
    exact max_le (dist_nonneg.trans hrel) hrel

  have hobs : ‖F ((MobiusHeisenberg.Heisenberg.Skew.skew_product φ α)^[m] x) - F ((MobiusHeisenberg.Heisenberg.Skew.skew_product ψ α)^[m] x)‖ ≤
      (L : ℝ) * dist ((MobiusHeisenberg.Heisenberg.Skew.skew_product φ α)^[m] x) ((MobiusHeisenberg.Heisenberg.Skew.skew_product ψ α)^[m] x) := by
    simpa only [dist_eq_norm] using hLip.dist_le_mul ((MobiusHeisenberg.Heisenberg.Skew.skew_product φ α)^[m] x) ((MobiusHeisenberg.Heisenberg.Skew.skew_product ψ α)^[m] x)
  have hmR : (m : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast hm
  have hcoef : 3 * (m : ℝ) + 2 * M * (m : ℝ) ^ 2 ≤
      (27 + 18 * M) * (N : ℝ) ^ 2 := by
    have hm2 : (m : ℝ) ^ 2 ≤ 9 * (N : ℝ) ^ 2 := by
      nlinarith [mul_self_le_mul_self (Nat.cast_nonneg m) hmR]
    have hMN2 := mul_le_mul_of_nonneg_left hm2 hM
    have hN2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
      by_cases hn0 : N = 0
      · subst N; norm_num
      · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
        nlinarith
    nlinarith
  have hN2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
    by_cases hn0 : N = 0
    · subst N; norm_num
    · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      nlinarith
  have hcoef' : (((m : ℝ) + (m : ℝ) + ((m : ℝ) + M * (m : ℝ) * ((m : ℝ) + 1)) +
        (m : ℝ) * M * (m : ℝ))) =
      (3 * (m : ℝ) + 2 * M * (m : ℝ) ^ 2) + M * (m : ℝ) := by ring
  have hMm9 : M * (m : ℝ) ≤ 3 * M * (N : ℝ) ^ 2 := by
    calc
      _ ≤ M * (3 * (N : ℝ)) := mul_le_mul_of_nonneg_left hmR hM
      _ ≤ M * (3 * (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (by linarith [hN2]) hM
      _ = 3 * M * (N : ℝ) ^ 2 := by ring
  have hmcoef : ((m : ℝ) + (m : ℝ) + ((m : ℝ) + M * (m : ℝ) * ((m : ℝ) + 1)) +
        (m : ℝ) * M * (m : ℝ)) ≤
      (27 + 21 * M) * (N : ℝ) ^ 2 := by
    rw [hcoef']
    calc
      _ ≤ (27 + 18 * M) * (N : ℝ) ^ 2 + 3 * M * (N : ℝ) ^ 2 := add_le_add hcoef hMm9
      _ = _ := by ring
  have hC : 0 ≤ (27 + 21 * M) * W₀ := by positivity
  calc
    _ ≤ (L : ℝ) * ((((m : ℝ) + (m : ℝ) +
          ((m : ℝ) + M * (m : ℝ) * ((m : ℝ) + 1)) +
          (m : ℝ) * M * (m : ℝ))) * δ) := hobs.trans (mul_le_mul_of_nonneg_left hstates (by positivity))
    _ ≤ (L : ℝ) * (((27 + 21 * M) * (N : ℝ) ^ 2) * δ) := by
      gcongr
    _ ≤ (L : ℝ) * (((27 + 21 * M) * (N : ℝ) ^ 2) * (2 * E * W₀)) := by
      gcongr
    _ = (L : ℝ) * (orbit_constant C c₀ β * (N : ℝ) ^ 2 * E) := by
      unfold orbit_constant E M W₀
      ring

end MobiusHeisenberg.Heisenberg.Fourier.Construction.Orbit
