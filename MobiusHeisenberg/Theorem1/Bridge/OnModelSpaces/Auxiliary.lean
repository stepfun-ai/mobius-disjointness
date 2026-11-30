import MobiusHeisenberg.Defs
import MobiusHeisenberg.Theorem1.Bridge.Transfer
import MobiusHeisenberg.Theorem1.Bridge.ModelSpaces
import MobiusHeisenberg.Theorem1.Proof

open scoped NNReal ENNReal MobiusHeisenberg.Heisenberg.Metric ArithmeticFunction.Moebius Topology

open Finset Filter

namespace MobiusHeisenberg

namespace Nilmanifold.HeisenbergModel.Transfer

open MobiusHeisenberg.Nilmanifold.HeisenbergModel

lemma gauge_nonneg (Z : MobiusHeisenberg.Nilmanifold.Filtered) (g : Z.group) : 0 ≤ Z.gauge g := by
  unfold MobiusHeisenberg.Nilmanifold.Filtered.gauge
  exact le_min (norm_nonneg _) (norm_nonneg _)

lemma dist_g_nonneg (Z : MobiusHeisenberg.Nilmanifold.Filtered) (g h : Z.group) : 0 ≤ Z.group_distance g h := by
  unfold MobiusHeisenberg.Nilmanifold.Filtered.group_distance
  apply Real.sInf_nonneg
  rintro r ⟨l, rfl⟩
  induction l generalizing g with
  | nil => simpa using gauge_nonneg Z (g * h⁻¹)
  | cons a l ih =>
      simp only [List.cons_append, List.zipWith_cons_cons, List.sum_cons]
      exact add_nonneg (gauge_nonneg Z (g * a⁻¹)) (ih a)

lemma dist_q_nonneg (Z : MobiusHeisenberg.Nilmanifold.Filtered) (p q : Z.group ⧸ Z.lattice_group) : 0 ≤ Z.quotient_distance p q := by
  unfold MobiusHeisenberg.Nilmanifold.Filtered.quotient_distance
  apply Real.sInf_nonneg
  rintro r ⟨g, h, _, _, rfl⟩
  exact dist_g_nonneg Z g h

lemma lip_norm_le_pullback_xi {Ψ : MobiusHeisenberg.Heisenberg.Nilmanifold × UnitAddCircle × UnitAddCircle → ℂ}
    {K : ℝ≥0} (hΨ : LipschitzWith K Ψ) (hB : ∀ z, ‖Ψ z‖ ≤ 1) :
    MobiusHeisenberg.Heisenberg.lip_norm_le MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.quotient_distance (fun p => Ψ (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi p)) (1 + 3 * (K : ℝ)) := by
  refine ⟨1, 3 * (K : ℝ), by positivity, fun p => hB (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi p), ?_, le_rfl⟩
  intro p q
  have hξ := MobiusHeisenberg.Nilmanifold.HeisenbergModel.edist_xi_le p q
  have hξ' : dist (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi p) (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi q) ≤ 3 * MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.quotient_distance p q := by
    apply (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by norm_num) (dist_q_nonneg MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z p q))).1
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    rw [edist_dist] at hξ
    simpa using hξ
  have hl := hΨ.edist_le_mul (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi p) (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi q)
  rw [edist_dist, edist_dist] at hl
  have hmain : ENNReal.ofReal ‖Ψ (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi p) - Ψ (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi q)‖ ≤
      ENNReal.ofReal ((3 * (K : ℝ)) * MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.quotient_distance p q) := by
    calc
      ENNReal.ofReal ‖Ψ (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi p) - Ψ (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi q)‖ =
          ENNReal.ofReal (dist (Ψ (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi p)) (Ψ (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi q))) := by rw [dist_eq_norm]
      _ ≤ (K : ℝ≥0∞) * ENNReal.ofReal (dist (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi p) (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi q)) := hl
      _ ≤ (K : ℝ≥0∞) * ENNReal.ofReal (3 * MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.quotient_distance p q) := by
        gcongr
      _ = ENNReal.ofReal ((3 * (K : ℝ)) * MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.quotient_distance p q) := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 3 * (K : ℝ))]
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num [ENNReal.ofReal_coe_nnreal]
        ring
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (dist_q_nonneg MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z p q))).1 hmain

open MobiusHeisenberg.Nilmanifold.HeisenbergModel

lemma one_mem_gi (Z : MobiusHeisenberg.Nilmanifold.Filtered) (i : ℕ) : (1 : Z.group) ∈ Z.filtration_group i := by
  refine ⟨fun _ => 0, by simp, ?_⟩
  simp [MobiusHeisenberg.Nilmanifold.malcev_product]

lemma mat_g_mem_gi_zero (u : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) : u ∈ MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.filtration_group 0 := by
  obtain ⟨s, t, g, rfl⟩ := MobiusHeisenberg.Nilmanifold.HeisenbergModel.exists_eq_mat_g u
  refine ⟨MobiusHeisenberg.Nilmanifold.HeisenbergModel.coords_of s t g, ?_, MobiusHeisenberg.Nilmanifold.HeisenbergModel.coe_mat_g_eq_malcev_prod s t g⟩
  intro j hj
  simp [MobiusHeisenberg.Nilmanifold.HeisenbergModel.filt_m] at hj

lemma mat_g_mem_gi_one (u : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) : u ∈ MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.filtration_group 1 := by
  obtain ⟨s, t, g, rfl⟩ := MobiusHeisenberg.Nilmanifold.HeisenbergModel.exists_eq_mat_g u
  refine ⟨MobiusHeisenberg.Nilmanifold.HeisenbergModel.coords_of s t g, ?_, MobiusHeisenberg.Nilmanifold.HeisenbergModel.coe_mat_g_eq_malcev_prod s t g⟩
  intro j hj
  simp [MobiusHeisenberg.Nilmanifold.HeisenbergModel.filt_m] at hj

lemma exists_poly_xi_eq (y : MobiusHeisenberg.Heisenberg.Nilmanifold) (r : MobiusHeisenberg.Heisenberg.Group) (s σ t : UnitAddCircle) :
    ∃ g : ℤ → MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group, MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.IsPolynomial g ∧
      ∀ n : ℕ, MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi ((g n : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group ⧸ MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.lattice_group) =
        (y.rmul (r ^ n), s + n • σ, t) := by
  classical
  induction y using MobiusHeisenberg.Heisenberg.Nilmanifold.ind with
  | h g₀ =>
      obtain ⟨s₀, hs₀⟩ := Quotient.exists_rep s
      change (s₀ : UnitAddCircle) = s at hs₀
      obtain ⟨σ₀, hσ₀⟩ := Quotient.exists_rep σ
      change (σ₀ : UnitAddCircle) = σ at hσ₀
      obtain ⟨t₀, ht₀⟩ := Quotient.exists_rep t
      change (t₀ : UnitAddCircle) = t at ht₀
      let a₀ : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group := MobiusHeisenberg.Nilmanifold.HeisenbergModel.mat_g s₀ t₀ g₀⁻¹
      let a₁ : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group := MobiusHeisenberg.Nilmanifold.HeisenbergModel.mat_g σ₀ 0 (g₀ * r⁻¹ * g₀⁻¹)
      let a : ℕ → MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group := fun i => if i = 0 then a₀ else if i = 1 then a₁ else 1
      let g : ℤ → MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group := fun n => a₀ * a₁ ^ n
      have ha : ∀ i, a i ∈ MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.filtration_group i := by
        intro i
        dsimp [a]
        split_ifs with hi hi'
        · subst i
          exact mat_g_mem_gi_zero a₀
        · subst i
          exact mat_g_mem_gi_one a₁
        · exact one_mem_gi MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z i
      have hg : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.IsPolynomial g := by
        refine ⟨a, ha, ?_⟩
        intro n
        change a₀ * a₁ ^ n = _
        simp [List.range_succ, a]
      refine ⟨g, hg, ?_⟩
      intro n
      have ha₁ : a₁ ^ n = MobiusHeisenberg.Nilmanifold.HeisenbergModel.mat_g ((n : ℝ) * σ₀) 0 (g₀ * (r⁻¹) ^ n * g₀⁻¹) := by
        dsimp [a₁]
        induction n with
        | zero => simp [MobiusHeisenberg.Nilmanifold.HeisenbergModel.mat_g_one]
        | succ n ih =>
            rw [pow_succ, ih, MobiusHeisenberg.Nilmanifold.HeisenbergModel.mat_g_mul]
            congr 1
            · push_cast
              ring
            · norm_num
            · rw [pow_succ]
              group
      have hga : g n = MobiusHeisenberg.Nilmanifold.HeisenbergModel.mat_g (s₀ + (n : ℝ) * σ₀) t₀ ((r ^ n)⁻¹ * g₀⁻¹) := by
        change a₀ * a₁ ^ n = _
        rw [ha₁, MobiusHeisenberg.Nilmanifold.HeisenbergModel.mat_g_mul]
        congr 1
        · group
        · group
      rw [hga, MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi_mk, MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi_g_mat_g]
      apply Prod.ext
      · rw [MobiusHeisenberg.Heisenberg.Nilmanifold.rmul_mk, mul_inv_rev]
        simp
      · apply Prod.ext
        · rw [AddCircle.coe_add]
          have hmul : (((n : ℝ) * σ₀ : ℝ) : UnitAddCircle) = n • (σ₀ : UnitAddCircle) := by
            rw [← nsmul_eq_mul, AddCircle.coe_nsmul]
          rw [hmul, hs₀, hσ₀]
        · simp [ht₀]

end Nilmanifold.HeisenbergModel.Transfer

namespace Nilmanifold.HeisenbergModel.Transfer

open MobiusHeisenberg.Nilmanifold.HeisenbergModel

lemma exists_poly_xi_of_mem {o : ℕ → MobiusHeisenberg.Heisenberg.Nilmanifold × UnitAddCircle × UnitAddCircle}
    (ho : o ∈ MobiusHeisenberg.Heisenberg.Skew.orbit_nilmanifold_circle_sq) :
    ∃ g : ℤ → MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group, MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.IsPolynomial g ∧
      ∀ n : ℕ, MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi ((g n : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group ⧸ MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.lattice_group) = o n := by
  obtain ⟨y, r, s, σ, t, ho⟩ := ho
  obtain ⟨g, hg, hxi⟩ := exists_poly_xi_eq y r s σ t
  exact ⟨g, hg, fun n => (hxi n).trans (ho n).symm⟩

lemma LipNormLE.mono {X : Type*} {d : X → X → ℝ} {F : X → ℂ} {R R' : ℝ}
    (h : MobiusHeisenberg.Heisenberg.lip_norm_le d F R) (hRR : R ≤ R') : MobiusHeisenberg.Heisenberg.lip_norm_le d F R' := by
  obtain ⟨B, L, hL, hB, hLip, hBL⟩ := h
  exact ⟨B, L, hL, hB, hLip, hBL.trans hRR⟩

lemma one_add_three_mul_le_rpow_two_mul {x r : ℝ} {K : ℝ≥0} (hx : 1 ≤ x) (_hr : 0 ≤ r)
    (hK : (K : ℝ) ≤ x ^ r) (h4 : 4 ≤ x ^ r) : 1 + 3 * (K : ℝ) ≤ x ^ (2 * r) := by
  have hxpos : 0 < x := by linarith
  have hy : 1 ≤ x ^ r := by linarith
  calc
    1 + 3 * (K : ℝ) ≤ 1 + 3 * x ^ r := by gcongr
    _ ≤ x ^ r + 3 * x ^ r := by linarith
    _ = 4 * x ^ r := by ring
    _ ≤ x ^ r * x ^ r := by nlinarith [Real.rpow_nonneg hxpos.le r]
    _ = x ^ (2 * r) := by
      rw [show (2 : ℝ) * r = r + r by ring, Real.rpow_add hxpos]

lemma one_add_three_mul_le_log_rpow {L B : ℝ} {K : ℝ≥0} (hL : 2 ≤ L) (hB : 0 ≤ B)
    (hK : (K : ℝ) ≤ L ^ B) : 1 + 3 * (K : ℝ) ≤ L ^ (B + 2) := by
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLB : 1 ≤ L ^ B := Real.one_le_rpow hL1 hB
  have hLB0 : 0 ≤ L ^ B := Real.rpow_nonneg hLpos.le B
  have hL2 : 4 ≤ L ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith
  calc
    1 + 3 * (K : ℝ) ≤ 1 + 3 * L ^ B := by linarith
    _ ≤ L ^ B + 3 * L ^ B := by linarith
    _ = 4 * L ^ B := by ring
    _ = L ^ B * 4 := by ring
    _ ≤ L ^ B * L ^ (2 : ℝ) := mul_le_mul_of_nonneg_left hL2 hLB0
    _ = L ^ (B + 2) := (Real.rpow_add hLpos B 2).symm

end Nilmanifold.HeisenbergModel.Transfer

end MobiusHeisenberg

namespace MobiusHeisenberg

namespace Nilmanifold.HeisenbergModel.Transfer

open MobiusHeisenberg.Nilmanifold.HeisenbergModel

lemma lemma3_ytt_of_statement (h3 : MobiusHeisenberg.Nilmanifold.HeisenbergModel.lemma3_statement MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z) :
    MobiusHeisenberg.Heisenberg.Skew.lemma3_ytt := by
  classical
  obtain ⟨CZ, hCZ⟩ := h3
  refine ⟨|CZ|, ?_⟩
  intro ε hε hεhalf
  obtain ⟨ρ, hρ, err, herr, hres⟩ := hCZ ε hε hεhalf
  refine ⟨ρ / 2, by positivity, ?_⟩
  intro δ hδ
  have hrpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (ρ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < ρ / 2)).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ 4 ≤ (N : ℝ) ^ (ρ / 2) ∧ err N < δ := by
    exact (eventually_ge_atTop 1).and ((hrpow.eventually_ge_atTop 4).and
      (herr.eventually (Iio_mem_nhds hδ)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  refine ⟨N₀, ?_⟩
  intro N hN Ψ K hB hK hLip o ho
  obtain ⟨hN1, hNr, herrN⟩ := hN₀ N hN
  obtain ⟨g, hg, hxi⟩ := exists_poly_xi_of_mem ho
  have hKm : MobiusHeisenberg.Heisenberg.lip_norm_le MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.quotient_distance (fun p => Ψ (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi p)) ((N : ℝ) ^ ρ) := by
    apply LipNormLE.mono (lip_norm_le_pullback_xi hLip hB)
    have hbound := one_add_three_mul_le_rpow_two_mul (x := (N : ℝ)) (r := ρ / 2)
      (by exact_mod_cast hN1) (by positivity) hK hNr
    rwa [show 2 * (ρ / 2) = ρ by ring] at hbound
  obtain ⟨q, hq1, hqN, θ, hθ, hsum⟩ :=
    hres N hN1 (fun p => Ψ (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi p)) (fun p => hB (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi p)) hKm g hg
  refine ⟨q, hq1, hqN, θ, hθ, ?_⟩
  have hvals : ∀ n : ℕ,
      Ψ (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi ((g (n : ℤ) : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group ⧸ MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.lattice_group)) = Ψ (o n) :=
    fun n => congrArg Ψ (hxi n)
  simp_rw [hvals] at hsum
  have hC : CZ * Real.sqrt ε ≤ |CZ| * Real.sqrt ε := by
    nlinarith [le_abs_self CZ, Real.sqrt_nonneg ε]
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hS : ‖∑ n ∈ Finset.Ioc N (2 * N),
      (((μ n : ℤ) : ℂ) - (θ n : ℂ)) * Ψ (o n)‖ ≤
        (N : ℝ) * (CZ * Real.sqrt ε + err N) := by
    calc
      ‖∑ n ∈ Finset.Ioc N (2 * N),
          (((μ n : ℤ) : ℂ) - (θ n : ℂ)) * Ψ (o n)‖ =
          ‖(N : ℂ) * ((1 / (N : ℂ)) *
            ∑ n ∈ Finset.Ioc N (2 * N),
              (((μ n : ℤ) : ℂ) - (θ n : ℂ)) * Ψ (o n))‖ := by
              congr 1
              rw [← mul_assoc, mul_div_cancel₀ (1 : ℂ) hNc, one_mul]
      _ ≤ (N : ℝ) * ‖(1 / (N : ℂ)) *
            ∑ n ∈ Finset.Ioc N (2 * N),
              (((μ n : ℤ) : ℂ) - (θ n : ℂ)) * Ψ (o n)‖ := by
              rw [norm_mul]
              simp
      _ ≤ (N : ℝ) * (CZ * Real.sqrt ε + err N) :=
        mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg N)
  calc
    ‖∑ n ∈ Finset.Ioc N (2 * N),
        (((μ n : ℤ) : ℂ) - (θ n : ℂ)) * Ψ (o n)‖ ≤
          (N : ℝ) * (CZ * Real.sqrt ε + err N) := hS
    _ ≤ (N : ℝ) * (|CZ| * Real.sqrt ε + err N) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N)
    _ ≤ (N : ℝ) * (|CZ| * Real.sqrt ε + δ) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N)
    _ = (|CZ| * Real.sqrt ε + δ) * (N : ℝ) := by ring

end Nilmanifold.HeisenbergModel.Transfer

end MobiusHeisenberg

namespace MobiusHeisenberg

namespace Nilmanifold.HeisenbergModel.Transfer

open MobiusHeisenberg.Nilmanifold.HeisenbergModel

lemma lemma4_ytt_of_statement
    (h4 : ∀ B ϵ τ : ℝ, 0 < B → 0 < ϵ → ϵ < 1 / 2 → 0 < τ →
      MobiusHeisenberg.Nilmanifold.HeisenbergModel.lemma4_statement MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z B ϵ τ) :
    MobiusHeisenberg.Heisenberg.Skew.lemma4_ytt := by
  classical
  intro B hB ϵ hϵ hϵhalf τ hτ
  obtain ⟨C, hC⟩ := h4 (B + 2) ϵ τ (by positivity) hϵ hϵhalf hτ
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ 2 ≤ Real.log (N : ℝ) :=
    (eventually_ge_atTop 2).and (hlog.eventually_ge_atTop 2)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  refine ⟨C, N₀, ?_⟩
  intro N hN H hHlow hHhigh Ψ K hBΨ hK hLip
  obtain ⟨hN2, hlogN⟩ := hN₀ N hN
  have hKm : MobiusHeisenberg.Heisenberg.lip_norm_le MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.quotient_distance (fun p => Ψ (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi p))
      ((Real.log (N : ℝ)) ^ (B + 2)) := by
    apply LipNormLE.mono (lip_norm_le_pullback_xi hLip hBΨ)
    exact one_add_three_mul_le_log_rpow hlogN (by positivity) hK
  let S : Set ℝ :=
    {u | (N : ℝ) ≤ u ∧ u ≤ 2 * N ∧ ∃ o ∈ MobiusHeisenberg.Heisenberg.Skew.orbit_nilmanifold_circle_sq,
      τ * H < ‖∑ n ∈ Finset.Ioc ⌊u⌋₊ (⌊u⌋₊ + H), ((μ n : ℤ) : ℂ) * Ψ (o n)‖}
  let T : Set ℝ :=
    {u | u ∈ Set.Icc (N : ℝ) (2 * N) ∧ ∃ g : ℤ → MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group, MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.IsPolynomial g ∧
      τ * H < ‖∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊u + (H : ℝ)⌋₊,
        ((μ n : ℤ) : ℂ) * Ψ (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi ((g (n : ℤ) : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group ⧸ MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.lattice_group))‖}
  change MeasureTheory.volume S ≤ ENNReal.ofReal (C * (N : ℝ) / Real.log (N : ℝ) ^ 2)
  have hs : S ⊆ T := by
    intro u hu
    obtain ⟨huN, hu2N, o, ho, hbad⟩ := hu
    obtain ⟨g, hg, hxi⟩ := exists_poly_xi_of_mem ho
    have hvals : ∀ n : ℕ,
        Ψ (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi ((g (n : ℤ) : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group ⧸ MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.lattice_group)) = Ψ (o n) :=
      fun n => congrArg Ψ (hxi n)
    have hfloor : ⌊u + (H : ℝ)⌋₊ = ⌊u⌋₊ + H :=
      Nat.floor_add_natCast (by linarith : 0 ≤ u) H
    refine ⟨⟨huN, hu2N⟩, g, hg, ?_⟩
    simpa only [hfloor, hvals] using hbad
  calc
    MeasureTheory.volume S ≤ MeasureTheory.volume T := MeasureTheory.measure_mono hs
    _ ≤ ENNReal.ofReal (C * (N : ℝ) * Real.log (N : ℝ) ^ (-2 : ℝ)) :=
      hC N hN2 H hHlow hHhigh (fun p => Ψ (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi p))
        (fun p => hBΨ (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi p)) hKm
    _ = ENNReal.ofReal (C * (N : ℝ) / Real.log (N : ℝ) ^ 2) := by
      congr 1
      rw [Real.rpow_neg (by linarith : 0 ≤ Real.log (N : ℝ)) 2, div_eq_mul_inv]
      rw [Real.rpow_two]

end Nilmanifold.HeisenbergModel.Transfer

end MobiusHeisenberg
