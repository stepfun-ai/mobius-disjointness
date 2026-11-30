import MobiusHeisenberg.Lemma3.Proof.Window

open Finset Filter MeasureTheory

open scoped ArithmeticFunction.Moebius Topology

set_option maxHeartbeats 1000000

namespace MobiusHeisenberg.Nilsequence.GrowthComparison

open MobiusHeisenberg.Literature.GreenTao GrowthComparison

lemma tendsto_nat_rpow_neg {e : ℝ} (he : e < 0) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ e) atTop (nhds 0) := by
  simpa only [Function.comp_def, neg_neg] using
    (tendsto_rpow_neg_atTop (neg_pos.mpr he)).comp tendsto_natCast_atTop_atTop

lemma zero_mem_theta (N q : ℕ) : (fun _ : ℕ => (0 : ℝ)) ∈ MobiusHeisenberg.PeriodicModel.theta_class N q := by
  classical
  rw [MobiusHeisenberg.PeriodicModel.mem_theta_class_iff]
  refine ⟨fun _ => 1, fun _ => 0, ?_, ?_⟩
  · intro d hd hsq
    exact Or.inr rfl
  · funext n
    simp [MobiusHeisenberg.PeriodicModel.theta]

lemma lemma_3_of_factor_model_aux (Z : MobiusHeisenberg.Nilmanifold.Filtered) {d m C₀ : ℕ}
    (hfac : factorization_model (MobiusHeisenberg.Heisenberg.lip_norm_le Z.quotient_distance) (MobiusHeisenberg.Nilmanifold.Filtered.polynomial_orbits Z) d m C₀)
    (hmob : moebius_orthogonality_prefix d m C₀) (hper : periodic_weight_equidistribution d m C₀) (h12 : windowed_average_comparison) :
    ∃ CZ : ℝ, ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ ρ : ℝ, 0 < ρ ∧ ∃ err : ℕ → ℝ,
      Tendsto err atTop (nhds 0) ∧
      ∀ N : ℕ, 1 ≤ N → ∀ Ψ : Z.group ⧸ Z.lattice_group → ℂ, (∀ p, ‖Ψ p‖ ≤ 1) →
        MobiusHeisenberg.Heisenberg.lip_norm_le Z.quotient_distance Ψ ((N : ℝ) ^ ρ) → ∀ g : ℤ → Z.group, Z.IsPolynomial g →
          ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) ∧ ∃ θ ∈ MobiusHeisenberg.PeriodicModel.theta_class N q,
            ‖(1 / (N : ℂ)) * ∑ n ∈ Finset.Ioc N (2 * N),
                (((μ n : ℤ) : ℂ) - (θ n : ℂ)) * Ψ ((g (n : ℤ) : Z.group) : Z.group ⧸ Z.lattice_group)‖
              ≤ CZ * Real.sqrt ε + err N := by
  classical
  obtain ⟨Am, hmob⟩ := hmob
  obtain ⟨b, C, hb, hC, hfac⟩ := hfac
  let k : ℝ := max (Am : ℝ) 1
  let A : ℝ := 100 * (C + 1) * (k + 1) / b
  let Dexp : ℝ := (b * A - C) / (2 * k)
  have hk : 1 ≤ k := le_max_right _ _
  have hkpos : 0 < k := by linarith
  have hCpos : 0 < C := by linarith
  have hApos : 0 < A := by dsimp [A]; positivity
  have hbA : b * A = 100 * (C + 1) * (k + 1) := by
    dsimp [A]
    field_simp
  have hD : C + 7 ≤ Dexp := by
    dsimp [Dexp]
    apply (le_div_iff₀ (by positivity : 0 < 2 * k)).mpr
    nlinarith [hbA, mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hk)]
  have hEpos : 0 < (b * A - C) / 2 := by nlinarith [hbA, hC, hk]
  refine ⟨2, ?_⟩
  intro ε hε hεhalf
  obtain ⟨r', hr', hr'100, N12, h12⟩ := h12 ε hε (by linarith)
  obtain ⟨CA, M₁, hCA, hfacA⟩ := hfac A hApos
  have hKcoef : 0 < CA + 1 := by positivity
  let ρ : ℝ := min (1 / 1000) (min (r' / (16 * (CA + 1))) (1 / (2 * (CA + 1) * ((b * A - C) / 2))))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρκ : ρ * (CA + 1) ≤ r' / 16 := by
    have hρle : ρ ≤ r' / (16 * (CA + 1)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have := mul_le_mul_of_nonneg_right hρle (show 0 ≤ (CA + 1) by positivity)
    calc
      ρ * (CA + 1) ≤ (r' / (16 * (CA + 1))) * (CA + 1) := this
      _ = r' / 16 := by field_simp
  have hρE : ρ * (CA + 1) * ((b * A - C) / 2) ≤ 1 / 2 := by
    have hρle : ρ ≤ 1 / (2 * (CA + 1) * ((b * A - C) / 2)) :=
      min_le_right _ _ |>.trans (min_le_right _ _)
    have hden : 0 < 2 * (CA + 1) * ((b * A - C) / 2) := by positivity
    calc
      ρ * (CA + 1) * ((b * A - C) / 2) ≤
          (1 / (2 * (CA + 1) * ((b * A - C) / 2))) * (CA + 1) * ((b * A - C) / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρle (by positivity)) (by positivity)
      _ = 1 / 2 := by field_simp [show b * A - C ≠ 0 by nlinarith [hEpos]]
  let κ : ℝ := ρ * CA
  have hρ0 : ρ ≤ 1 / 1000 := min_le_left _ _
  have hκr : κ ≤ r' / 16 := by
    dsimp [κ]
    nlinarith [hρκ, hρ]
  have hκ0 : κ ≤ 1 / 1000 := by
    nlinarith [hκr, hr'100]
  have heexp : 0 < r' / 2 - 3 * κ := by linarith
  have heH : 0 < 1 - 4 * κ := by linarith
  have htρ : Tendsto (fun N : ℕ => (N : ℝ) ^ ρ) atTop atTop :=
    (tendsto_rpow_atTop hρ).comp tendsto_natCast_atTop_atTop
  let clog : ℝ := 2 * (3 : ℝ) ^ (ρ / 2) / ρ
  have hclog : 0 < clog := by dsimp [clog]; positivity
  obtain ⟨Npow, hNpow⟩ := eventually_atTop.mp
    (htρ.eventually (eventually_ge_atTop (max M₁ (max 2 (clog ^ 2)))))
  have hte : Tendsto (fun N : ℕ => (N : ℝ) ^ (r' / 2 - 3 * κ)) atTop atTop :=
    (tendsto_rpow_atTop heexp).comp tendsto_natCast_atTop_atTop
  obtain ⟨Nexp, hNexp⟩ := eventually_atTop.mp (hte.eventually (eventually_ge_atTop 2))
  have htH : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - 4 * κ)) atTop atTop :=
    (tendsto_rpow_atTop heH).comp tendsto_natCast_atTop_atTop
  obtain ⟨NH, hNH⟩ := eventually_atTop.mp (htH.eventually (eventually_ge_atTop 12))
  let N₀ : ℕ := max 3 (max N12 (max Npow (max Nexp NH)))
  have hN₀3 : 3 ≤ N₀ := le_max_left _ _
  have hN₀12 : N12 ≤ N₀ := by dsimp [N₀]; omega
  have hN₀pow : Npow ≤ N₀ := by dsimp [N₀]; omega
  have hN₀exp : Nexp ≤ N₀ := by dsimp [N₀]; omega
  have hN₀H : NH ≤ N₀ := by dsimp [N₀]; omega
  let e1 : ℝ := ρ * (C + 4 - Dexp)
  let e2 : ℝ := ρ * (2 * C - b * A + 1)
  let e3 : ℝ := -ρ
  let e4 : ℝ := 4 * κ - 1
  let e5 : ℝ := -3 * ρ
  have he1 : e1 < 0 := by dsimp [e1]; nlinarith [hD, hρ]
  have heθ : 2 * C - b * A + 1 ≤ -10 := by
    nlinarith [hbA, hC, hk]
  have he2 : e2 < 0 := by dsimp [e2]; nlinarith [heθ, hρ]
  have he3 : e3 < 0 := by dsimp [e3]; linarith
  have he4 : e4 < 0 := by dsimp [e4]; linarith
  have he5 : e5 < 0 := by dsimp [e5]; nlinarith
  let err : ℕ → ℝ := fun N => if N < N₀ then 10 else
    6 * (N : ℝ) ^ e1 + 2 * (N : ℝ) ^ e2 + (3 * C) * (N : ℝ) ^ e3 +
      8 * (N : ℝ) ^ e4 + 6 * (N : ℝ) ^ e5
  refine ⟨ρ, hρ, err, ?_, ?_⟩
  · have ht1 := (tendsto_nat_rpow_neg he1).const_mul 6
    have ht2 := (tendsto_nat_rpow_neg he2).const_mul 2
    have ht3 := (tendsto_nat_rpow_neg he3).const_mul (3 * C)
    have ht4 := (tendsto_nat_rpow_neg he4).const_mul 8
    have ht5 := (tendsto_nat_rpow_neg he5).const_mul 6
    have hsum : Tendsto (fun N : ℕ =>
        6 * (N : ℝ) ^ e1 + 2 * (N : ℝ) ^ e2 + (3 * C) * (N : ℝ) ^ e3 +
          8 * (N : ℝ) ^ e4 + 6 * (N : ℝ) ^ e5) atTop (nhds 0) := by
      simpa using ((((ht1.add ht2).add ht3).add ht4).add ht5)
    apply hsum.congr'
    filter_upwards [eventually_ge_atTop N₀] with N hN
    simp [err, show ¬ N < N₀ by omega]
  · intro N hN Ψ hΨ hLip g hg
    by_cases hsmall : N < N₀
    · have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      refine ⟨1, by omega, ?_, (fun _ => 0), zero_mem_theta N 1, ?_⟩
      · simpa using Real.one_le_rpow (x := (N : ℝ)) (z := (1 / 10 : ℝ))
          (by exact_mod_cast hN) (by norm_num)
      · let F : ℕ → ℂ := fun n => (((μ n : ℤ) : ℂ) * Ψ ((g (n : ℤ) : Z.group) : Z.group ⧸ Z.lattice_group))
        have hb : ∀ n, ‖F n‖ ≤ 1 := by
          intro n
          dsimp [F]
          calc
            _ ≤ ‖((μ n : ℤ) : ℂ)‖ * ‖Ψ ((g (n : ℤ) : Z.group) : Z.group ⧸ Z.lattice_group)‖ :=
              norm_mul_le _ _
            _ ≤ 1 * 1 := mul_le_mul (norm_mobius_cast_le_one n) (hΨ _) (norm_nonneg _) (by norm_num)
            _ = 1 := by ring
        have hs : ‖∑ n ∈ Finset.Ioc N (2 * N), F n‖ ≤ (N : ℝ) := by
          calc
            _ ≤ ∑ n ∈ Finset.Ioc N (2 * N), 1 := by
              simpa using norm_sum_le (Finset.Ioc N (2 * N)) F |>.trans
                (Finset.sum_le_sum (fun n hn => hb n))
            _ = (N : ℝ) := by simp; omega
        have hnorm : ‖(1 / (N : ℂ)) * ∑ n ∈ Finset.Ioc N (2 * N), F n‖ ≤ 1 := by
          rw [one_div, norm_mul, norm_inv, Complex.norm_natCast]
          calc
            (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Ioc N (2 * N), F n‖ ≤ (N : ℝ)⁻¹ * N :=
              mul_le_mul_of_nonneg_left hs (by positivity)
            _ = 1 := inv_mul_cancel₀ hNpos.ne'
        simp only [ Complex.ofReal_zero, sub_zero]
        change ‖(1 / (N : ℂ)) * ∑ n ∈ Finset.Ioc N (2 * N), F n‖ ≤ 2 * Real.sqrt ε + err N
        rw [show err N = 10 by simp [err, hsmall]]
        linarith [Real.sqrt_nonneg ε]
    · have hlarge : N₀ ≤ N := le_of_not_gt hsmall
      have hN3 : 3 ≤ N := hN₀3.trans hlarge
      have hN12N : N12 ≤ N := hN₀12.trans hlarge
      have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hNpowN : max M₁ (max 2 (clog ^ 2)) ≤ (N : ℝ) ^ ρ :=
        hNpow N (hN₀pow.trans hlarge)
      have hM1N : M₁ ≤ (N : ℝ) ^ ρ := (le_max_left _ _).trans hNpowN
      have hNpow2 : 2 ≤ (N : ℝ) ^ ρ := (le_max_left _ _).trans (le_max_right _ _) |>.trans hNpowN
      have hNclog : clog ^ 2 ≤ (N : ℝ) ^ ρ :=
        (le_max_right 2 (clog ^ 2)).trans ((le_max_right M₁ (max 2 (clog ^ 2))).trans hNpowN)
      have hlogNρ : Real.log (3 * (N : ℝ)) ≤ (N : ℝ) ^ ρ := by
        have hsqrt : clog ≤ (N : ℝ) ^ (ρ / 2) := by
          have hs := Real.sqrt_le_sqrt hNclog
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hclog.le, Real.sqrt_eq_rpow,
            ← Real.rpow_mul hNpos.le] at hs
          convert hs using 1 ; ring_nf
        calc
          Real.log (3 * (N : ℝ)) ≤ (3 * (N : ℝ)) ^ (ρ / 2) / (ρ / 2) :=
            Real.log_le_rpow_div (by positivity) (by positivity)
          _ = clog * (N : ℝ) ^ (ρ / 2) := by
            rw [Real.mul_rpow (by norm_num) hNpos.le]
            dsimp [clog]
            ring
          _ ≤ (N : ℝ) ^ (ρ / 2) * (N : ℝ) ^ (ρ / 2) :=
            mul_le_mul_of_nonneg_right hsqrt (Real.rpow_nonneg hNpos.le _)
          _ = (N : ℝ) ^ ρ := by
            rw [← Real.rpow_add hNpos]
            exact congrArg (fun z : ℝ => (N : ℝ) ^ z) (by ring)
      have hNexpN : 2 ≤ (N : ℝ) ^ (r' / 2 - 3 * κ) := hNexp N (hN₀exp.trans hlarge)
      have hNHN : 12 ≤ (N : ℝ) ^ (1 - 4 * κ) := hNH N (hN₀H.trans hlarge)
      have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
      have hN3r : 3 ≤ (N : ℝ) := by exact_mod_cast hN3
      have hρpow1 : 1 ≤ (N : ℝ) ^ ρ := Real.one_le_rpow hN1 hρ.le
      let M₀ : ℝ := max 2 ((N : ℝ) ^ ρ)
      have hM₀2 : 2 ≤ M₀ := le_max_left _ _
      have hM₀pow : (N : ℝ) ^ ρ ≤ M₀ := le_max_right _ _
      have hM₀log : Real.log (3 * (N : ℝ)) ≤ M₀ := hlogNρ.trans hM₀pow
      have hM₀M₁ : M₁ ≤ M₀ := hM1N.trans hM₀pow
      have hLipM₀ : MobiusHeisenberg.Heisenberg.lip_norm_le Z.quotient_distance Ψ M₀ := by
        rcases hLip with ⟨B, L, hL, hB, hLip', hBL⟩
        exact ⟨B, L, hL, hB, hLip', hBL.trans hM₀pow⟩
      have hM₀upper : M₀ ≤ (N : ℝ) ^ ρ := max_le hNpow2 le_rfl
      let orbit : ℕ → Z.group ⧸ Z.lattice_group := fun n => ((g (n : ℤ) : Z.group) : Z.group ⧸ Z.lattice_group)
      have horbit : orbit ∈ MobiusHeisenberg.Nilmanifold.Filtered.polynomial_orbits Z := ⟨g, hg, fun n => rfl⟩
      obtain ⟨M, q, hM₀M, hMupper, hq1, hqM, hfacN⟩ :=
        hfacA N M₀ hM₀M₁ hM₀2 orbit horbit
      have hM2 : 2 ≤ M := hM₀2.trans hM₀M
      have hMpos : 0 < M := by linarith
      have hM1r : 1 ≤ M := by linarith
      have hMpow : (N : ℝ) ^ ρ ≤ M := hM₀pow.trans hM₀M
      have hMκ : M ≤ (N : ℝ) ^ κ := by
        calc
          M ≤ M₀ ^ CA := hMupper
          _ ≤ ((N : ℝ) ^ ρ) ^ CA :=
            Real.rpow_le_rpow (by positivity) hM₀upper (by positivity)
          _ = (N : ℝ) ^ (ρ * CA) :=
            (Real.rpow_mul hNpos.le _ _).symm
      have hqr' : (q : ℝ) ≤ (N : ℝ) ^ r' :=
        hqM.trans (hMκ.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hκr])))
      obtain ⟨θ, hθ, hθ12⟩ := h12 N hN12N q hq1 hqr'
      have hq3N : q ≤ 3 * N := by
        have hqNr : (q : ℝ) ≤ (N : ℝ) := hqM.trans (hMκ.trans (by
          calc
            (N : ℝ) ^ κ ≤ (N : ℝ) ^ 1 :=
              Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hκ0])
            _ = (N : ℝ) := Real.rpow_one _))
        have hqN : q ≤ N := by exact_mod_cast hqNr
        nlinarith
      let H : ℕ := ⌊(N : ℝ) / M ^ 3⌋₊
      have hHle : (H : ℝ) ≤ (N : ℝ) / M ^ 3 := Nat.floor_le (by positivity)
      have hHlt : (N : ℝ) / M ^ 3 < (H : ℝ) + 1 := Nat.lt_floor_add_one _
      have hMcube : M ^ 3 ≤ (N : ℝ) ^ (3 * κ) := by
        calc
          M ^ 3 ≤ ((N : ℝ) ^ κ) ^ 3 := pow_le_pow_left₀ hMpos.le hMκ 3
          _ = ((N : ℝ) ^ κ) ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
          _ = (N : ℝ) ^ (κ * 3) := (Real.rpow_mul hNpos.le _ _).symm
          _ = (N : ℝ) ^ (3 * κ) := by congr 1 ; ring
      have hxpow : (N : ℝ) ^ (1 - 3 * κ) ≤ (N : ℝ) / M ^ 3 := by
        rw [Real.rpow_sub hNpos, Real.rpow_one]
        exact div_le_div_of_nonneg_left hNpos.le (by positivity) hMcube
      have hx2 : 2 ≤ (N : ℝ) / M ^ 3 := by
        calc
          2 ≤ (N : ℝ) ^ (r' / 2 - 3 * κ) := hNexpN
          _ ≤ (N : ℝ) ^ (1 - 3 * κ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
          _ ≤ (N : ℝ) / M ^ 3 := hxpow
      have hHpos : 0 < H := by
        have hHr : 0 < (H : ℝ) := by linarith
        exact_mod_cast hHr
      have hHhalfX : ((N : ℝ) / M ^ 3) / 2 ≤ (H : ℝ) := by
        have hx : ((N : ℝ) / M ^ 3) / 2 ≤ (H : ℝ) := by linarith
        exact hx
      have hHhalf : (N : ℝ) / (2 * M ^ 3) ≤ (H : ℝ) :=
        (by ring : (N : ℝ) / (2 * M ^ 3) = ((N : ℝ) / M ^ 3) / 2).le.trans hHhalfX
      have htwo : 2 ≤ (N : ℝ) ^ (r' - 3 * κ) := by
        calc
          2 ≤ (N : ℝ) ^ (r' / 2 - 3 * κ) := hNexpN
          _ ≤ (N : ℝ) ^ (r' - 3 * κ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have hprod : 2 * (N : ℝ) ^ (1 - r') ≤ (N : ℝ) ^ (1 - 3 * κ) := by
        calc
          _ ≤ (N : ℝ) ^ (r' - 3 * κ) * (N : ℝ) ^ (1 - r') :=
            mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hNpos.le _)
          _ = (N : ℝ) ^ (1 - 3 * κ) := by
            rw [← Real.rpow_add hNpos]
            exact congrArg (fun z : ℝ => (N : ℝ) ^ z) (by ring)
      have hHlower : (N : ℝ) ^ (1 - r') ≤ (H : ℝ) := by
        have hxprod : 2 * (N : ℝ) ^ (1 - r') ≤ (N : ℝ) / M ^ 3 := hprod.trans hxpow
        linarith [hHhalfX]
      have hM3one : 1 ≤ M ^ 3 := one_le_pow₀ hM1r
      have hHN : (H : ℝ) ≤ (N : ℝ) := by
        calc
          (H : ℝ) ≤ (N : ℝ) / M ^ 3 := hHle
          _ ≤ (N : ℝ) := by
            apply (div_le_iff₀ (by positivity : 0 < M ^ 3)).mpr
            nlinarith
      have hMfour : M ^ 4 ≤ (N : ℝ) ^ (4 * κ) := by
        calc
          M ^ 4 ≤ ((N : ℝ) ^ κ) ^ 4 := pow_le_pow_left₀ hMpos.le hMκ 4
          _ = ((N : ℝ) ^ κ) ^ ((4 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
          _ = (N : ℝ) ^ (κ * 4) := (Real.rpow_mul hNpos.le _ _).symm
          _ = (N : ℝ) ^ (4 * κ) := by congr 1 ; ring
      have hdiv6 : 6 ≤ (N : ℝ) / (2 * M ^ 4) := by
        calc
          6 = (1 / 2 : ℝ) * 12 := by norm_num
          _ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (1 - 4 * κ) :=
            mul_le_mul_of_nonneg_left hNHN (by norm_num)
          _ = (N : ℝ) / (2 * (N : ℝ) ^ (4 * κ)) := by
            rw [Real.rpow_sub hNpos, Real.rpow_one]
            ring
          _ ≤ (N : ℝ) / (2 * M ^ 4) :=
            div_le_div_of_nonneg_left hNpos.le (by positivity) (by nlinarith [hMfour])
      have hHq : (N : ℝ) / (2 * M ^ 4) ≤ (H : ℝ) / q := by
        have hinv : 1 / M ≤ 1 / (q : ℝ) :=
          one_div_le_one_div_of_le (by positivity) hqM
        calc
          (N : ℝ) / (2 * M ^ 4) = ((N : ℝ) / (2 * M ^ 3)) * (1 / M) := by
            field_simp
          _ ≤ (H : ℝ) * (1 / (q : ℝ)) :=
            mul_le_mul hHhalf hinv (by positivity) (by positivity)
          _ = (H : ℝ) / q := by ring
      have hHq6 : 6 ≤ (H : ℝ) / q := hdiv6.trans hHq
      have hqpos : 0 < q := by omega
      have hcount_lower (a : ℕ) (ha : a < q) (x : ℕ) (hx : x ∈ Finset.Ico N (2 * N)) :
          (N : ℝ) / (6 * M ^ 4) ≤
            (((Finset.Ioc x (x + H)).filter (fun n => n % q = a)).card : ℝ) := by
        have habs := MobiusHeisenberg.ModelComparison.window_residue_count_sub_le (k := q) (a := a) hqpos ha
          (x := (x : ℝ)) (h := (H : ℝ)) (by positivity) (by positivity)
        rw [win_count_at_nat] at habs
        have hcard : (H : ℝ) / q - 2 ≤
            (((Finset.Ioc x (x + H)).filter (fun n => n % q = a)).card : ℝ) := by
          have habs' := abs_le.mp habs
          linarith [habs'.1]
        have hthird : ((H : ℝ) / q) / 3 ≤ (H : ℝ) / q - 2 := by linarith
        calc
          (N : ℝ) / (6 * M ^ 4) = ((N : ℝ) / (2 * M ^ 4)) / 3 := by ring
          _ ≤ ((H : ℝ) / q) / 3 :=
            div_le_div_of_nonneg_right hHq (by norm_num)
          _ ≤ (H : ℝ) / q - 2 := hthird
          _ ≤ _ := hcard
      let δ : ℝ := M ^ (C - b * A)
      have hδpos : 0 < δ := Real.rpow_pos_of_pos hMpos _
      have hpow18 : 18 * M ^ (C - b * A + 4) ≤ 1 := by
        have he : C - b * A + 4 ≤ -10 := by nlinarith [hbA, hC, hk]
        calc
          18 * M ^ (C - b * A + 4) ≤ 18 * (2 : ℝ) ^ (-10 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            calc
              M ^ (C - b * A + 4) ≤ (2 : ℝ) ^ (C - b * A + 4) :=
                Real.rpow_le_rpow_of_nonpos (x := (2 : ℝ)) (y := M)
                  (z := C - b * A + 4) (by norm_num) hM2 (by linarith)
              _ ≤ (2 : ℝ) ^ (-10 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) he
          _ ≤ 1 := by norm_num [Real.rpow_neg, Real.rpow_natCast]
      have hδlong : δ * (3 * (N : ℝ)) ≤ (N : ℝ) / (6 * M ^ 4) := by
        have hp : 18 * δ * M ^ 4 ≤ 1 := by
          calc
            18 * δ * M ^ 4 = 18 * (M ^ (C - b * A) * M ^ 4) := by dsimp [δ]; ring
            _ = 18 * M ^ (C - b * A + 4) :=
              congrArg (fun z : ℝ => 18 * z)
                (Real.rpow_add_natCast hMpos.ne' (C - b * A) 4).symm
            _ ≤ 1 := hpow18
        apply (le_div_iff₀ (by positivity : 0 < 6 * M ^ 4)).mpr
        calc
          δ * (3 * (N : ℝ)) * (6 * M ^ 4) = (N : ℝ) * (18 * δ * M ^ 4) := by ring
          _ ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hp hNpos.le
          _ = (N : ℝ) := mul_one _
      let T : ℝ := M ^ Dexp
      let E : ℝ := (b * A - C) / 2
      have hDpos : 0 < Dexp := by linarith [hD, hC]
      have hTnat : T ^ Am = M ^ (Dexp * (Am : ℝ)) := by
        dsimp [T]
        simpa only [Real.rpow_natCast] using (Real.rpow_mul hMpos.le Dexp (Am : ℝ)).symm
      have hT2 : 2 ≤ T := by
        have h1 : M ≤ M ^ Dexp := by
          have hh := Real.rpow_le_rpow_of_exponent_le hM1r
            (show (1 : ℝ) ≤ Dexp by linarith)
          simpa only [Real.rpow_one] using hh
        exact hM2.trans h1
      have hQT : M ^ C ≤ T := by
        exact Real.rpow_le_rpow_of_exponent_le hM1r (by linarith)
      have hlogT : Real.log ((3 * N : ℕ) : ℝ) ≤ T := by
        calc
          _ ≤ M₀ := by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hM₀log
          _ ≤ M := hM₀M
          _ ≤ M ^ Dexp := by
            have := Real.rpow_le_rpow_of_exponent_le hM1r (show (1 : ℝ) ≤ Dexp by linarith)
            simpa using this
      have hκE : κ * E ≤ 1 / 2 := by
        calc
          κ * E ≤ ρ * (CA + 1) * E := by
            dsimp [κ]
            have hca : ρ * CA ≤ ρ * (CA + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) hρ.le
            exact mul_le_mul_of_nonneg_right hca hEpos.le
          _ ≤ 1 / 2 := hρE
      have hDk : Dexp * k = E := by
        dsimp [Dexp, E]
        field_simp
      have hTpow : T ^ Am ≤ (3 * N : ℕ) := by
        have hAmk : (Am : ℝ) ≤ k := le_max_left _ _
        calc
          T ^ Am = M ^ (Dexp * (Am : ℝ)) := hTnat
          _ ≤ M ^ (Dexp * k) :=
            Real.rpow_le_rpow_of_exponent_le hM1r
              (mul_le_mul_of_nonneg_left hAmk hDpos.le)
          _ = M ^ E := by rw [hDk]
          _ ≤ (N : ℝ) ^ (κ * E) := by
            calc
              M ^ E ≤ ((N : ℝ) ^ κ) ^ E := Real.rpow_le_rpow hMpos.le hMκ hEpos.le
              _ = (N : ℝ) ^ (κ * E) := (Real.rpow_mul hNpos.le _ _).symm
          _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 hκE
          _ ≤ (N : ℝ) := by
            simpa [Real.rpow_one] using
              (Real.rpow_le_rpow_of_exponent_le hN1 (show (1 / 2 : ℝ) ≤ 1 by norm_num))
          _ ≤ (3 * N : ℕ) := by norm_num; exact_mod_cast (show N ≤ 3 * N by omega)
      have hδTpow : δ * T ^ Am ≤ 1 := by
        have hAmk : (Am : ℝ) ≤ k := le_max_left _ _
        calc
          δ * T ^ Am = M ^ ((C - b * A) + Dexp * (Am : ℝ)) := by
            calc
              δ * T ^ Am = δ * M ^ (Dexp * (Am : ℝ)) := by rw [hTnat]
              _ = M ^ ((C - b * A) + Dexp * (Am : ℝ)) := by
                dsimp [δ]
                exact (Real.rpow_add hMpos (C - b * A) (Dexp * (Am : ℝ))).symm
          _ ≤ M ^ ((C - b * A) + Dexp * k) :=
            Real.rpow_le_rpow_of_exponent_le hM1r
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left hAmk hDpos.le))
          _ = M ^ ((C - b * A) + E) := by rw [hDk]
          _ ≤ 1 := by
            apply Real.rpow_le_one_of_one_le_of_nonpos hM1r
            dsimp [E]
            have hbAC : C ≤ b * A := by linarith only [heθ, hC]
            linarith only [hbAC]
      have hqQ : (q : ℝ) ≤ M ^ C := by
        calc
          (q : ℝ) ≤ M := hqM
          _ ≤ M ^ C := by
            calc
              M = M ^ (1 : ℝ) := (Real.rpow_one M).symm
              _ ≤ M ^ C := Real.rpow_le_rpow_of_exponent_le hM1r hC
      let Bμ : ℝ := 3 * (N : ℝ) * M ^ C / T
      let Bθ : ℝ := 2 * δ * M ^ C * (H : ℝ)
      let B : ℝ := Bμ + Bθ
      have hweight : ∀ n : ℕ, ‖(((μ n : ℤ) : ℂ) - (θ n : ℂ))‖ ≤ 3 := by
        intro n
        exact norm_weight_le_three (n := n) hN hq1 hq3N hθ
      have hwindow : ∀ x ∈ Finset.Ico N (2 * N),
          ‖∑ n ∈ Finset.Ioc x (x + H),
            (((μ n : ℤ) : ℂ) - (θ n : ℂ)) * Ψ (orbit n)‖ ≤
            (q : ℝ) * B + 3 * (H : ℝ) * (C / M) +
              ∑ a ∈ range q,
                |∑ n ∈ (Finset.Ioc x (x + H)).filter (fun n => n % q = a),
                  (((μ n : ℤ) : ℝ) - θ n)| := by
        intro x hx
        have hmods : ∀ a : ℕ, a < q →
            ∃ (X : Type) (D : MobiusHeisenberg.Literature.GreenTao.LeibmanData X d m C₀ (M ^ C)) (o' : ℤ → X)
              (V₀ : X → ℂ) (c : ℂ),
              o' ∈ D.orbits ∧ D.totally_equidistributed o' δ (3 * N) ∧
              D.IsLip V₀ (M ^ C) ∧ D.mean V₀ = 0 ∧ ‖c‖ ≤ 1 ∧
              ∀ n ∈ Finset.Ioc x (x + H), n % q = a →
                ‖Ψ (orbit n) - (V₀ (o' (n : ℤ)) + c)‖ ≤ C / M :=
          fun a ha => hfacN Ψ hΨ hLipM₀ a ha x hx
        choose X D o' V₀ c horb htot hlip hmean hcn happrox using hmods
        let Ac : ℕ → ℂ := fun n =>
          let ha : n % q < q := Nat.mod_lt _ hqpos
          V₀ (n % q) ha (o' (n % q) ha (n : ℤ)) + c (n % q) ha
        have herr : ∀ n ∈ Finset.Ioc x (x + H), ‖Ψ (orbit n) - Ac n‖ ≤ C / M := by
          intro n hn
          have ha : n % q < q := Nat.mod_lt _ hqpos
          simpa [Ac] using happrox (n % q) ha n hn rfl
        have hcenter : ∀ a < q,
            ‖∑ n ∈ (Finset.Ioc x (x + H)).filter (fun n => n % q = a),
              (((μ n : ℤ) : ℂ) - (θ n : ℂ)) * Ac n‖ ≤
            B + |∑ n ∈ (Finset.Ioc x (x + H)).filter (fun n => n % q = a),
              (((μ n : ℤ) : ℝ) - θ n)| := by
          intro a ha
          let P := (Finset.Ioc x (x + H)).filter (fun n => n % q = a)
          let VV : ℕ → ℂ := fun n => V₀ a ha (o' a ha (n : ℤ))
          have hB0 : x + H ≤ 3 * N := by
            have hHn : H ≤ N := by exact_mod_cast hHN
            have hx' := Finset.mem_Ico.mp hx
            omega
          have hμlocal : ‖∑ n ∈ P, ((μ n : ℤ) : ℂ) * VV n‖ ≤ Bμ := by
            have hh := hmob (X a ha) (M ^ C) (D a ha) T δ (M ^ C) (3 * N) q a x (x + H)
              (o' a ha) (V₀ a ha) hT2 hQT hlogT hTpow hB0 hδpos hδTpow hq1 hqQ
              (horb a ha) (by simpa [δ] using htot a ha) (hlip a ha) (hmean a ha)
            simpa [P, VV, Bμ, Nat.ModEq, Nat.mod_eq_of_lt ha,
              mul_comm, mul_left_comm, mul_assoc] using hh
          have hlong : δ * (3 * (N : ℝ)) ≤ (P.card : ℝ) :=
            hδlong.trans (hcount_lower a ha x hx)
          have hθlocal : ‖∑ n ∈ P, (θ n : ℂ) * VV n‖ ≤ Bθ := by
            have hp := hper (X a ha) (M ^ C) (D a ha) δ (M ^ C) (3 * N) q a x (x + H)
              (o' a ha) (V₀ a ha) θ (MobiusHeisenberg.PeriodicModel.theta_periodic hθ) hq1 hB0
              (by simpa [δ] using htot a ha) (hlip a ha) (hmean a ha)
              (by simpa [P, Nat.ModEq, Nat.mod_eq_of_lt ha] using hlong)
            have hP : (P.card : ℝ) ≤ (H : ℝ) := by
              dsimp [P]
              exact_mod_cast card_progression_le (q := q) (H := H) (x := x) (a := a)
            have hp' : ‖∑ n ∈ P, (θ n : ℂ) * VV n‖ ≤
                |θ a| * δ * M ^ C * (P.card : ℝ) := by
              simpa [P, VV, Nat.ModEq, Nat.mod_eq_of_lt ha] using hp
            calc
              _ ≤ |θ a| * δ * M ^ C * P.card := hp'
              _ ≤ 2 * δ * M ^ C * P.card := by
                have habs := MobiusHeisenberg.PeriodicModel.theta_abs_le_two hN hq1 hq3N hθ a
                have hbase : 0 ≤ δ * M ^ C := by positivity
                have hh := mul_le_mul_of_nonneg_right habs hbase
                calc
                  |θ a| * δ * M ^ C * (P.card : ℝ) =
                      (|θ a| * (δ * M ^ C)) * (P.card : ℝ) := by ring
                  _ ≤ (2 * (δ * M ^ C)) * (P.card : ℝ) :=
                    mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)
                  _ = 2 * δ * M ^ C * (P.card : ℝ) := by ring
              _ ≤ 2 * δ * M ^ C * (H : ℝ) := by
                exact mul_le_mul_of_nonneg_left hP (by positivity)
          have hc := centered_progression_norm_le P VV (c a ha) θ Bμ Bθ hμlocal hθlocal (hcn a ha)
          have hAc : ∀ n ∈ P, Ac n = VV n + c a ha := by
            intro n hn
            have hnmod : n % q = a := (Finset.mem_filter.mp hn).2
            subst a
            rfl
          have hsumEq : (∑ n ∈ P, (((μ n : ℤ) : ℂ) - (θ n : ℂ)) * Ac n) =
              ∑ n ∈ P, (((μ n : ℤ) : ℂ) - (θ n : ℂ)) * (VV n + c a ha) := by
            apply Finset.sum_congr rfl
            intro n hn
            rw [hAc n hn]
          rw [hsumEq]
          exact hc
        have hw := window_norm_le_of_residue_bounds hqpos
          (F := fun n => Ψ (orbit n)) (A := Ac) (θ := θ) (ε := C / M) (B := B)
          (by positivity) hweight herr hcenter
        convert hw using 1
      let bb : ℕ → ℂ := fun n => (((μ n : ℤ) : ℂ) - (θ n : ℂ)) * Ψ (orbit n)
      have hb : ∀ n, ‖bb n‖ ≤ 3 := by
        intro n
        dsimp [bb]
        calc
          _ ≤ ‖(((μ n : ℤ) : ℂ) - (θ n : ℂ))‖ * ‖Ψ (orbit n)‖ := norm_mul_le _ _
          _ ≤ 3 * 1 := mul_le_mul (hweight n) (hΨ _) (norm_nonneg _) (by norm_num)
          _ = 3 := by ring
      let R : ℝ := ∑ x ∈ Finset.Ico N (2 * N),
        ‖∑ n ∈ Finset.Ioc x (x + H), bb n‖
      let Esum : ℝ := ∑ x ∈ Finset.Ico N (2 * N), ∑ a ∈ range q,
        |∑ n ∈ (Finset.Ioc x (x + H)).filter (fun n => n % q = a),
          (((μ n : ℤ) : ℝ) - θ n)|
      have hEsum : Esum ≤ (N : ℝ) * (Real.sqrt ε * H + 4 * (q : ℝ)) :=
        eq12_integer_sum_bound hN (hθ12 (H : ℝ) hHlower hHN)
      have hNcard : (Finset.Ico N (2 * N)).card = N := by simp; omega
      have hR0 : R ≤ (N : ℝ) * ((q : ℝ) * B + 3 * (H : ℝ) * (C / M)) + Esum := by
        calc
          R = ∑ x ∈ Finset.Ico N (2 * N),
              ‖∑ n ∈ Finset.Ioc x (x + H), bb n‖ := rfl
          _ ≤ ∑ x ∈ Finset.Ico N (2 * N),
              ((q : ℝ) * B + 3 * (H : ℝ) * (C / M) +
                ∑ a ∈ range q,
                  |∑ n ∈ (Finset.Ioc x (x + H)).filter (fun n => n % q = a),
                    (((μ n : ℤ) : ℝ) - θ n)|) := by
            apply Finset.sum_le_sum
            intro x hx
            simpa [bb] using hwindow x hx
          _ = (N : ℝ) * ((q : ℝ) * B + 3 * (H : ℝ) * (C / M)) + Esum := by
            simp [Esum, Finset.sum_add_distrib, hNcard]
            ring
      have hR : R ≤ (N : ℝ) * ((q : ℝ) * B + 3 * (H : ℝ) * (C / M)) +
          (N : ℝ) * (Real.sqrt ε * H + 4 * (q : ℝ)) := by
        linarith only [hR0, hEsum]
      have hHr : 0 < (H : ℝ) := by exact_mod_cast hHpos
      have hnorm' : ‖(1 / (N : ℂ)) * ∑ n ∈ Finset.Ioc N (2 * N), bb n‖ ≤
          (q : ℝ) * (3 * (N : ℝ) * M ^ C / T) / (H : ℝ) +
          2 * (q : ℝ) * δ * M ^ C + 3 * C / M + Real.sqrt ε +
          4 * (q : ℝ) / (H : ℝ) + 6 * (H : ℝ) / N := by
        have hR' := hR
        calc
          _ ≤ (1 / ((N : ℝ) * H)) * R + 2 * (H : ℝ) * 3 / N :=
            normalized_sum_le_windows bb hb N H hHpos
          _ ≤ (1 / ((N : ℝ) * H)) *
              ((N : ℝ) * ((q : ℝ) * B + 3 * (H : ℝ) * (C / M)) +
                (N : ℝ) * (Real.sqrt ε * H + 4 * (q : ℝ))) +
              2 * (H : ℝ) * 3 / N :=
            add_le_add
              (mul_le_mul_of_nonneg_left hR' (by positivity)) le_rfl
          _ = _ := by
            dsimp [B, Bμ, Bθ]
            field_simp
            ring
      have hTpos : 0 < T := Real.rpow_pos_of_pos hMpos _
      have hinvH : 1 / (H : ℝ) ≤ 2 * M ^ 3 / N := by
        have hh := one_div_le_one_div_of_le (show 0 < (N : ℝ) / (2 * M ^ 3) by positivity) hHhalf
        convert hh using 1 ; field_simp
      have hpow3 : M ^ (C + 3) = M ^ C * M ^ 3 :=
        Real.rpow_add_natCast hMpos.ne' C 3
      have hpow4 : M ^ (C + 4) = M ^ C * M ^ 4 :=
        Real.rpow_add_natCast hMpos.ne' C 4
      have hterm1 : (q : ℝ) * (3 * (N : ℝ) * M ^ C / T) / (H : ℝ) ≤
          6 * M ^ (C + 4 - Dexp) := by
        calc
          (q : ℝ) * (3 * (N : ℝ) * M ^ C / T) / (H : ℝ) =
              ((q : ℝ) * (3 * (N : ℝ) * M ^ C / T)) * (1 / (H : ℝ)) := by ring
          _ ≤ ((q : ℝ) * (3 * (N : ℝ) * M ^ C / T)) * (2 * M ^ 3 / N) :=
            mul_le_mul_of_nonneg_left hinvH (by positivity)
          _ = 6 * (q : ℝ) * M ^ (C + 3) / T := by
            rw [hpow3]
            field_simp
            ring
          _ ≤ 6 * M * M ^ (C + 3) / T := by
            have hh := mul_le_mul_of_nonneg_right hqM
              (show 0 ≤ M ^ (C + 3) / T by positivity)
            calc
              6 * (q : ℝ) * M ^ (C + 3) / T =
                  6 * ((q : ℝ) * (M ^ (C + 3) / T)) := by ring
              _ ≤ 6 * (M * (M ^ (C + 3) / T)) :=
                mul_le_mul_of_nonneg_left hh (by norm_num)
              _ = 6 * M * M ^ (C + 3) / T := by ring
          _ = 6 * M ^ (C + 4) / T := by
            rw [hpow3, hpow4]
            ring
          _ = 6 * M ^ (C + 4 - Dexp) := by
            rw [Real.rpow_sub hMpos]
            ring
      have hterm2 : 2 * (q : ℝ) * δ * M ^ C ≤ 2 * M ^ (2 * C - b * A + 1) := by
        calc
          2 * (q : ℝ) * δ * M ^ C ≤ 2 * M * δ * M ^ C := by
            have hh := mul_le_mul_of_nonneg_left hqM
              (show 0 ≤ 2 * δ * M ^ C by positivity)
            nlinarith only [hh]
          _ = 2 * M ^ (2 * C - b * A + 1) := by
            dsimp [δ]
            calc
              2 * M * M ^ (C - b * A) * M ^ C =
                  2 * (M ^ (C - b * A) * M ^ C * M) := by ring
              _ = 2 * (M ^ ((C - b * A) + C) * M) := by
                rw [Real.rpow_add hMpos (C - b * A) C]
              _ = 2 * M ^ (((C - b * A) + C) + 1) := by
                rw [Real.rpow_add hMpos ((C - b * A) + C) 1, Real.rpow_one]
              _ = 2 * M ^ (2 * C - b * A + 1) :=
                congrArg (fun z : ℝ => 2 * M ^ z) (by ring)
      have hterm3 : 3 * C / M ≤ 3 * C * (N : ℝ) ^ e3 := by
        have hh := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hNpos ρ) hMpow
        dsimp [e3]
        calc
          3 * C / M = (3 * C) * (1 / M) := by ring
          _ ≤ (3 * C) * (1 / (N : ℝ) ^ ρ) :=
            mul_le_mul_of_nonneg_left hh (by positivity)
          _ = 3 * C * (N : ℝ) ^ e3 := by
            dsimp [e3]
            simp [Real.rpow_neg, one_div]
      have hquarter1 : (q : ℝ) / (H : ℝ) ≤ 2 * M ^ 4 / N := by
        calc
          (q : ℝ) / (H : ℝ) ≤ M / (H : ℝ) :=
            div_le_div_of_nonneg_right hqM (by positivity)
          _ = M * (1 / (H : ℝ)) := by ring
          _ ≤ M * (2 * M ^ 3 / N) := mul_le_mul_of_nonneg_left hinvH hMpos.le
          _ = 2 * M ^ 4 / N := by ring
      have hterm4 : 4 * (q : ℝ) / (H : ℝ) ≤ 8 * (N : ℝ) ^ e4 := by
        calc
          4 * (q : ℝ) / (H : ℝ) = 4 * ((q : ℝ) / (H : ℝ)) := by ring
          _ ≤ 4 * (2 * M ^ 4 / N) := mul_le_mul_of_nonneg_left hquarter1 (by norm_num)
          _ = 8 * (M ^ 4 / N) := by ring
          _ ≤ 8 * ((N : ℝ) ^ (4 * κ) / N) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hMfour hNpos.le) (by norm_num)
          _ = 8 * (N : ℝ) ^ e4 := by
            dsimp [e4]
            rw [Real.rpow_sub hNpos, Real.rpow_one]
      have hMneg : M ^ (-3 : ℝ) = 1 / M ^ 3 := by
        simp [ one_div]
      have hterm5 : 6 * (H : ℝ) / N ≤ 6 * (N : ℝ) ^ e5 := by
        have hHNdiv : (H : ℝ) / N ≤ 1 / M ^ 3 := by
          calc
            (H : ℝ) / N ≤ ((N : ℝ) / M ^ 3) / N :=
              div_le_div_of_nonneg_right hHle hNpos.le
            _ = 1 / M ^ 3 := by field_simp
        have hneg : M ^ (-3 : ℝ) ≤ (N : ℝ) ^ e5 := by
          calc
            M ^ (-3 : ℝ) ≤ ((N : ℝ) ^ ρ) ^ (-3 : ℝ) :=
              Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hNpos ρ) hMpow (by norm_num)
            _ = (N : ℝ) ^ (ρ * (-3)) := (Real.rpow_mul hNpos.le _ _).symm
            _ = (N : ℝ) ^ e5 := by
              dsimp [e5]
              congr 1 ; ring
        calc
          6 * (H : ℝ) / N = 6 * ((H : ℝ) / N) := by ring
          _ ≤ 6 * (1 / M ^ 3) := mul_le_mul_of_nonneg_left hHNdiv (by norm_num)
          _ = 6 * M ^ (-3 : ℝ) := by rw [hMneg]
          _ ≤ 6 * (N : ℝ) ^ e5 := mul_le_mul_of_nonneg_left hneg (by norm_num)
      have hterm1N : (q : ℝ) * (3 * (N : ℝ) * M ^ C / T) / (H : ℝ) ≤
          6 * (N : ℝ) ^ e1 := by
        have hexp : C + 4 - Dexp ≤ 0 := by linarith
        apply hterm1.trans
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        calc
          M ^ (C + 4 - Dexp) ≤ ((N : ℝ) ^ ρ) ^ (C + 4 - Dexp) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hNpos ρ) hMpow hexp
          _ = (N : ℝ) ^ (ρ * (C + 4 - Dexp)) :=
            (Real.rpow_mul hNpos.le _ _).symm
          _ = (N : ℝ) ^ e1 := rfl
      have hterm2N : 2 * (q : ℝ) * δ * M ^ C ≤ 2 * (N : ℝ) ^ e2 := by
        apply hterm2.trans
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        calc
          M ^ (2 * C - b * A + 1) ≤ ((N : ℝ) ^ ρ) ^ (2 * C - b * A + 1) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hNpos ρ) hMpow (by linarith)
          _ = (N : ℝ) ^ (ρ * (2 * C - b * A + 1)) :=
            (Real.rpow_mul hNpos.le _ _).symm
          _ = (N : ℝ) ^ e2 := rfl
      have hfinal : ‖(1 / (N : ℂ)) * ∑ n ∈ Finset.Ioc N (2 * N), bb n‖ ≤
          Real.sqrt ε + 6 * (N : ℝ) ^ e1 + 2 * (N : ℝ) ^ e2 +
            (3 * C) * (N : ℝ) ^ e3 + 8 * (N : ℝ) ^ e4 + 6 * (N : ℝ) ^ e5 := by
        calc
          _ ≤ (q : ℝ) * (3 * (N : ℝ) * M ^ C / T) / (H : ℝ) +
              2 * (q : ℝ) * δ * M ^ C + 3 * C / M + Real.sqrt ε +
              4 * (q : ℝ) / (H : ℝ) + 6 * (H : ℝ) / N := hnorm'
          _ ≤ 6 * (N : ℝ) ^ e1 + 2 * (N : ℝ) ^ e2 +
              (3 * C) * (N : ℝ) ^ e3 + Real.sqrt ε +
              8 * (N : ℝ) ^ e4 + 6 * (N : ℝ) ^ e5 := by
            linarith only [hterm1N, hterm2N, hterm3, hterm4, hterm5]
          _ = _ := by ring
      refine ⟨q, hq1, ?_, θ, hθ, ?_⟩
      · calc
          (q : ℝ) ≤ M := hqM
          _ ≤ (N : ℝ) ^ κ := hMκ
          _ ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      · change ‖(1 / (N : ℂ)) * ∑ n ∈ Finset.Ioc N (2 * N), bb n‖ ≤
          2 * Real.sqrt ε + err N
        rw [show err N = 6 * (N : ℝ) ^ e1 + 2 * (N : ℝ) ^ e2 +
          (3 * C) * (N : ℝ) ^ e3 + 8 * (N : ℝ) ^ e4 + 6 * (N : ℝ) ^ e5 by
            simp [err, show ¬ N < N₀ by omega]]
        linarith [hfinal, Real.sqrt_nonneg ε]

end MobiusHeisenberg.Nilsequence.GrowthComparison
