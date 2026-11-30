import MobiusHeisenberg.Defs
import MobiusHeisenberg.External
import MobiusHeisenberg.Lemma2.Eq7.SmallConductorAux


section

open scoped ArithmeticFunction.Moebius

namespace MobiusHeisenberg.PeriodicModel.SmallConductor

open SmallConductor in
/-- Estimate (7): small-conductor model coefficients are `O((log N)^{-A})`, uniformly for `q ≤ N^{1/10}` and squarefree `d ≤ (log N)^B`. -/
theorem coefficient_abs_le [Fact MobiusHeisenberg.Literature.SiegelWalfisz.coprime_moebius_character_bound] :
    ∀ A B E : ℝ, 0 < A → 0 < B → 0 < E → ∃ C : ℝ, ∀ N : ℕ, 3 ≤ N → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) → ∀ d : ℕ, d ∣ q → Squarefree d →
      (d : ℝ) ≤ (Real.log N) ^ B → ∀ χ : DirichletCharacter ℝ (q / d),
      (χ.conductor : ℝ) ≤ (Real.log N) ^ E →
        |MobiusHeisenberg.PeriodicModel.coefficient N q d χ| ≤ C * (Real.log N) ^ (-A) := by
  intro A B E hA hB hE
  obtain ⟨C, x₀, hC⟩ := MobiusHeisenberg.Literature.SiegelWalfisz.coprime_sw (A + 1) (E + 1)
    (by linarith) (by linarith)
  let α : ℝ := 9 / 10
  let K : ℝ := 4
  have hα : 0 < α := by norm_num [α]
  have hK : 0 < K := by norm_num [K]
  have hα1 : α ≤ 1 := by norm_num [α]
  have hpow : Filter.Tendsto (fun n : ℕ => 3 * (n : ℝ) ^ α) Filter.atTop Filter.atTop := by
    have ht := tendsto_rpow_atTop hα
    have hc : Filter.Tendsto (fun x : ℝ => 3 * x ^ α) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (f := fun x : ℝ => x ^ α) (r := 3) (by norm_num) ht
    exact hc.comp tendsto_natCast_atTop_atTop
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      x₀ ≤ 3 * (n : ℝ) ^ α ∧ α ^ (-(E + 1)) ≤ Real.log (n : ℝ) :=
    (hpow.eventually_ge_atTop x₀).and
      (hlog.eventually_ge_atTop (α ^ (-(E + 1))))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hev
  let M : ℝ := max 1 (Real.log (N₀ : ℝ))
  refine ⟨max (C * K * α ^ (-(A + 1))) (K * M ^ (A + 1)), ?_⟩
  intro N hN q hq hqN d hd hdsq hdlog χ hχcond
  have hNpos : 0 < N := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hNR1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hq
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hdQ : (d : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq hd
  have hdle : (d : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := hdQ.trans hqN
  let L : ℝ := Real.log (N : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hL0 : 0 ≤ L := hL.le
  have hL23 : (2 / 3 : ℝ) ≤ L := by
    have h3 : (2 / 3 : ℝ) ≤ Real.log 3 := by
      have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 3 by norm_num)
      rw [show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num, Real.log_inv] at hh
      norm_num at hh ⊢
      linarith
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 3)
      (show (3 : ℝ) ≤ N by exact_mod_cast hN)
    dsimp [L]
    linarith
  have hlogq : Real.log (q : ℝ) ≤ (1 / 10 : ℝ) * L := by
    have hh := Real.log_le_log hqR hqN
    rwa [Real.log_rpow hNR] at hh
  let Q : ℕ := q / d
  have hQpos : 0 < Q := Nat.div_pos (Nat.le_of_dvd hq hd) hdpos
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQpos
  have hQq : (Q : ℝ) ≤ q := by exact_mod_cast Nat.div_le_self q d
  have hlogQ : Real.log (Q : ℝ) ≤ (1 / 10 : ℝ) * L :=
    (Real.log_le_log hQR hQq).trans hlogq
  have hratio : (Q : ℝ) / (Nat.totient Q : ℝ) ≤ (1 / 5 : ℝ) * L + 2 := by
    calc
      (Q : ℝ) / (Nat.totient Q : ℝ) ≤ 2 * (Real.log (Q : ℝ) + 1) :=
        totient_ratio_le_log Q hQpos
      _ ≤ 2 * ((1 / 10 : ℝ) * L + 1) := by linarith
      _ = (1 / 5 : ℝ) * L + 2 := by ring
  by_cases hlarge : N₀ ≤ N
  · have hlargeFacts := hN₀ N hlarge
    have hxlow : 3 * (N : ℝ) ^ α ≤ 3 * (N : ℝ) / (d : ℝ) := by
      apply (le_div_iff₀ hdR).2
      have hprod : (N : ℝ) ^ α * (d : ℝ) ≤ (N : ℝ) := by
        calc
          (N : ℝ) ^ α * (d : ℝ) ≤ (N : ℝ) ^ α * (N : ℝ) ^ (1 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_left hdle (Real.rpow_nonneg hNR.le α)
          _ = (N : ℝ) ^ (α + 1 / 10 : ℝ) := (Real.rpow_add hNR α (1 / 10 : ℝ)).symm
          _ = (N : ℝ) := by rw [show α + 1 / 10 = 1 by norm_num [α], Real.rpow_one]
      nlinarith
    let x : ℝ := 3 * (N : ℝ) / (d : ℝ)
    have hxpos : 0 < x := by dsimp [x]; positivity
    have hx3 : 3 ≤ x := by
      have hp : (1 : ℝ) ≤ (N : ℝ) ^ α := Real.one_le_rpow hNR1 hα.le
      dsimp [x]
      linarith
    have hx1 : 1 ≤ x := by linarith
    have hx0 : x₀ ≤ x := hlargeFacts.1.trans hxlow
    have hlogx : α * L ≤ Real.log x := by
      have hh := Real.log_le_log (by positivity : 0 < 3 * (N : ℝ) ^ α) hxlow
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hNR] at hh
      have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      change Real.log 3 + α * Real.log (N : ℝ) ≤ Real.log x at hh
      change α * Real.log (N : ℝ) ≤ Real.log x
      linarith
    have hNpow : (N : ℝ) ≤ (N : ℝ) ^ (2 * α) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hNR1
        (show (1 : ℝ) ≤ 2 * α by norm_num [α])
    have hx2N : (N : ℝ) ≤ x ^ 2 := by
      have hbase : 0 ≤ 3 * (N : ℝ) ^ α := by positivity
      calc
        (N : ℝ) ≤ (N : ℝ) ^ (2 * α) := hNpow
        _ = ((N : ℝ) ^ α) ^ 2 := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ α) 2, ← Real.rpow_mul hNR.le]
          congr 1
          ring
        _ ≤ (3 * (N : ℝ) ^ α) ^ 2 :=
          pow_le_pow_left₀ (Real.rpow_nonneg hNR.le α) (by linarith) 2
        _ ≤ x ^ 2 := pow_le_pow_left₀ hbase hxlow 2
    have hqN' : (q : ℝ) ≤ (N : ℝ) := by
      calc
        (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := hqN
        _ ≤ (N : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_le hNR1
            (show (1 / 10 : ℝ) ≤ 1 by norm_num)
    have hqx : (q : ℝ) ≤ x ^ 2 := hqN'.trans hx2N
    let : NeZero Q := ⟨Nat.ne_of_gt hQpos⟩
    let : NeZero (to_complex χ).conductor :=
      ⟨DirichletCharacter.conductor_ne_zero (to_complex χ)⟩
    have hc_le : ((to_complex χ).conductor : ℝ) ≤ L ^ E := by
      calc
        ((to_complex χ).conductor : ℝ) ≤ (χ.conductor : ℝ) := by
          exact_mod_cast conductor_to_complex_le χ
        _ ≤ L ^ E := hχcond
    have hfac : 1 ≤ α ^ (E + 1) * L := by
      have hh : α ^ (-(E + 1)) ≤ L := hlargeFacts.2
      rw [Real.rpow_neg hα.le] at hh
      simpa [mul_comm] using
        (inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hα (E + 1))).mp hh
    have hLE : L ^ E ≤ (α * L) ^ (E + 1) := by
      have hLpow : L ^ (E + 1) = L ^ E * L := by
        simpa using Real.rpow_add hL E 1
      rw [Real.mul_rpow hα.le hL.le, hLpow]
      calc
        L ^ E = 1 * L ^ E := by ring
        _ ≤ (α ^ (E + 1) * L) * L ^ E :=
          mul_le_mul_of_nonneg_right hfac (Real.rpow_nonneg hL.le E)
        _ = α ^ (E + 1) * L ^ E * L := by ring
        _ = α ^ (E + 1) * (L ^ E * L) := by ring
    have hcx : ((to_complex χ).conductor : ℝ) ≤
        (Real.log x) ^ (E + 1) := by
      calc
        ((to_complex χ).conductor : ℝ) ≤ L ^ E := hc_le
        _ ≤ (α * L) ^ (E + 1) := hLE
        _ ≤ (Real.log x) ^ (E + 1) :=
          Real.rpow_le_rpow (by positivity) hlogx (by linarith)
    have hfloor : ⌊x⌋₊ = 3 * N / d := by
      dsimp [x]
      simpa using Nat.floor_div_eq_div (3 * N) d
    have hcomplex :
        ‖∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m => Nat.Coprime m q),
          ((μ m : ℤ) : ℂ) * (to_complex χ).primitiveCharacter
            (m : ZMod (to_complex χ).conductor)‖ ≤
        C * x * (Real.log x) ^ (-(A + 1)) := by
      have hh := hC x hx0 q hq hqx (to_complex χ).conductor
        (to_complex χ).primitiveCharacter
        (to_complex χ).primitiveCharacter_isPrimitive
        (primitive_character_to_complex_sq_eq_one χ) hcx
      simpa only [hfloor] using hh
    have hS : |∑ m ∈ Finset.Icc 1 (3 * N / d),
        if Nat.Coprime m d then ((μ m : ℤ) : ℝ) * χ (m : ZMod Q) else 0| =
        ‖∑ m ∈ (Finset.Icc 1 (3 * N / d)).filter (fun m => Nat.Coprime m q),
          ((μ m : ℤ) : ℂ) * (to_complex χ).primitiveCharacter
            (m : ZMod (to_complex χ).conductor)‖ := by
      rw [kappa_sum_eq_filter_q hd χ]
      exact (norm_sum_moebius_primitive_to_complex_of_dvd
        (show q / d ∣ q from ⟨d, by
          simpa [mul_comm] using (Nat.mul_div_cancel' hd).symm⟩) χ).symm
    have hdinv : (d : ℝ) / (3 * (N : ℝ)) = x⁻¹ := by
      dsimp [x]
      field_simp
    have hC0 : 0 ≤ C := by
      have hp : 0 < x * (Real.log x) ^ (-(A + 1)) :=
        mul_pos hxpos (Real.rpow_pos_of_pos (Real.log_pos (show 1 < x by linarith)) _)
      have hnonneg : 0 ≤ C * x * (Real.log x) ^ (-(A + 1)) :=
        (norm_nonneg
          (∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m => Nat.Coprime m q),
            ((μ m : ℤ) : ℂ) * (to_complex χ).primitiveCharacter
              (m : ZMod (to_complex χ).conductor))).trans hcomplex
      nlinarith only [hnonneg, hp]
    have hcomplex' :
        ‖∑ m ∈ (Finset.Icc 1 (3 * N / d)).filter (fun m => Nat.Coprime m q),
          ((μ m : ℤ) : ℂ) * (to_complex χ).primitiveCharacter
            (m : ZMod (to_complex χ).conductor)‖ ≤
        C * x * (Real.log x) ^ (-(A + 1)) := by
      simpa only [hfloor] using hcomplex
    have hlogxpos : 0 < Real.log x := Real.log_pos (show 1 < x by linarith)
    have hratioK : (Q : ℝ) / (Nat.totient Q : ℝ) ≤ K * L := by
      dsimp [K]
      nlinarith only [hratio, hL23]
    have hlogpow : (Real.log x) ^ (-(A + 1)) ≤
        α ^ (-(A + 1)) * L ^ (-(A + 1)) := by
      calc
        (Real.log x) ^ (-(A + 1)) ≤ (α * L) ^ (-(A + 1)) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos hα hL) hlogx (by linarith)
        _ = α ^ (-(A + 1)) * L ^ (-(A + 1)) :=
          Real.mul_rpow hα.le hL.le
    have hkbound : |MobiusHeisenberg.PeriodicModel.coefficient N q d χ| ≤ C * K * α ^ (-(A + 1)) * L ^ (-A) := by
      calc
        |MobiusHeisenberg.PeriodicModel.coefficient N q d χ| =
            ((Q : ℝ) / (Nat.totient Q : ℝ)) * (x⁻¹) *
              |∑ m ∈ Finset.Icc 1 (3 * N / d),
                if Nat.Coprime m d then ((μ m : ℤ) : ℝ) * χ (m : ZMod Q) else 0| := by
          rw [MobiusHeisenberg.PeriodicModel.coefficient, hdinv, abs_mul, abs_mul,
            abs_of_nonneg (by positivity : 0 ≤ (Q : ℝ) / (Nat.totient Q : ℝ)),
            abs_of_nonneg (inv_nonneg.mpr hxpos.le)]
        _ = ((Q : ℝ) / (Nat.totient Q : ℝ)) * x⁻¹ *
            ‖∑ m ∈ (Finset.Icc 1 (3 * N / d)).filter (fun m => Nat.Coprime m q),
              ((μ m : ℤ) : ℂ) * (to_complex χ).primitiveCharacter
                (m : ZMod (to_complex χ).conductor)‖ := by rw [hS]
        _ ≤ ((Q : ℝ) / (Nat.totient Q : ℝ)) * x⁻¹ *
            (C * x * (Real.log x) ^ (-(A + 1))) := by
          apply mul_le_mul_of_nonneg_left hcomplex'
          positivity
        _ = C * ((Q : ℝ) / (Nat.totient Q : ℝ)) * (Real.log x) ^ (-(A + 1)) := by
          calc
            ((Q : ℝ) / (Nat.totient Q : ℝ)) * x⁻¹ *
                (C * x * (Real.log x) ^ (-(A + 1))) =
              (C * ((Q : ℝ) / (Nat.totient Q : ℝ))) *
                ((x⁻¹ * x) * (Real.log x) ^ (-(A + 1))) := by ring
            _ = C * ((Q : ℝ) / (Nat.totient Q : ℝ)) * (Real.log x) ^ (-(A + 1)) := by
              rw [inv_mul_cancel₀ hxpos.ne']
              ring
        _ ≤ C * (K * L) * (α ^ (-(A + 1)) * L ^ (-(A + 1))) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hratioK hC0
          · exact hlogpow
          · exact Real.rpow_nonneg hlogxpos.le _
          · exact mul_nonneg hC0 (mul_nonneg hK.le hL0)
        _ = C * K * α ^ (-(A + 1)) * L ^ (-A) := by
          have hh := Real.rpow_add hL 1 (-(A + 1))
          rw [show (1 : ℝ) + (-(A + 1)) = -A by ring, Real.rpow_one] at hh
          rw [hh]
          ring
    change |MobiusHeisenberg.PeriodicModel.coefficient N q d χ| ≤ max (C * K * α ^ (-(A + 1))) (K * M ^ (A + 1)) * L ^ (-A)
    apply hkbound.trans
    exact mul_le_mul_of_nonneg_right
      (le_max_left (C * K * α ^ (-(A + 1))) (K * M ^ (A + 1)))
      (Real.rpow_nonneg hL0 (-A))
  · have hNlt : N < N₀ := Nat.lt_of_not_ge hlarge
    have hN₀pos : 0 < N₀ := lt_of_le_of_lt (Nat.zero_le N) hNlt
    have hN0R : (0 : ℝ) < N₀ := by exact_mod_cast hN₀pos
    have hNN : (N : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hNlt.le
    have hLM : L ≤ M := by
      dsimp [M]
      exact (Real.log_le_log hNR hNN).trans (le_max_right _ _)
    have hLpow : L ^ (A + 1) ≤ M ^ (A + 1) :=
      Real.rpow_le_rpow hL0 hLM (by linarith)
    have hratioK : (Q : ℝ) / (Nat.totient Q : ℝ) ≤ K * L := by
      dsimp [K]
      nlinarith only [hratio, hL23]
    have hkbound : |MobiusHeisenberg.PeriodicModel.coefficient N q d χ| ≤ K * M ^ (A + 1) * L ^ (-A) := by
      calc
        |MobiusHeisenberg.PeriodicModel.coefficient N q d χ| ≤ (Q : ℝ) / (Nat.totient Q : ℝ) :=
          abs_kappa_le_totient_ratio hNpos hdpos χ
        _ ≤ K * L := hratioK
        _ = K * (L ^ (A + 1) * L ^ (-A)) := by
          have hid : L = L ^ (A + 1) * L ^ (-A) := by
            rw [← Real.rpow_add hL, show A + 1 + -A = 1 by ring, Real.rpow_one]
          exact congrArg (fun t : ℝ => K * t) hid
        _ ≤ K * (M ^ (A + 1) * L ^ (-A)) := by
          gcongr
        _ = K * M ^ (A + 1) * L ^ (-A) := by ring
    change |MobiusHeisenberg.PeriodicModel.coefficient N q d χ| ≤ max (C * K * α ^ (-(A + 1))) (K * M ^ (A + 1)) * L ^ (-A)
    apply hkbound.trans
    exact mul_le_mul_of_nonneg_right
      (le_max_right (C * K * α ^ (-(A + 1))) (K * M ^ (A + 1)))
      (Real.rpow_nonneg hL0 (-A))

end MobiusHeisenberg.PeriodicModel.SmallConductor

end
