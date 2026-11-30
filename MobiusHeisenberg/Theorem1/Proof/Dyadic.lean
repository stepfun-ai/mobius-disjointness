import MobiusHeisenberg.Theorem1.Proof.Averaging
import MobiusHeisenberg.Theorem1.ArithCore
import MobiusHeisenberg.Theorem1.Heisenberg

open scoped ArithmeticFunction.Moebius NNReal
open scoped MobiusHeisenberg.Heisenberg.Metric
open Finset

namespace MobiusHeisenberg.Heisenberg.Skew.Assembly

lemma dyadic_bound_of_window_models
    (b : ℕ → ℂ) (Ψ : MobiusHeisenberg.Heisenberg.Nilmanifold × UnitAddCircle × UnitAddCircle → ℂ)
    (N H : ℕ) (hN : 0 < N) (hH : 0 < H) (τ e Cbad : ℝ)
    (hτ : 0 ≤ τ) (he : 0 ≤ e) (hb : ∀ m, ‖b m‖ ≤ 1)
    (hmodel : ∀ M ∈ Ico N (2 * N), ∃ o ∈ MobiusHeisenberg.Heisenberg.Skew.orbit_nilmanifold_circle_sq,
      ∀ n ∈ Ioc M (M + H),
        ‖b n - ((μ n : ℤ) : ℂ) * Ψ (o n)‖ ≤ e)
    (hbad : (MobiusHeisenberg.Heisenberg.Skew.bad_starts MobiusHeisenberg.Heisenberg.Skew.orbit_nilmanifold_circle_sq Ψ N H τ).card ≤ Cbad) :
    ‖(1 / (N : ℂ)) * ∑ m ∈ Ioc N (2 * N), b m‖ ≤
      2 * (H : ℝ) / N + τ + e + Cbad / (N : ℝ) := by
  classical
  let S := Ico N (2 * N)
  let bad := MobiusHeisenberg.Heisenberg.Skew.bad_starts MobiusHeisenberg.Heisenberg.Skew.orbit_nilmanifold_circle_sq Ψ N H τ
  let W : ℕ → ℂ := fun M => ∑ n ∈ Ioc M (M + H), b n
  have hbaddef (M : ℕ) : M ∈ bad ↔ M ∈ S ∧ ∃ o ∈ MobiusHeisenberg.Heisenberg.Skew.orbit_nilmanifold_circle_sq,
      τ * (H : ℝ) < ‖∑ n ∈ Ioc M (M + H), ((μ n : ℤ) : ℂ) * Ψ (o n)‖ := by
    simp [bad, MobiusHeisenberg.Heisenberg.Skew.bad_starts, S]
  have hW_bound : ∀ M ∈ S, ‖W M‖ ≤
      (if M ∈ bad then (1 : ℝ) else τ + e) * (H : ℝ) := by
    intro M hMS
    by_cases hMb : M ∈ bad
    · rw [ite_eq_left hMb]
      calc
        ‖W M‖ ≤ ∑ n ∈ Ioc M (M + H), ‖b n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Ioc M (M + H), (1 : ℝ) := Finset.sum_le_sum fun n _ => hb n
        _ = (H : ℝ) := by simp []
        _ ≤ 1 * (H : ℝ) := by simp
    · obtain ⟨o, ho, hmo⟩ := hmodel M hMS
      have hgood : ‖∑ n ∈ Ioc M (M + H), ((μ n : ℤ) : ℂ) * Ψ (o n)‖ ≤ τ * H := by
        apply le_of_not_gt
        intro hlt
        exact hMb ((hbaddef M).2 ⟨hMS, o, ho, hlt⟩)
      let V : ℂ := ∑ n ∈ Ioc M (M + H), ((μ n : ℤ) : ℂ) * Ψ (o n)
      have hV : ‖V‖ ≤ τ * H := by
        exact hgood
      have hWV : ‖W M - V‖ ≤ e * H := by
        calc
          ‖W M - V‖ ≤ ∑ n ∈ Ioc M (M + H),
              ‖b n - ((μ n : ℤ) : ℂ) * Ψ (o n)‖ := by
            dsimp [W, V]
            rw [← Finset.sum_sub_distrib]
            exact norm_sum_le _ _
          _ ≤ ∑ _n ∈ Ioc M (M + H), e := Finset.sum_le_sum fun n hn => hmo n hn
          _ = e * (H : ℝ) := by simp [mul_comm]
      calc
        ‖W M‖ ≤ ‖W M - V‖ + ‖V‖ := by
          have := norm_add_le (W M - V) V
          simpa using this
        _ ≤ e * H + τ * H := add_le_add hWV hV
        _ = (τ + e) * H := by ring
        _ ≤ (if M ∈ bad then 1 else τ + e) * H := by simp [hMb]
  have hnormW : ‖∑ M ∈ S, W M‖ ≤ ((S.card : ℝ) * (τ + e) + (bad.card : ℝ)) * H := by
    have hsplit : (∑ M ∈ S, ‖W M‖) =
        (∑ M ∈ S.filter (· ∈ bad), ‖W M‖) +
          ∑ M ∈ S.filter (· ∉ bad), ‖W M‖ := by
      rw [Finset.sum_filter_add_sum_filter_not S (fun M => M ∈ bad) (fun M => ‖W M‖)]
    have hpart1 : (∑ M ∈ S.filter (· ∈ bad), ‖W M‖) ≤ (bad.card : ℝ) * H := by
      have hsub : S.filter (· ∈ bad) ⊆ bad := by
        intro M hM
        exact (Finset.mem_filter.mp hM).2
      calc
        (∑ M ∈ S.filter (· ∈ bad), ‖W M‖) ≤
            ∑ _M ∈ S.filter (· ∈ bad), (H : ℝ) := by
          apply Finset.sum_le_sum
          intro M hM
          have hMS := (Finset.mem_filter.mp hM).1
          have hMb := (Finset.mem_filter.mp hM).2
          simpa [hMb] using hW_bound M hMS
        _ = ((S.filter (· ∈ bad)).card : ℝ) * H := by simp [mul_comm]
        _ ≤ (bad.card : ℝ) * H := by
          apply mul_le_mul_of_nonneg_right _ (by exact_mod_cast Nat.zero_le H)
          exact_mod_cast Finset.card_le_card hsub
    have hpart2 : (∑ M ∈ S.filter (· ∉ bad), ‖W M‖) ≤
        (S.card : ℝ) * ((τ + e) * H) := by
      calc
        (∑ M ∈ S.filter (· ∉ bad), ‖W M‖) ≤
            ∑ _M ∈ S.filter (· ∉ bad), (τ + e) * H := by
          apply Finset.sum_le_sum
          intro M hM
          have hMS := (Finset.mem_filter.mp hM).1
          have hMb := (Finset.mem_filter.mp hM).2
          simpa [hMb] using hW_bound M hMS
        _ = ((S.filter (· ∉ bad)).card : ℝ) * ((τ + e) * H) := by simp [mul_comm]
        _ ≤ (S.card : ℝ) * ((τ + e) * H) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast Finset.card_filter_le S _
    calc
      ‖∑ M ∈ S, W M‖ ≤ ∑ M ∈ S, ‖W M‖ := norm_sum_le _ _
      _ = (∑ M ∈ S.filter (· ∈ bad), ‖W M‖) +
            ∑ M ∈ S.filter (· ∉ bad), ‖W M‖ := hsplit
      _ ≤ (bad.card : ℝ) * H + (S.card : ℝ) * ((τ + e) * H) := add_le_add hpart1 hpart2
      _ = ((S.card : ℝ) * (τ + e) + (bad.card : ℝ)) * H := by ring
  have hScard : (S.card : ℝ) = (N : ℝ) := by
    dsimp [S]
    rw [Nat.card_Ico]
    norm_cast
    omega
  have hAvg : (∑ M ∈ Ico N (2 * N),
      (1 / (H : ℝ)) • ∑ h ∈ Icc 1 H, b (M + h)) =
      (1 / (H : ℝ)) • ∑ M ∈ S, W M := by
    dsimp [S, W]
    rw [← Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro M hM
    rw [← sum_ioc_add_eq_sum_icc_aux b M H]
  have havg_bound : ‖(1 / (N : ℂ)) * (∑ M ∈ Ico N (2 * N),
      (1 / (H : ℝ)) • ∑ h ∈ Icc 1 H, b (M + h))‖ ≤ τ + e + Cbad / N := by
    rw [hAvg]
    have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hHr : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
    have hc : ‖(1 / (N : ℂ)) * ((1 / (H : ℝ)) • ∑ M ∈ S, W M)‖ =
        (1 / (N : ℝ)) * (1 / (H : ℝ)) * ‖∑ M ∈ S, W M‖ := by
      rw [norm_mul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 1 / (H : ℝ)), norm_div, norm_one, norm_natCast]
      norm_num
      ring
    rw [hc]
    have hbC : (bad.card : ℝ) ≤ Cbad := by exact_mod_cast hbad
    calc
      (1 / (N : ℝ)) * (1 / (H : ℝ)) * ‖∑ M ∈ S, W M‖ ≤
          (1 / (N : ℝ)) * (1 / (H : ℝ)) *
            (((S.card : ℝ) * (τ + e) + (bad.card : ℝ)) * H) := by
        exact mul_le_mul_of_nonneg_left hnormW (by positivity)
      _ ≤ (1 / (N : ℝ)) * (1 / (H : ℝ)) *
            (((N : ℝ) * (τ + e) + Cbad) * H) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [hScard]
        exact add_le_add le_rfl hbC
      _ = τ + e + Cbad / (N : ℝ) := by field_simp
  have havg0 := norm_sum_ioc_sub_window_average_le_aux b hb N hH
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  calc
    ‖(1 / (N : ℂ)) * ∑ m ∈ Ioc N (2 * N), b m‖ =
        ‖((1 / (N : ℂ)) * ((∑ m ∈ Ioc N (2 * N), b m) -
          ∑ M ∈ Ico N (2 * N), (1 / (H : ℝ)) • ∑ h ∈ Icc 1 H, b (M + h))) +
          (1 / (N : ℂ)) * (∑ M ∈ Ico N (2 * N),
            (1 / (H : ℝ)) • ∑ h ∈ Icc 1 H, b (M + h))‖ := by
          congr 1
          ring
    _ ≤ ‖(1 / (N : ℂ)) * ((∑ m ∈ Ioc N (2 * N), b m) -
          ∑ M ∈ Ico N (2 * N), (1 / (H : ℝ)) • ∑ h ∈ Icc 1 H, b (M + h))‖ +
          ‖(1 / (N : ℂ)) * (∑ M ∈ Ico N (2 * N),
            (1 / (H : ℝ)) • ∑ h ∈ Icc 1 H, b (M + h))‖ := norm_add_le _ _
    _ ≤ (2 * (H : ℝ) / N) + (τ + e + Cbad / (N : ℝ)) := by
      apply add_le_add
      · rw [norm_mul, norm_div, norm_one, norm_natCast]
        calc
          1 / (N : ℝ) * ‖(∑ m ∈ Ioc N (2 * N), b m) -
              ∑ M ∈ Ico N (2 * N), (1 / (H : ℝ)) • ∑ h ∈ Icc 1 H, b (M + h)‖ ≤
              (N : ℝ)⁻¹ * (2 * H) := by
            convert mul_le_mul_of_nonneg_left havg0 (by positivity : 0 ≤ (N : ℝ)⁻¹) using 1 <;> ring
          _ = 2 * (H : ℝ) / N := by ring
      · exact havg_bound
    _ = 2 * (H : ℝ) / N + τ + e + Cbad / (N : ℝ) := by ring

end MobiusHeisenberg.Heisenberg.Skew.Assembly
