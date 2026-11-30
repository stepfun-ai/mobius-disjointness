import MobiusHeisenberg.Defs
import Mathlib

open Finset

namespace MobiusHeisenberg.Heisenberg.Skew.Assembly

lemma sum_ioc_add_eq_sum_icc_aux {M : Type*} [AddCommMonoid M] (b : ℕ → M) (N H : ℕ) :
    ∑ n ∈ Ioc N (N + H), b n = ∑ h ∈ Icc 1 H, b (N + h) := by
  calc
    ∑ n ∈ Ioc N (N + H), b n = ∑ n ∈ Ico (N + 1) (N + H + 1), b n := by
      congr 1
      ext n
      simp only [mem_Ioc, mem_Ico]
      omega
    _ = ∑ n ∈ Ico (1 + N) (H + 1 + N), b n := by
      congr 1 ; ext n ; simp only [mem_Ico] ; omega
    _ = ∑ h ∈ Ico 1 (H + 1), b (N + h) :=
      (sum_Ico_add b 1 (H + 1) N).symm
    _ = ∑ h ∈ Icc 1 H, b (N + h) := by
      congr 1

open MeasureTheory

lemma nat_floor_eq_of_mem_ioo {M : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo (M : ℝ) ((M : ℝ) + 1)) : ⌊x⌋₊ = M := by
  rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg M) hx.1.le)]
  exact ⟨hx.1.le, hx.2⟩

lemma integral_comp_nat_floor_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : ℕ → E) {a b : ℕ} (hab : a ≤ b) :
    ∫ x in (a : ℝ)..(b : ℝ), g ⌊x⌋₊ = ∑ M ∈ Ico a b, g M := by
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a := fun k : ℕ => (k : ℝ)) hab]
  · apply Finset.sum_congr rfl
    intro M hM
    have hMM : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by norm_cast; omega
    have hfloor : Set.EqOn (fun x : ℝ => g ⌊x⌋₊) (fun _ => g M)
        (Set.Ioo (M : ℝ) ((M : ℝ) + 1)) := by
      intro x hx
      change g ⌊x⌋₊ = g M
      rw [nat_floor_eq_of_mem_ioo hx]
    rw [intervalIntegral.integral_congr_Ioo_of_le hMM
      (by simpa only [Nat.cast_add, Nat.cast_one] using hfloor)]
    simp
  · intro M hM
    have hMM : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by norm_cast; omega
    have hfloor : Set.EqOn (fun x : ℝ => g ⌊x⌋₊) (fun _ => g M)
        (Set.Ioo (M : ℝ) ((M : ℝ) + 1)) := by
      intro x hx
      change g ⌊x⌋₊ = g M
      rw [nat_floor_eq_of_mem_ioo hx]
    have hfloor' : Set.EqOn (fun x : ℝ => g ⌊x⌋₊) (fun _ => g M)
        (Set.uIoo (M : ℝ) ((M + 1 : ℕ) : ℝ)) := by
      rw [Set.uIoo_of_le hMM]
      simpa only [Nat.cast_add, Nat.cast_one] using hfloor
    exact (intervalIntegrable_congr_uIoo hfloor').mpr intervalIntegrable_const

lemma norm_sum_ico_shift_sub_le {E : Type*} [SeminormedAddCommGroup E]
    (b : ℕ → E) {C : ℝ} (hb : ∀ m, ‖b m‖ ≤ C) (N T h : ℕ)
    (hNT : N ≤ T) (hh : 1 ≤ h) :
    ‖(∑ M ∈ Ico N T, b (M + h)) - ∑ m ∈ Ioc N T, b m‖ ≤ 2 * (h : ℝ) * C := by
  have hC : 0 ≤ C := (norm_nonneg (b 0)).trans (hb 0)
  have hnorm (a d : ℕ) : ‖∑ i ∈ Ico a d, b i‖ ≤ ((d - a : ℕ) : ℝ) * C := by
    calc
      ‖∑ i ∈ Ico a d, b i‖ ≤ ∑ i ∈ Ico a d, ‖b i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Ico a d, C := Finset.sum_le_sum fun i _ => hb i
      _ = ((d - a : ℕ) : ℝ) * C := by simp
  have hB : Ioc N T = Ico (N + 1) (T + 1) := by
    apply Finset.ext
    intro m
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [hB]
  rw [sum_Ico_add' b N T h]
  rcases le_total (N + h) (T + 1) with hhT | hhT
  · have hA : (∑ i ∈ Ico (N + h) (T + 1), b i) + (∑ i ∈ Ico (T + 1) (T + h), b i) =
        ∑ i ∈ Ico (N + h) (T + h), b i :=
      Finset.sum_Ico_consecutive b hhT (by omega)
    have hD : (∑ i ∈ Ico (N + 1) (N + h), b i) + (∑ i ∈ Ico (N + h) (T + 1), b i) =
        ∑ i ∈ Ico (N + 1) (T + 1), b i :=
      Finset.sum_Ico_consecutive b (by omega) hhT
    rw [← hA, ← hD]
    have hR : ‖∑ i ∈ Ico (T + 1) (T + h), b i‖ ≤ (h : ℝ) * C := by
      calc
        ‖∑ i ∈ Ico (T + 1) (T + h), b i‖ ≤ (((T + h) - (T + 1) : ℕ) : ℝ) * C := hnorm _ _
        _ ≤ (h : ℝ) * C := by
          gcongr
          exact_mod_cast (show T + h - (T + 1) ≤ h by omega)
    have hL : ‖∑ i ∈ Ico (N + 1) (N + h), b i‖ ≤ (h : ℝ) * C := by
      calc
        ‖∑ i ∈ Ico (N + 1) (N + h), b i‖ ≤ (((N + h) - (N + 1) : ℕ) : ℝ) * C := hnorm _ _
        _ ≤ (h : ℝ) * C := by
          gcongr
          exact_mod_cast (show N + h - (N + 1) ≤ h by omega)
    calc
      ‖(∑ i ∈ Ico (N + h) (T + 1), b i) + (∑ i ∈ Ico (T + 1) (T + h), b i) -
          ((∑ i ∈ Ico (N + 1) (N + h), b i) + (∑ i ∈ Ico (N + h) (T + 1), b i))‖ =
          ‖(∑ i ∈ Ico (T + 1) (T + h), b i) - (∑ i ∈ Ico (N + 1) (N + h), b i)‖ := by
            congr 1
            abel
      _ ≤ ‖∑ i ∈ Ico (T + 1) (T + h), b i‖ + ‖∑ i ∈ Ico (N + 1) (N + h), b i‖ :=
        norm_sub_le _ _
      _ ≤ (h : ℝ) * C + (h : ℝ) * C := add_le_add hR hL
      _ = 2 * (h : ℝ) * C := by ring
  · have hlenNat : T - N ≤ h := by omega
    have hlen : ((T - N : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast hlenNat
    have hAcard : ((T + h) - (N + h) : ℕ) = T - N := by omega
    have hBcard : ((T + 1) - (N + 1) : ℕ) ≤ T - N := by omega
    calc
      ‖(∑ i ∈ Ico (N + h) (T + h), b i) - ∑ i ∈ Ico (N + 1) (T + 1), b i‖ ≤
          ‖∑ i ∈ Ico (N + h) (T + h), b i‖ + ‖∑ i ∈ Ico (N + 1) (T + 1), b i‖ :=
        norm_sub_le _ _
      _ ≤ (((T + h) - (N + h) : ℕ) : ℝ) * C + (((T + 1) - (N + 1) : ℕ) : ℝ) * C :=
        add_le_add (hnorm _ _) (hnorm _ _)
      _ ≤ 2 * ((T - N : ℕ) : ℝ) * C := by
        rw [hAcard]
        have hBcardR : (((T + 1) - (N + 1) : ℕ) : ℝ) ≤ ((T - N : ℕ) : ℝ) := by
          exact_mod_cast hBcard
        nlinarith
      _ ≤ 2 * (h : ℝ) * C := by gcongr

lemma norm_sum_ioc_sub_window_average_le_aux {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (b : ℕ → E) {C : ℝ} (hb : ∀ m, ‖b m‖ ≤ C)
    (N : ℕ) {H : ℕ} (hH : 0 < H) :
    ‖(∑ m ∈ Ioc N (2 * N), b m) -
        ∑ M ∈ Ico N (2 * N), (1 / (H : ℝ)) • ∑ h ∈ Icc 1 H, b (M + h)‖ ≤
      2 * (H : ℝ) * C := by
  have hC : 0 ≤ C := (norm_nonneg (b 0)).trans (hb 0)
  have hHr : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  let A : ℕ → E := fun h => ∑ M ∈ Ico N (2 * N), b (M + h)
  let B : E := ∑ m ∈ Ioc N (2 * N), b m
  have hS : (∑ M ∈ Ico N (2 * N), (1 / (H : ℝ)) • ∑ h ∈ Icc 1 H, b (M + h)) =
      (1 / (H : ℝ)) • ∑ h ∈ Icc 1 H, A h := by
    dsimp [A]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
  have hHB : (H : ℝ) • B = ∑ _h ∈ Icc 1 H, B := by
    rw [Nat.cast_smul_eq_nsmul]
    simp [B]
  have hi : (1 / (H : ℝ)) * (H : ℝ) = 1 := by field_simp
  have hdecomp : B - (∑ M ∈ Ico N (2 * N),
      (1 / (H : ℝ)) • ∑ h ∈ Icc 1 H, b (M + h)) =
      (1 / (H : ℝ)) • ∑ h ∈ Icc 1 H, (B - A h) := by
    rw [hS]
    calc
      B - (1 / (H : ℝ)) • ∑ h ∈ Icc 1 H, A h =
          (1 / (H : ℝ)) • ((H : ℝ) • B - ∑ h ∈ Icc 1 H, A h) := by
            rw [smul_sub, smul_smul, hi, one_smul]
      _ = (1 / (H : ℝ)) • ∑ h ∈ Icc 1 H, (B - A h) := by
            rw [hHB, ← Finset.sum_sub_distrib]
  change ‖B - (∑ M ∈ Ico N (2 * N),
      (1 / (H : ℝ)) • ∑ h ∈ Icc 1 H, b (M + h))‖ ≤ 2 * (H : ℝ) * C
  rw [hdecomp, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (H : ℝ))]
  have hbound (h : ℕ) (hh : h ∈ Icc 1 H) : ‖B - A h‖ ≤ 2 * (H : ℝ) * C := by
    have hle : ‖B - A h‖ ≤ 2 * (h : ℝ) * C := by
      rw [norm_sub_rev]
      exact norm_sum_ico_shift_sub_le b hb N (2 * N) h (by omega)
        (Finset.mem_Icc.mp hh).1
    have hhH : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hh).2
    nlinarith
  calc
    (1 / (H : ℝ)) * ‖∑ h ∈ Icc 1 H, (B - A h)‖ ≤
        (1 / (H : ℝ)) * ∑ h ∈ Icc 1 H, ‖B - A h‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / (H : ℝ)) * ∑ _h ∈ Icc 1 H, 2 * (H : ℝ) * C :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h hh => hbound h hh) (by positivity)
    _ = 2 * (H : ℝ) * C := by
      simp [Finset.sum_const, nsmul_eq_mul]
      field_simp

end MobiusHeisenberg.Heisenberg.Skew.Assembly
