import OMAReductions.R_Erdos142_erdos_142_variants_lower_R48_H1_R1_H1_R1
import Mathlib

/-!
# Step H2: for large `N` some `s ≥ s₀` has `(⌈log N⌉ + 1)^4 ≤ 2^s` and `2^s 2^(s^C) ≤ N`

With `n = ⌊log₂ N⌋` and `m = ⌊log₂ (n + 2)⌋` take `s = 4 (m + 1)` (`E142ExS.exs`); `s + s^C + 2 ≤ 2^m` for large
`m` because an exponential beats a polynomial (`poly_le_exp`).
-/

namespace E142ExS

/-- An exponential beats a polynomial. -/
lemma poly_le_exp (C : ℕ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 4 * (m + 1) + (4 * (m + 1)) ^ C + 2 ≤ 2 ^ m := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt (C + 1) (by norm_num : (1 : ℝ) < 2)
  have hK : (0 : ℝ) < 1 / ((8 : ℝ) ^ C + 10) := by positivity
  obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.1 (h.eventually (eventually_le_nhds hK))
  refine ⟨max m₁ 1, fun m hm => ?_⟩
  have h1 := hm₁ m (le_trans (le_max_left _ _) hm)
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [div_le_div_iff₀ h2pos (by positivity)] at h1
  have h3 : ((4 * (m + 1) + (4 * (m + 1)) ^ C + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
    push_cast
    have ha : (4 * ((m : ℝ) + 1)) ^ C ≤ (8 : ℝ) ^ C * (m : ℝ) ^ (C + 1) := by
      have h8 : 4 * ((m : ℝ) + 1) ≤ 8 * m := by linarith
      calc (4 * ((m : ℝ) + 1)) ^ C ≤ (8 * (m : ℝ)) ^ C := pow_le_pow_left₀ (by positivity) h8 C
        _ = (8 : ℝ) ^ C * (m : ℝ) ^ C := mul_pow _ _ _
        _ ≤ (8 : ℝ) ^ C * (m : ℝ) ^ (C + 1) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_right₀ hmr (Nat.le_succ C)
    have hb : (m : ℝ) ≤ (m : ℝ) ^ (C + 1) := by
      calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (m : ℝ) ^ (C + 1) := pow_le_pow_right₀ hmr (by omega)
    nlinarith [ha, hb, h1]
  exact_mod_cast h3

/-- With `n = ⌊log₂ N⌋` and `m = ⌊log₂ (n + 2)⌋` take `s = 4 (m + 1)`: then `⌈log N⌉ + 1 ≤ n + 2 < 2^(m+1)`
and `s + s^C + 2 ≤ 2^m ≤ n + 2`, so `2^(s + s^C) ≤ 2^n ≤ N`. -/
theorem exs : ∀ C s₀ : ℕ, ∀ᶠ N : ℕ in Filter.atTop, ∃ s : ℕ, s₀ ≤ s ∧
    (⌈Real.log (N : ℝ)⌉₊ + 1) ^ 4 ≤ 2 ^ s ∧ 2 ^ s * 2 ^ (s ^ C) ≤ N := by
  intro C s₀
  obtain ⟨m₀, hm₀⟩ := poly_le_exp C
  filter_upwards [Filter.eventually_ge_atTop (2 ^ (2 ^ (max m₀ s₀)))] with N hN
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Nat.log 2 N := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = Nat.log 2 (n + 2) := ⟨_, rfl⟩
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hn1 : 2 ^ (max m₀ s₀) ≤ n := by
    rw [hn]
    exact Nat.le_log_of_pow_le (by norm_num) hN
  have hm1 : max m₀ s₀ ≤ m := by
    rw [hm]
    exact Nat.le_log_of_pow_le (by norm_num) (le_trans hn1 (by omega))
  have hn2 : 2 ^ n ≤ N := by
    rw [hn]
    exact Nat.pow_log_le_self 2 hNpos.ne'
  have hn3 : N < 2 ^ (n + 1) := by
    rw [hn]
    exact Nat.lt_pow_succ_log_self (by norm_num) N
  have hm2 : 2 ^ m ≤ n + 2 := by
    rw [hm]
    exact Nat.pow_log_le_self 2 (by omega)
  have hm3 : n + 2 < 2 ^ (m + 1) := by
    rw [hm]
    exact Nat.lt_pow_succ_log_self (by norm_num) (n + 2)
  have hpoly := hm₀ m (le_trans (le_max_left _ _) hm1)
  refine ⟨4 * (m + 1), ?_, ?_, ?_⟩
  · have := le_trans (le_max_right m₀ s₀) hm1
    omega
  · have hlog : Real.log (N : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      have h1 : (N : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast hn3.le
      have h2 : Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ (n + 1)) :=
        Real.log_le_log (by exact_mod_cast hNpos) h1
      rw [Real.log_pow] at h2
      have h3 : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9
        linarith
      have h4 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left h3 h4]
    have hceil : ⌈Real.log (N : ℝ)⌉₊ ≤ n + 1 := Nat.ceil_le.2 hlog
    calc (⌈Real.log (N : ℝ)⌉₊ + 1) ^ 4 ≤ (2 ^ (m + 1)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ = 2 ^ (4 * (m + 1)) := by rw [← pow_mul, Nat.mul_comm]
  · rw [← pow_add]
    refine le_trans (Nat.pow_le_pow_right (by norm_num) ?_) hn2
    omega

end E142ExS

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R1_H1_R1.H2 :=
  E142ExS.exs
