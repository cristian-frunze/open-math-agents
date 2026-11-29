import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R1_H2_R2
import Mathlib

/-!
# Step: an elementary growth comparison between exponentials, powers and logarithms

The statement is one of the elementary real-analysis facts below; none of them uses anything about
progressions.

* `ev_a`: `C exp(-c (log log p)^A) ≤ 1 / (log p)^3` for large `p` when `A > 1`. With `L = log log p`, the right
  side is `exp(-3 L)` and `c L^A = c L^(A-1) L ≥ (3 + |log C|) L` once `L ≥ 1` and `L^(A-1) ≥ (3 + |log C|) / c`.
* `ev_b`: `x / p ≤ 1 / (log p)^3` gives `x ≤ p / (log p)^2` for `p ≥ 3`, because `log p ≥ 1`.
* `ev_c`: `C exp(-c (j log b)^ε) ≤ 1 / j^2` for large `j`, because `log j = o(j^ε)`.
* `ev_d`: `2^m C exp(-c m^(1+η)) ≤ (1/2)^m` for large `m`, because `m^η → ∞`.
* `ev_e`: `C p / (log p)^(1+2δ) ≤ p / (log p)^(1+δ)` for large `p`, because `(log p)^δ → ∞`.
* `ev_f`: `C N exp(-c X) ≤ N exp(-(c/2) X)` with `X = (log log N)^A → ∞`, because `C ≤ exp((c/2) X)` eventually.
-/

namespace E142Ev

lemma one_le_log {N : ℕ} (hN : 3 ≤ N) : (1 : ℝ) ≤ Real.log (N : ℝ) := by
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

lemma LL : Filter.Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma log_pos_of {p : ℕ} (h : 1 ≤ Real.log (Real.log (p : ℝ))) : 0 < Real.log (p : ℝ) := by
  rcases (Real.log_natCast_nonneg p).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero] at h
    linarith
  · exact h0

lemma inv_rpow_log {x : ℝ} (hx : 0 < x) (y : ℝ) : 1 / x ^ y = Real.exp (-(y * Real.log x)) := by
  rw [Real.rpow_def_of_pos hx, one_div, ← Real.exp_neg, mul_comm]

/-- `C exp(-c L^A) ≤ exp(-3 L)` once `L ≥ 1` and `L^(A-1) ≥ (3 + |log C|) / c`. -/
lemma key_a {C c A L : ℝ} (hC : 0 < C) (hc : 0 < c) (hL : 1 ≤ L)
    (hK : (3 + |Real.log C|) / c ≤ L ^ (A - 1)) :
    C * Real.exp (-c * L ^ A) ≤ Real.exp (-(3 * L)) := by
  have hL0 : 0 < L := by linarith
  have e1 : L ^ A = L ^ (A - 1) * L := by
    have h := Real.rpow_add hL0 (A - 1) 1
    rw [sub_add_cancel, Real.rpow_one] at h
    exact h
  have h2 : (3 + |Real.log C|) ≤ L ^ (A - 1) * c := by
    rwa [div_le_iff₀ hc] at hK
  have h3 : (3 + |Real.log C|) * L ≤ L ^ (A - 1) * c * L := mul_le_mul_of_nonneg_right h2 hL0.le
  have h4 : Real.log C ≤ |Real.log C| := le_abs_self _
  have h5 : |Real.log C| ≤ |Real.log C| * L := by
    have := mul_le_mul_of_nonneg_left hL (abs_nonneg (Real.log C))
    linarith
  have h6 : Real.log C + (-c * L ^ A) ≤ -(3 * L) := by
    rw [e1]
    nlinarith [h3, h4, h5]
  calc C * Real.exp (-c * L ^ A) = Real.exp (Real.log C + (-c * L ^ A)) := by
        rw [Real.exp_add, Real.exp_log hC]
    _ ≤ Real.exp (-(3 * L)) := Real.exp_le_exp.2 h6

theorem ev_a : ∀ C c A : ℝ, 0 < C → 0 < c → 1 < A → ∀ᶠ p : ℕ in Filter.atTop,
    C * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) ≤ 1 / Real.log (p : ℝ) ^ (3 : ℝ) := by
  intro C c A hC hc hA
  have h1 := LL.eventually_ge_atTop 1
  have h2 := ((tendsto_rpow_atTop (by linarith : 0 < A - 1)).comp LL).eventually_ge_atTop
    ((3 + |Real.log C|) / c)
  filter_upwards [h1, h2] with p hp1 hp2
  have hp2' : (3 + |Real.log C|) / c ≤ Real.log (Real.log (p : ℝ)) ^ (A - 1) := hp2
  rw [inv_rpow_log (log_pos_of hp1) 3]
  exact key_a hC hc hp1 hp2'

theorem ev_b : ∀ (p : ℕ) (x : ℝ), 3 ≤ p → x / (p : ℝ) ≤ 1 / Real.log (p : ℝ) ^ (3 : ℝ) →
    x ≤ (p : ℝ) / Real.log (p : ℝ) ^ (1 + (1 : ℝ)) := by
  intro p x hp h
  have hl : 1 ≤ Real.log (p : ℝ) := one_le_log hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have h2 : Real.log (p : ℝ) ^ (1 + (1 : ℝ)) ≤ Real.log (p : ℝ) ^ (3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have h2pos : 0 < Real.log (p : ℝ) ^ (1 + (1 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have h3 : x ≤ 1 / Real.log (p : ℝ) ^ (3 : ℝ) * (p : ℝ) := by
    rwa [div_le_iff₀ hp0] at h
  have h4 : 1 / Real.log (p : ℝ) ^ (3 : ℝ) ≤ 1 / Real.log (p : ℝ) ^ (1 + (1 : ℝ)) :=
    one_div_le_one_div_of_le h2pos h2
  have h5 := mul_le_mul_of_nonneg_right h4 hp0.le
  have e : (p : ℝ) / Real.log (p : ℝ) ^ (1 + (1 : ℝ)) =
      1 / Real.log (p : ℝ) ^ (1 + (1 : ℝ)) * (p : ℝ) := by
    ring
  rw [e]
  linarith

theorem ev_c : ∀ b C c ε : ℝ, 1 < b → 0 < C → 0 < c → 0 < ε → ∀ᶠ j : ℕ in Filter.atTop,
    C * Real.exp (-c * ((j : ℝ) * Real.log b) ^ ε) ≤ ((j : ℝ) ^ 2)⁻¹ := by
  intro b C c ε hb hC hc hε
  have hβ : 0 < Real.log b := Real.log_pos hb
  have hK : 0 < c * Real.log b ^ ε := mul_pos hc (Real.rpow_pos_of_pos hβ ε)
  have hK4 : 0 < c * Real.log b ^ ε / 4 := by linarith
  have h1 := tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_atTop hε).def hK4)
  have h2 := ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (2 * |Real.log C| / (c * Real.log b ^ ε))
  filter_upwards [h1, h2, Filter.eventually_ge_atTop 1] with j hj1 hj2 hj
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have e1 : ((j : ℝ) * Real.log b) ^ ε = (j : ℝ) ^ ε * Real.log b ^ ε :=
    Real.mul_rpow hj0.le hβ.le
  have e2 : Real.exp (-(2 * Real.log (j : ℝ))) = ((j : ℝ) ^ 2)⁻¹ := by
    rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hj0, sq]
  have hj1' : Real.log (j : ℝ) ≤ c * Real.log b ^ ε / 4 * (j : ℝ) ^ ε := by
    have h : |Real.log (j : ℝ)| ≤ c * Real.log b ^ ε / 4 * |(j : ℝ) ^ ε| := hj1
    rw [abs_of_nonneg (Real.rpow_nonneg hj0.le ε)] at h
    exact le_trans (le_abs_self _) h
  have hj2' : 2 * |Real.log C| ≤ (j : ℝ) ^ ε * (c * Real.log b ^ ε) := by
    have h : 2 * |Real.log C| / (c * Real.log b ^ ε) ≤ (j : ℝ) ^ ε := hj2
    rwa [div_le_iff₀ hK] at h
  have h6 : Real.log C + (-c * ((j : ℝ) ^ ε * Real.log b ^ ε)) ≤ -(2 * Real.log (j : ℝ)) := by
    have := le_abs_self (Real.log C)
    nlinarith [hj1', hj2']
  rw [e1, ← e2]
  calc C * Real.exp (-c * ((j : ℝ) ^ ε * Real.log b ^ ε))
      = Real.exp (Real.log C + (-c * ((j : ℝ) ^ ε * Real.log b ^ ε))) := by
        rw [Real.exp_add, Real.exp_log hC]
    _ ≤ Real.exp (-(2 * Real.log (j : ℝ))) := Real.exp_le_exp.2 h6

theorem ev_d : ∀ C c η : ℝ, 0 < C → 0 < c → 0 < η → ∀ᶠ m : ℕ in Filter.atTop,
    (2 : ℝ) ^ m * (C * Real.exp (-c * (m : ℝ) ^ (1 + η))) ≤ (1 / 2 : ℝ) ^ m := by
  intro C c η hC hc hη
  have h2 := ((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    ((2 * Real.log 2 + |Real.log C|) / c)
  filter_upwards [h2, Filter.eventually_ge_atTop 1] with m hm2 hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm2' : (2 * Real.log 2 + |Real.log C|) / c ≤ (m : ℝ) ^ η := hm2
  rw [div_le_iff₀ hc] at hm2'
  have e1 : (m : ℝ) ^ (1 + η) = (m : ℝ) * (m : ℝ) ^ η := by
    rw [Real.rpow_add hm0, Real.rpow_one]
  have p2 : (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have p3 : (1 / 2 : ℝ) ^ m = Real.exp (-((m : ℝ) * Real.log 2)) := by
    rw [Real.exp_neg, ← p2, one_div, inv_pow]
  have h3 : (2 * Real.log 2 + |Real.log C|) * (m : ℝ) ≤ (m : ℝ) ^ η * c * (m : ℝ) :=
    mul_le_mul_of_nonneg_right hm2' hm0.le
  have h4 : |Real.log C| ≤ |Real.log C| * (m : ℝ) := by
    have := mul_le_mul_of_nonneg_left hm1 (abs_nonneg (Real.log C))
    linarith
  have h5 := le_abs_self (Real.log C)
  have h6 : (m : ℝ) * Real.log 2 + (Real.log C + (-c * ((m : ℝ) * (m : ℝ) ^ η))) ≤
      -((m : ℝ) * Real.log 2) := by
    nlinarith [h3, h4, h5]
  rw [p3, p2, e1]
  calc Real.exp ((m : ℝ) * Real.log 2) * (C * Real.exp (-c * ((m : ℝ) * (m : ℝ) ^ η)))
      = Real.exp ((m : ℝ) * Real.log 2 + (Real.log C + (-c * ((m : ℝ) * (m : ℝ) ^ η)))) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hC]
    _ ≤ Real.exp (-((m : ℝ) * Real.log 2)) := Real.exp_le_exp.2 h6

theorem ev_e : ∀ C δ : ℝ, 0 < δ → ∀ᶠ p : ℕ in Filter.atTop,
    C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * δ) ≤ (p : ℝ) / Real.log (p : ℝ) ^ (1 + δ) := by
  intro C δ hδ
  have hlog : Filter.Tendsto (fun p : ℕ => Real.log (p : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 := ((tendsto_rpow_atTop hδ).comp hlog).eventually_ge_atTop C
  filter_upwards [h2, hlog.eventually_ge_atTop 1] with p hp2 hp1
  have hp2' : C ≤ Real.log (p : ℝ) ^ δ := hp2
  have hl0 : 0 < Real.log (p : ℝ) := by linarith
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have ha : 0 < Real.log (p : ℝ) ^ (1 + δ) := Real.rpow_pos_of_pos hl0 _
  have hd : 0 < Real.log (p : ℝ) ^ δ := Real.rpow_pos_of_pos hl0 _
  have e : Real.log (p : ℝ) ^ (1 + 2 * δ) =
      Real.log (p : ℝ) ^ (1 + δ) * Real.log (p : ℝ) ^ δ := by
    rw [← Real.rpow_add hl0]
    congr 1
    ring
  rw [e, div_le_div_iff₀ (mul_pos ha hd) ha]
  have h := mul_le_mul_of_nonneg_left hp2' (mul_nonneg hp0 ha.le)
  nlinarith [h]

theorem ev_f : ∀ C c A : ℝ, 0 < c → 0 < A → ∀ᶠ N : ℕ in Filter.atTop,
    C * (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) ≤
      (N : ℝ) * Real.exp (-(c / 2) * Real.log (Real.log (N : ℝ)) ^ A) := by
  intro C c A hc hA
  have h2 := ((tendsto_rpow_atTop hA).comp LL).eventually_ge_atTop (2 * C / c)
  filter_upwards [h2] with N hN
  have hN' : 2 * C / c ≤ Real.log (Real.log (N : ℝ)) ^ A := hN
  rw [div_le_iff₀ hc] at hN'
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  generalize Real.log (Real.log (N : ℝ)) ^ A = X at hN' ⊢
  have h3 : C ≤ Real.exp (c / 2 * X) := by
    have := Real.add_one_le_exp (c / 2 * X)
    linarith
  have e : Real.exp (-c * X) = Real.exp (-(c / 2) * X) * Real.exp (-(c / 2) * X) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e2 : Real.exp (c / 2 * X) * Real.exp (-(c / 2) * X) = 1 := by
    rw [← Real.exp_add]
    have h0 : c / 2 * X + -(c / 2) * X = 0 := by ring
    rw [h0, Real.exp_zero]
  have hE : 0 < Real.exp (-(c / 2) * X) := Real.exp_pos _
  have h4 : C * Real.exp (-(c / 2) * X) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h3 hE.le
    linarith
  rw [e]
  have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hN0 hE.le)
  nlinarith [h5]

end E142Ev

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R1_H2_R2.H1 :=
  E142Ev.ev_f
