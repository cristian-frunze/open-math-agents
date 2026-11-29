import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R3
import Mathlib

/-!
A unitary perfect number `n` is even, and `2 ^ a + 1` divides its odd part, where `a = v₂(n)`.
Both facts come from the merged reduction `reductions/Erdos1052.erdos_1052.R2.lean`
(ubuwaits, with divisor-sum lemmas by adammcarter), reachable through the import chain:
`small_two_exponent` (if `a < 5` then `n` is 6, 60 or 90, all even) gives `1 ≤ a`, and
`odd_component_data` gives `n = 2 ^ a * m` and `(1 + 2 ^ a) * ∏ (1 + q) = 2 * n`, so the odd
number `2 ^ a + 1` divides `2 ^ (a + 1) * m` and hence `m = n / 2 ^ a`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R3.H3 := by
  intro n hn
  have ha : 1 ≤ n.factorization 2 := by
    by_contra h0
    have h5 : n.factorization 2 < 5 := by omega
    have hz : n.factorization 2 = 0 := by omega
    rw [Nat.factorization_eq_zero_iff] at hz
    rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn h5 with rfl | rfl | rfl <;>
      norm_num at hz
  refine ⟨ha, ?_⟩
  obtain ⟨Q, -, -, hn_eq, hbal⟩ := OMA.R_Erdos1052_erdos_1052_R2.odd_component_data hn
  set a := n.factorization 2 with ha_def
  set m := ∏ q ∈ Q, q with hm_def
  rw [if_neg (by omega)] at hbal
  have hdiv : n / 2 ^ a = m := by
    rw [hn_eq]; exact Nat.mul_div_cancel_left m (pow_pos (by norm_num) a)
  rw [hdiv]
  have hodd : Odd (2 ^ a + 1) := by
    obtain ⟨k, hk⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    rw [hk, pow_succ]; exact ⟨2 ^ k, by ring⟩
  have hcop : Nat.Coprime (2 ^ a + 1) (2 ^ (a + 1)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hodd)
  have hd : 2 ^ a + 1 ∣ 2 ^ (a + 1) * m := by
    refine ⟨∏ q ∈ Q, (1 + q), ?_⟩
    rw [add_comm (2 ^ a) 1, hbal, hn_eq, pow_succ]; ring
  exact hcop.dvd_of_dvd_mul_left hd
