import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2
import Mathlib

/-! For an odd prime `p`, `p ∣ 1 + q ^ e` means `(q : ZMod p) ^ e = -1`. Since `-1 ≠ 1` in `ZMod p`, this is
the order of `q` dividing `2 * e` but not `e`; conversely `x * x = 1` forces `x = 1` or `x = -1` in a field. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2.H1 := by
  intro p q e hp hp2
  have := Fact.mk hp
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination -h
    rw [ZMod.natCast_eq_zero_iff] at h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
  have key : p ∣ 1 + q ^ e ↔ (q : ZMod p) ^ e = -1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  rw [key]
  constructor
  · intro h
    have he : e ≠ 0 := by
      rintro rfl
      exact hne (by simpa using h.symm)
    have h2e : (q : ZMod p) ^ (2 * e) = 1 := by
      rw [pow_mul', h]; norm_num
    have hd : orderOf (q : ZMod p) ∣ 2 * e := orderOf_dvd_of_pow_eq_one h2e
    refine ⟨?_, hd, ?_⟩
    · intro h0
      rw [h0, zero_dvd_iff] at hd
      omega
    · intro hde
      rw [orderOf_dvd_iff_pow_eq_one, h] at hde
      exact hne hde
  · rintro ⟨_, hd, hnd⟩
    have h2e : ((q : ZMod p) ^ e) * ((q : ZMod p) ^ e) = 1 := by
      rw [← pow_add, ← two_mul]
      exact orderOf_dvd_iff_pow_eq_one.mp hd
    rcases mul_self_eq_one_iff.mp h2e with h1 | h1
    · exact absurd (orderOf_dvd_iff_pow_eq_one.mpr h1) hnd
    · exact h1
