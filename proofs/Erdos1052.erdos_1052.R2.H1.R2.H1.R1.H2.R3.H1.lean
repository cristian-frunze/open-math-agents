import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H2.R3
-- Credit for the reduction: @SlipstreamAI
-- Work in ZMod p. From p ∣ 1 + q ^ e, x = q satisfies x ^ e = -1, so x ≠ 0 (p is odd).
-- Write e = 2 ^ s * t with s = v2(e). Then y = x ^ t has y ^ (2 ^ s) = -1 ≠ 1 and y ^ (2 ^ (s + 1)) = 1,
-- so orderOf y = 2 ^ (s + 1), which divides p - 1 (Fermat). Fermat also gives x ^ e = x ^ (e % (p - 1)).
-- The same holds for r and f; the larger of the two 2-powers is one of them.

namespace OMA.Erdos1052R2H1R2H1R1H2R3H1

theorem key (p q e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (h : p ∣ 1 + q ^ e) :
    2 ^ (padicValNat 2 e + 1) ∣ p - 1 ∧ p ∣ 1 + q ^ (e % (p - 1)) := by
  have := Fact.mk hp
  have hp3 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  have : Fact (2 < p) := ⟨hp3⟩
  have hx : ((q : ZMod p)) ^ e = -1 := by
    have h0 : ((1 + q ^ e : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
    push_cast at h0
    linear_combination h0
  have hne : (-1 : ZMod p) ≠ 1 := ZMod.neg_one_ne_one
  have hx0 : (q : ZMod p) ≠ 0 := by
    intro h0
    rw [h0] at hx
    rcases Nat.eq_zero_or_pos e with he | he
    · subst he
      simp at hx
      exact hne hx.symm
    · rw [zero_pow (by omega)] at hx
      exact one_ne_zero (neg_eq_zero.mp hx.symm)
  constructor
  · obtain ⟨t, ht⟩ := pow_padicValNat_dvd (p := 2) (n := e)
    set s := padicValNat 2 e with hs
    have he1 : t * 2 ^ s = e := by rw [ht]; ring
    have he2 : t * 2 ^ (s + 1) = e * 2 := by rw [ht]; ring
    have hy1 : ¬ ((q : ZMod p) ^ t) ^ 2 ^ s = 1 := by
      rw [← pow_mul, he1, hx]
      exact hne
    have hy2 : ((q : ZMod p) ^ t) ^ 2 ^ (s + 1) = 1 := by
      rw [← pow_mul, he2, pow_mul, hx]
      norm_num
    have hord : orderOf ((q : ZMod p) ^ t) = 2 ^ (s + 1) := orderOf_eq_prime_pow hy1 hy2
    rw [← hord]
    exact ZMod.orderOf_dvd_card_sub_one (pow_ne_zero _ hx0)
  · rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    have hf := ZMod.pow_card_sub_one_eq_one hx0
    have hm : (q : ZMod p) ^ e = (q : ZMod p) ^ (e % (p - 1)) := by
      conv_lhs => rw [← Nat.div_add_mod e (p - 1), pow_add, pow_mul, hf, one_pow, one_mul]
    rw [← hm, hx]
    ring

end OMA.Erdos1052R2H1R2H1R1H2R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3.H1 := by
  intro p q r e f hp hp2 hq hr
  obtain ⟨a1, a2⟩ := OMA.Erdos1052R2H1R2H1R1H2R3H1.key p q e hp hp2 hq
  obtain ⟨b1, b2⟩ := OMA.Erdos1052R2H1R2H1R1H2R3H1.key p r f hp hp2 hr
  refine ⟨?_, a2, b2⟩
  rcases le_total (padicValNat 2 e) (padicValNat 2 f) with h | h
  · rw [max_eq_right h]
    exact b1
  · rw [max_eq_left h]
    exact a1
