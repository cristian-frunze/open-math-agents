import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H2.R1.H1.R1.H1 (Euler-Lucas congruence for one odd prime).
-- If an odd prime q divides 1 + r ^ e, then e is positive and q does not divide r. In ZMod q the unit
-- x = r satisfies x ^ e = -1, so its order d divides 2 * e but not e, and d divides q - 1. Writing
-- d = 2 ^ a * d1 with d1 odd, d1 divides the odd part of e, so a must exceed the 2-adic valuation of e.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro q r e hq hq2 hdvd
  have hq3 : 2 < q := lt_of_le_of_ne hq.two_le (Ne.symm hq2)
  have he : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · subst h0
      have : q ≤ 2 := Nat.le_of_dvd (by norm_num) (by simpa using hdvd)
      omega
    · exact h0
  have hqr : ¬ q ∣ r := by
    intro h
    have h1 : q ∣ r ^ e := dvd_pow h (by omega)
    have : q ∣ 1 := (Nat.dvd_add_right h1).mp (by rwa [add_comm] at hdvd)
    exact hq.one_lt.ne' (Nat.dvd_one.mp this)
  refine ⟨he, hqr, ?_⟩
  have := Fact.mk hq
  have : Fact (2 < q) := ⟨hq3⟩
  have hx0 : (r : ZMod q) ≠ 0 := fun h => hqr ((ZMod.natCast_eq_zero_iff r q).mp h)
  have hxe : (r : ZMod q) ^ e = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (1 + r ^ e) q).mpr hdvd
    push_cast at h
    linear_combination h
  have hdq : orderOf (r : ZMod q) ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one hx0
  have hd0 : orderOf (r : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_dvd_iff] at hdq
    omega
  have hd2e : orderOf (r : ZMod q) ∣ 2 * e := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hxe]
    norm_num
  have hnde : ¬ orderOf (r : ZMod q) ∣ e := by
    intro h
    have h1 : (r : ZMod q) ^ e = 1 := orderOf_dvd_iff_pow_eq_one.mp h
    rw [hxe] at h1
    exact ZMod.neg_one_ne_one h1
  obtain ⟨a, d₁, hd₁, hdd⟩ := Nat.exists_eq_two_pow_mul_odd hd0
  have hem : 2 ^ e.factorization 2 * (e / 2 ^ e.factorization 2) = e :=
    Nat.ordProj_mul_ordCompl_eq_self e 2
  have hcop : Nat.Coprime d₁ (2 ^ (e.factorization 2 + 1)) :=
    (Nat.coprime_two_right.mpr hd₁).pow_right _
  have hd1m : d₁ ∣ e / 2 ^ e.factorization 2 := by
    have h2e : 2 * e = 2 ^ (e.factorization 2 + 1) * (e / 2 ^ e.factorization 2) := by
      rw [pow_succ]
      nth_rewrite 1 [← hem]
      ring
    have h3 : d₁ ∣ 2 ^ (e.factorization 2 + 1) * (e / 2 ^ e.factorization 2) := by
      rw [← h2e]
      exact (Dvd.intro_left _ hdd.symm).trans hd2e
    exact hcop.dvd_of_dvd_mul_left h3
  have hak : e.factorization 2 + 1 ≤ a := by
    by_contra hlt
    apply hnde
    rw [hdd, ← hem]
    exact mul_dvd_mul (pow_dvd_pow 2 (by omega)) hd1m
  calc 2 ^ (e.factorization 2 + 1) ∣ 2 ^ a := pow_dvd_pow 2 hak
    _ ∣ orderOf (r : ZMod q) := by
      rw [hdd]
      exact dvd_mul_right _ _
    _ ∣ q - 1 := hdq
