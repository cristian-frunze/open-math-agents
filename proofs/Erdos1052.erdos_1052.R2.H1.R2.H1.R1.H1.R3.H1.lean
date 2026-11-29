import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R3
import Mathlib

namespace OMA.P_E1052_EulerTwoAdic

theorem solve :
  ∀ p q e : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ 1 + q ^ e →
    2 ^ (padicValNat 2 e + 1) ∣ p - 1 ∧ p ^ 2 ∣ 1 + q ^ (e % (p * (p - 1))) := by
  intro p q e hp hp2 hdvd
  have hpd : p ∣ 1 + q ^ e := (dvd_pow_self p two_ne_zero).trans hdvd
  have he : e ≠ 0 := by
    rintro rfl
    have h2 : p ^ 2 ∣ 2 := by simpa using hdvd
    have hle : p ^ 2 ≤ 2 := Nat.le_of_dvd (by norm_num) h2
    have : 2 ≤ p := hp.two_le
    nlinarith
  have hnq : ¬ p ∣ q := by
    intro hq
    have h1 : p ∣ q ^ e := hq.trans (dvd_pow_self q he)
    have : p ∣ 1 := (Nat.dvd_add_right h1).mp (by simpa [add_comm] using hpd)
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  refine ⟨?_, ?_⟩
  · have := Fact.mk hp
    set u : ZMod p := (q : ZMod p) with hu
    have hue : u ^ e = -1 := by
      have h0 : ((1 + q ^ e : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpd
      push_cast at h0
      rw [hu]
      linear_combination h0
    have hu0 : u ≠ 0 := by
      intro h
      rw [h, zero_pow he] at hue
      exact one_ne_zero (neg_eq_zero.mp hue.symm)
    have hne : u ^ e ≠ 1 := by
      intro h
      rw [hue] at h
      have h2 : ((2 : ℕ) : ZMod p) = 0 := by
        push_cast
        linear_combination -h
      have : p ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp h2
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) this
      have : 2 ≤ p := hp.two_le
      omega
    set o := orderOf u with ho
    have ho2 : o ∣ 2 * e := by
      apply orderOf_dvd_of_pow_eq_one
      rw [pow_mul', hue]
      norm_num
    have hoe : ¬ o ∣ e := fun h => hne (orderOf_dvd_iff_pow_eq_one.mp h)
    have hop : o ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hu0)
    obtain ⟨c, hc⟩ := ho2
    have hcodd : ¬ 2 ∣ c := by
      rintro ⟨c', rfl⟩
      apply hoe
      exact ⟨c', by linarith⟩
    have ho0 : o ≠ 0 := by
      rintro h
      rw [h, zero_mul] at hc
      omega
    have hc0 : c ≠ 0 := by
      rintro rfl
      omega
    have hv : padicValNat 2 (2 * e) = padicValNat 2 o := by
      rw [hc, padicValNat.mul ho0 hc0, padicValNat.eq_zero_of_not_dvd hcodd, add_zero]
    have hv2 : padicValNat 2 (2 * e) = 1 + padicValNat 2 e := by
      rw [padicValNat.mul (by norm_num) he]
      simp
    have : 2 ^ (padicValNat 2 e + 1) = 2 ^ padicValNat 2 o := by
      rw [← hv, hv2, add_comm]
    rw [this]
    exact (pow_padicValNat_dvd).trans hop
  · have hcop : Nat.Coprime q (p ^ 2) :=
      Nat.Coprime.pow_right 2 (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnq))
    have htot : Nat.totient (p ^ 2) = p * (p - 1) := by
      rw [Nat.totient_prime_pow hp (by norm_num)]
      simp
    have hT : q ^ (p * (p - 1)) ≡ 1 [MOD p ^ 2] := by
      rw [← htot]
      exact Nat.ModEq.pow_totient hcop
    have hqe : q ^ e ≡ q ^ (e % (p * (p - 1))) [MOD p ^ 2] := by
      conv_lhs => rw [← Nat.div_add_mod e (p * (p - 1)), pow_add, pow_mul]
      have := (hT.pow (e / (p * (p - 1)))).mul_right (q ^ (e % (p * (p - 1))))
      simpa using this
    have hsum : 1 + q ^ (e % (p * (p - 1))) ≡ 1 + q ^ e [MOD p ^ 2] :=
      (hqe.add_left 1).symm
    exact (Nat.modEq_zero_iff_dvd.mp (hsum.trans (Nat.modEq_zero_iff_dvd.mpr hdvd)))

end OMA.P_E1052_EulerTwoAdic

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R3.H1 :=
  OMA.P_E1052_EulerTwoAdic.solve
