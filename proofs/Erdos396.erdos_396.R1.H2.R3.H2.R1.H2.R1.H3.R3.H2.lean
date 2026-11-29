import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R3
import Mathlib

namespace Desk3Kummer

theorem digit_eq (p j n : ℕ) (hp : 2 ≤ p) (hj : 1 ≤ j) (h : p ^ j ∣ n + 1) :
    (n / p ^ (j - 1)) % p = p - 1 := by
  obtain ⟨c, hc⟩ := h
  have hq : 0 < p ^ (j - 1) := pow_pos (by omega) _
  have hpj : p ^ j = p ^ (j - 1) * p := by
    rw [← pow_succ]; congr 1; omega
  have hc0 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0; simp at hc
    · exact h0
  have hdiv : n / p ^ (j - 1) = p * c - 1 := by
    apply Nat.div_eq_of_lt_le
    · -- (p*c - 1) * q ≤ n
      have : (p * c - 1) * p ^ (j - 1) + 1 ≤ n + 1 := by
        rw [hc, hpj]
        have h1 : 1 ≤ p * c := Nat.one_le_iff_ne_zero.mpr (by positivity)
        calc (p * c - 1) * p ^ (j - 1) + 1 ≤ (p * c - 1) * p ^ (j - 1) + p ^ (j - 1) := by omega
          _ = (p * c - 1 + 1) * p ^ (j - 1) := by ring
          _ = p ^ (j - 1) * p * c := by rw [Nat.sub_add_cancel h1]; ring
      omega
    · have h1 : 1 ≤ p * c := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have : n + 1 = (p * c - 1 + 1) * p ^ (j - 1) := by
        rw [Nat.sub_add_cancel h1, hc, hpj]; ring
      omega
  rw [hdiv]
  have : p * c - 1 = (p - 1) + p * (c - 1) := by
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r, p = r + 2 := ⟨p - 2, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring_nf
    omega
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

end Desk3Kummer

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R3.H2 := by
  intro p a n hp hn h
  have hp2 := hp.two_le
  have hpa : p ^ a ≤ n + 1 := Nat.le_of_dvd (by omega) h
  have hsub : Finset.Icc 1 a ⊆
      (Finset.Ico 1 (Nat.log p n + 2)).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_filter, Finset.mem_Ico]
    have hja : j ≤ a := hj.2
    have hdvd : p ^ j ∣ n + 1 := (pow_dvd_pow p hja).trans h
    refine ⟨⟨hj.1, ?_⟩, ?_⟩
    · have h1 : p ^ (j - 1) < p ^ j := Nat.pow_lt_pow_right hp.one_lt (by omega)
      have h2 : p ^ j ≤ p ^ a := Nat.pow_le_pow_right (by omega) hja
      have h3 : p ^ (j - 1) ≤ n := by omega
      have := Nat.le_log_of_pow_le hp.one_lt h3
      omega
    · rw [Desk3Kummer.digit_eq p j n hp2 hj.1 hdvd]
      omega
  have := Finset.card_le_card hsub
  simpa using this
