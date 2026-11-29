import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H1_R1
import Mathlib

/-!
# Step Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R4.H1.R1.H1

Every `p ∈ S` is an odd prime (it does not divide `2 ^ a * c` with `a ≥ 5`), so each factor `1 + p`
is even and `2 ^ S.card` divides `∏ p ∈ S, (1 + p)`. That product divides the right side
`2 ^ (a + 1) * (c * ∏ p ∈ S, p)`, whose cofactor of `2 ^ (a + 1)` is odd. Hence
`2 ^ S.card ∣ 2 ^ (a + 1)` and `S.card ≤ a + 1`.
-/


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H1_R1.H1 := by
  intro c a S hc ha hS heq
  -- every p ∈ S is an odd prime
  have hodd : ∀ p ∈ S, Odd p := by
    intro p hp
    obtain ⟨hpr, hnd⟩ := hS p hp
    rcases hpr.eq_two_or_odd' with h | h
    · exfalso
      apply hnd
      subst h
      exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c
    · exact h
  -- 2 ^ card S divides ∏ (1 + p)
  have h2S : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨k, hk⟩ := hodd p hp
    exact ⟨k + 1, by omega⟩
  -- the odd part of the right side
  have hP : Odd (∏ p ∈ S, p) := by
    exact Finset.prod_induction (fun p => p) (fun n => Odd n) (fun x y hx hy => hx.mul hy)
      odd_one hodd
  have hdvd : 2 ^ S.card ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    have h1 : 2 ^ S.card ∣ (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
        (∏ p ∈ S, (1 + p)) := Dvd.dvd.mul_left h2S _
    rw [heq] at h1
    have : (2 * (2 ^ a * c)) * (∏ p ∈ S, p) = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by ring
    rwa [this] at h1
  have hcop : Nat.Coprime (2 ^ S.card) (c * ∏ p ∈ S, p) := by
    apply Nat.Coprime.pow_left
    exact (Nat.coprime_two_left).2 (hc.mul hP)
  have h3 : 2 ^ S.card ∣ 2 ^ (a + 1) := hcop.dvd_of_dvd_mul_right hdvd
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 h3


