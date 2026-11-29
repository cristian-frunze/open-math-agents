import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R3.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R3.H3.R1
-- Credit for the reduction: kaleidoKurt
-- For a prime p with 2 L < p, at most one of a+1, ..., a+L is divisible by p. If none is, both sides hold
-- trivially. If a+i0+1 is, with v = v_p(a+i0+1), then the recurrence
-- (n+1) C(2n+2, n+1) = 2 (2n+1) C(2n, n) shows v_p(C(2m, m)) + v = v_p(C(2a, a)) for m = a+i0+1:
-- none of a+j+1 (j < i0) and none of 2(a+j)+1 (j <= i0) is divisible by p, since they differ from a multiple
-- of p by a positive number below p. So e v <= v_p(C(2m, m)) exactly when (e+1) v <= v_p(C(2a, a)).

open Finset

namespace OMA.Erdos396R1H1

/-- One step of the central binomial recurrence, read at an odd prime. -/
theorem step {p : ℕ} (h2 : p ≠ 2) (n : ℕ) :
    (n + 1).centralBinom.factorization p + (n + 1).factorization p =
      (2 * n + 1).factorization p + n.centralBinom.factorization p := by
  have key := Nat.succ_mul_centralBinom_succ n
  have hn1 : n + 1 ≠ 0 := by omega
  have hc1 : (n + 1).centralBinom ≠ 0 := Nat.centralBinom_ne_zero _
  have hc0 : n.centralBinom ≠ 0 := Nat.centralBinom_ne_zero _
  have h21 : 2 * n + 1 ≠ 0 := by omega
  have h20 : (2 : ℕ) ≠ 0 := by norm_num
  have h : ((n + 1) * (n + 1).centralBinom).factorization p =
      (2 * (2 * n + 1) * n.centralBinom).factorization p := by rw [key]
  rw [Nat.factorization_mul hn1 hc1, Nat.factorization_mul (mul_ne_zero h20 h21) hc0,
    Nat.factorization_mul h20 h21] at h
  simp only [Finsupp.add_apply] at h
  have h2' : (2 : ℕ).factorization p = 0 := by
    rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_neg (Ne.symm h2)]
  omega

/-- Below the first multiple of `p`, the exponent of `p` in the central binomial does not move. -/
theorem flat {p a : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (i0 : ℕ) (hdiv : p ∣ a + i0 + 1)
    (hsmall : 2 * i0 + 1 < p) :
    ∀ j ≤ i0, (a + j).centralBinom.factorization p = a.centralBinom.factorization p := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hstep := step h2 (a + j)
    have hA : ¬ p ∣ a + j + 1 := by
      intro hd
      have : p ∣ i0 - j := by
        have he : a + i0 + 1 = (a + j + 1) + (i0 - j) := by omega
        rw [he] at hdiv
        exact (Nat.dvd_add_right hd).mp hdiv
      have := Nat.le_of_dvd (by omega) this
      omega
    have hB : ¬ p ∣ 2 * (a + j) + 1 := by
      intro hd
      have : p ∣ 2 * (i0 - j) + 1 := by
        have he : 2 * (a + i0 + 1) = (2 * (a + j) + 1) + (2 * (i0 - j) + 1) := by omega
        have h2d : p ∣ 2 * (a + i0 + 1) := Dvd.dvd.mul_left hdiv 2
        rw [he] at h2d
        exact (Nat.dvd_add_right hd).mp h2d
      have := Nat.le_of_dvd (by omega) this
      omega
    rw [Nat.factorization_eq_zero_of_not_dvd hA,
      Nat.factorization_eq_zero_of_not_dvd hB] at hstep
    rw [show a + (j + 1) = a + j + 1 by omega]
    rw [← ih (by omega)]
    omega

end OMA.Erdos396R1H1

open OMA.Erdos396R1H1 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1.H1 := by
  intro a L p e hp hL
  by_cases hex : ∃ i0 ∈ range L, p ∣ a + i0 + 1
  · obtain ⟨i0, hi0, hdiv⟩ := hex
    have hi0' := mem_range.mp hi0
    have h2 : p ≠ 2 := by omega
    -- every other index is coprime to `p`
    have hother : ∀ i ∈ range L, i ≠ i0 → (a + i + 1).factorization p = 0 := by
      intro i hi hne
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      have hi' := mem_range.mp hi
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have he : a + i0 + 1 = (a + i + 1) + (i0 - i) := by omega
        rw [he] at hdiv
        have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right hd).mp hdiv)
        omega
      · have he : a + i + 1 = (a + i0 + 1) + (i - i0) := by omega
        rw [he] at hd
        have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right hdiv).mp hd)
        omega
    have hsum : (∑ i ∈ range L, (e i + 1) * (a + i + 1).factorization p) =
        (e i0 + 1) * (a + i0 + 1).factorization p := by
      apply Finset.sum_eq_single i0
      · intro i hi hne
        rw [hother i hi hne, mul_zero]
      · intro h; exact absurd hi0 h
    -- the exponent at the multiple of `p`
    have hflat := flat hp h2 i0 hdiv (by omega) i0 le_rfl
    have hst := step h2 (a + i0)
    have hB : ¬ p ∣ 2 * (a + i0) + 1 := by
      intro hd
      have h2d : p ∣ 2 * (a + i0 + 1) := Dvd.dvd.mul_left hdiv 2
      have he : 2 * (a + i0 + 1) = (2 * (a + i0) + 1) + 1 := by omega
      rw [he] at h2d
      have := (Nat.dvd_add_right hd).mp h2d
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    rw [Nat.factorization_eq_zero_of_not_dvd hB, hflat] at hst
    rw [hsum]
    constructor
    · intro h
      have := h i0 hi0
      rw [add_mul, one_mul]
      omega
    · intro h i hi
      by_cases hne : i = i0
      · rw [hne]
        rw [add_mul, one_mul] at h
        omega
      · rw [hother i hi hne, mul_zero]
        exact Nat.zero_le _
  · push Not at hex
    have hz : ∀ i ∈ range L, (a + i + 1).factorization p = 0 :=
      fun i hi => Nat.factorization_eq_zero_of_not_dvd (hex i hi)
    constructor
    · intro _
      rw [Finset.sum_eq_zero (fun i hi => by rw [hz i hi, mul_zero])]
      exact Nat.zero_le _
    · intro _ i hi
      rw [hz i hi, mul_zero]
      exact Nat.zero_le _
