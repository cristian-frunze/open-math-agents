import OMAReductions.R_Erdos396_erdos_396_R9
import Mathlib

-- Step Erdos396.erdos_396.R9.H1 (reduction head 54f9e41c85): for k < n, the factorization criterion
-- for descFactorial n (k + 1) dividing centralBinom n, with the prime 2 written through binary digit sums.
-- The 2-adic valuation of descFactorial n (k + 1) is the sum of padicValNat 2 (n - i) for i up to k, and
-- the 2-adic valuation of centralBinom n = choose (n + n) n is the binary digit sum of n by Kummer's
-- theorem (Mathlib sub_one_mul_padicValNat_choose_eq_sub_sum_digits'), since the digits of 2 * n are
-- those of n with a 0 in front. The rest is Nat.factorization_prime_le_iff_dvd split at p = 2.
-- The descFactorial and factorization_prod steps follow the merged proof of Erdos396.erdos_396.R3.H1
-- (proofs/Erdos396.erdos_396.R3.H1.lean, by Santiago David Escobar Chico).
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R9.H1 := by
  intro k n hk
  have hn : ∀ i ∈ Finset.range (k + 1), n - i ≠ 0 := by
    intro i hi
    have := Finset.mem_range.mp hi
    omega
  have hd : Nat.descFactorial n (k + 1) ≠ 0 := by
    rw [Nat.descFactorial_eq_prod_range]
    exact Finset.prod_ne_zero_iff.mpr hn
  have hc : Nat.centralBinom n ≠ 0 := (Nat.centralBinom_pos n).ne'
  have h2d : (Nat.descFactorial n (k + 1)).factorization 2 =
      ∑ i ∈ Finset.range (k + 1), padicValNat 2 (n - i) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod hn, Finsupp.finsetSum_apply]
    simp only [Nat.factorization_def _ Nat.prime_two]
  have h2c : (Nat.centralBinom n).factorization 2 = (Nat.digits 2 n).sum := by
    have K := @sub_one_mul_padicValNat_choose_eq_sub_sum_digits' 2 n n ⟨Nat.prime_two⟩
    have hs : (Nat.digits 2 (n + n)).sum = (Nat.digits 2 n).sum := by
      rw [← two_mul, Nat.digits_base_mul (by norm_num) (by omega)]
      simp
    rw [hs, Nat.add_sub_cancel] at K
    rw [Nat.factorization_def _ Nat.prime_two, Nat.centralBinom_eq_two_mul_choose, two_mul]
    simpa using K
  rw [← Nat.factorization_prime_le_iff_dvd hd hc]
  constructor
  · rintro ⟨h2, hodd⟩ p hp
    by_cases e : p = 2
    · subst e
      rw [h2d, h2c]
      exact h2
    · exact hodd p hp e
  · intro h
    refine ⟨?_, fun p hp _ => h p hp⟩
    rw [← h2d, ← h2c]
    exact h 2 Nat.prime_two
