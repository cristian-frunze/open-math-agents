import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4
import Mathlib

-- Step Erdos396.erdos_396.R4.H2.R4.H1: hypothesis H1 of reduction Erdos396.erdos_396.R4.H2.R4
-- Credit for the reduction: mattdorman
-- Part 1: Kummer (Nat.factorization_choose') with b = 2, which is allowed because n + n < p ^ 2 gives
-- log p (n + n) < 2. The count runs over Ico 1 2 = {1}, so it is 1 exactly when p <= n % p + n % p.
-- Part 2: if p does not divide n - i, then (n - i).factorization p = 0.

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R4.H1 := by
  refine ⟨?_, ?_⟩
  · intro p n hp hn h2
    have hb : Nat.log p (n + n) < 2 :=
      Nat.log_lt_of_lt_pow (by omega) (by rw [← two_mul]; exact h2)
    have hc : (2 * n).choose n = (n + n).choose n := by rw [two_mul]
    rw [Nat.centralBinom_eq_two_mul_choose, hc, Nat.factorization_choose' hp hb]
    have hI : Ico 1 2 = ({1} : Finset ℕ) := by decide
    rw [hI, Finset.filter_singleton, pow_one, ← two_mul]
    split_ifs <;> simp
  · intro k n p i hp hkn hkp h2 hi hnd
    rw [Nat.factorization_eq_zero_of_not_dvd hnd]
    exact Nat.zero_le _
