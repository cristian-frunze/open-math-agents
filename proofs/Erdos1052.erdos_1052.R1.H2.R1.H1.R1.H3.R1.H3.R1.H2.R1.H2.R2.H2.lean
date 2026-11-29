import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R2
import Mathlib

-- Bounded 2-adic valuation a <= A: the filtered product of distinct prime factors of 2 ^ a + 1 divides 2 ^ a + 1,
-- and 2 ^ a + 1 <= 2 ^ A + 1 <= (2 ^ A + 1) * 2 ^ (a / 2).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R2.H2 := by
  intro B A n _ S _ _ _ _ _ _ _ _ hA
  refine le_trans (Nat.le_of_dvd (by positivity)
    (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
      (Nat.prod_primeFactors_dvd _))) ?_
  refine le_trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by norm_num) hA) 1) ?_
  exact Nat.le_mul_of_pos_right _ (by positivity)
