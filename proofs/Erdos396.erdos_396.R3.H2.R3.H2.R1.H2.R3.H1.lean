import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3
import Mathlib

/-!
A prime dividing none of `n, n - 1, …, n - k` has `p`-adic valuation `0` at every term of the
block, so the block sum vanishes: `Finset.sum_eq_zero` with `padicValNat.eq_zero_of_not_dvd`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3.H1 := by
  intro n k p h
  refine Finset.sum_eq_zero fun i hi => padicValNat.eq_zero_of_not_dvd (h i ?_)
  rw [Finset.mem_range] at hi
  omega
