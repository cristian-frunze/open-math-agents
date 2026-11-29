import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R1_H2_R2
import Mathlib

/-!
# Step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R3.H3.R1.H2.R2.H1

A carry position `j` satisfies `p ^ j ≤ 2 * (n % p ^ j) ≤ 2 * n`, so `j ≤ log_p (2 * n)` because `1 < p`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R1_H2_R2.H1 := by
  intro p n j hp _ h
  have h2 : p ^ j ≤ 2 * n := le_trans h (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j)))
  exact Nat.le_log_of_pow_le hp.one_lt h2
