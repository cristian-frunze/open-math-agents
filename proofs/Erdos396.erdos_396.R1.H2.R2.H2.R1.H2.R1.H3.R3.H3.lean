import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R1_H3_R3
import Mathlib

/-!
# `Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R1.H3.R3.H3`

A carry place `j` (with `p ^ j ≤ 2 * (n % p ^ j)`) satisfies `p ^ j ≤ 2 * n`, since `n % p ^ j ≤ n`.
As `1 < p`, this gives `j ≤ Nat.log p (2 * n)`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R1_H3_R3.H3 := by
  intro n p j hp _hn h
  have hle : p ^ j ≤ 2 * n := le_trans h (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j)))
  exact Nat.le_log_of_pow_le hp.one_lt hle
