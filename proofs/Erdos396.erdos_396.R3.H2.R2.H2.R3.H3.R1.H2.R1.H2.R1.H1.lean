import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction
-- Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R1.H2.R1

/-! p ^ j <= 2 (n % p ^ j) <= 2 n, and p >= 2, so j <= log_p (2 n). -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R1_H2_R1.H1 := by
  intro p n j hp _ h
  have hmod : n % p ^ j ≤ n := Nat.mod_le n (p ^ j)
  exact Nat.le_log_of_pow_le hp.one_lt (by omega)
