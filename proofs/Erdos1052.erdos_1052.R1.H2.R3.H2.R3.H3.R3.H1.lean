import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3_H3_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R3.H3.R3.H1: hypothesis H1 of
-- reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R3.H3.R3.
-- Proof: gcd (1 + m) m = gcd 1 m = 1 with m = p ^ e.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3_H3_R3.H1 := by
  intro p e
  exact Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)
