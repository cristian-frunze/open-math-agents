import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3_H2_R4_H1_R1
import Mathlib

/-!
# Step: `r 4 (3 ^ j)` is nonnegative as a real number

A cast of a natural number is nonnegative.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3_H2_R4_H1_R1.H2 :=
  fun _ => Nat.cast_nonneg _
