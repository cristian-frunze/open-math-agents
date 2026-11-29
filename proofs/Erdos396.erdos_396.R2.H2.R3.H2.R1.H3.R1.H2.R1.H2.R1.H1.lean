import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Step Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R1.H2.R1.H2.R1.H1

From `p ∣ n - i` and `i ≤ n` we get `n = i + p * k`, so `n % p = i % p = i` because `i < p`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n p i hip hin hd
  obtain ⟨k, hk⟩ := hd
  have hn : n = i + p * k := by omega
  rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip]
