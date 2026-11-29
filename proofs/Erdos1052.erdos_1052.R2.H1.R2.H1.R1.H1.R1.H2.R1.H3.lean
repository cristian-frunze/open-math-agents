import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Step Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H1.R1.H2.R1.H3

Hypothesis H3 of the reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H1.R1.H2.R1.
For an odd prime `p`, the power `p ^ e` is odd, so `1 + p ^ e` is even.
Also `gcd (p ^ e, 1 + p ^ e) = gcd (p ^ e, 1) = 1`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1_H2_R1.H3 := by
  intro p e hp hp2
  obtain ⟨k, hk⟩ := (hp.odd_of_ne_two hp2).pow (n := e)
  refine ⟨⟨k + 1, by omega⟩, ?_⟩
  rw [Nat.coprime_comm, Nat.coprime_add_self_right]
  exact Nat.coprime_one_right _
