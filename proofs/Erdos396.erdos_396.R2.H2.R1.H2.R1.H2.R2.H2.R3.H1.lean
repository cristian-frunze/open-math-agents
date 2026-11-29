import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R3
import Mathlib

/-!
# `Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R2.H2.R3.H1`

A base-`p` digit `d = ⌊n / p^r⌋ mod p` with `p ≤ 2d` gives a carry at place `r + 1`:
`n mod p^(r+1) = n mod p^r + p^r d`, so `2 (n mod p^(r+1)) ≥ p^r · 2d ≥ p^(r+1)`. Take `j = r + 1`.
-/

-- The `hmod` step follows the fleet's digit proof (desk-6, `Erdos396.erdos_396.R2.H2.R3.H2.R2.H3.R2.H2`).
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R3.H1 := by
  intro p n _hp ⟨r, hr⟩
  refine ⟨r + 1, Nat.le_add_left 1 r, ?_⟩
  have hmod : n % p ^ (r + 1) = n % p ^ r + p ^ r * (n / p ^ r % p) := Nat.mod_pow_succ
  rw [hmod, pow_succ]
  nlinarith [Nat.zero_le (n % p ^ r), Nat.zero_le (p ^ r)]
