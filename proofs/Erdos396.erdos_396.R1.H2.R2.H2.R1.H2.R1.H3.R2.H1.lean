import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R1_H3_R2

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R1.H3.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R1.H3.R2
-- With q = p ^ j > 0 and n = q * (n / q) + n % q, n % q < q: 2 * n < q * (2 * (n / q) + 2), so 2 * n / q ≤ 2 * (n / q) + 1.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R1_H3_R2.H1 := by
  intro n p j hp
  have hq : 0 < p ^ j := pow_pos hp j
  have hd := Nat.div_add_mod n (p ^ j)
  have hm := Nat.mod_lt n hq
  have h2 : 2 * n / p ^ j < 2 * (n / p ^ j) + 2 := by
    rw [Nat.div_lt_iff_lt_mul hq]
    nlinarith
  omega
