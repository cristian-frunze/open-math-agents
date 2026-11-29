import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R2
import Mathlib

/-!
# Step Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R2.H1

The hypothesis `p ^ j ≤ 2 * (n % p ^ j)` says that adding `n` to itself carries at digit position `j`
in base `p`. By Kummer's theorem (`Nat.factorization_choose'`), that carry makes the `p`-adic
valuation of `centralBinom n = (n + n).choose n` positive, so `p` divides it.
-/

-- The Kummer step below follows Isaac Martinez's merged proof
-- `proofs/Erdos396.erdos_396.R2.H2.R2.H1.lean`.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R2.H1 := by
  intro n p j hp hj hc
  have hcarry : p ^ j ≤ n % p ^ j + n % p ^ j := by omega
  have hne : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  have hcb : n.centralBinom = (n + n).choose n := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [hp.dvd_iff_one_le_factorization hne, hcb,
    Nat.factorization_choose' hp (by omega : Nat.log p (n + n) < j + 1 + Nat.log p (n + n))]
  apply Finset.card_pos.mpr
  refine ⟨j, ?_⟩
  rw [Finset.mem_filter, Finset.mem_Ico]
  exact ⟨⟨hj, by omega⟩, hcarry⟩
