import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R3
import Mathlib

/-!
# Step Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R3.H2.R3.H2

One carry of `n + n` in base `p` forces `s_p(2n) < 2 s_p(n)`.

The hypothesis gives an index `j ≥ 1` with `p ^ j ≤ n % p ^ j + n % p ^ j`, so by Kummer
(`Nat.factorization_choose'`) `p` divides `(n + n).choose n`. Then the digit-sum form of
Kummer's theorem, `(p - 1) * v_p ((n + n).choose n) = s_p(n) + s_p(n) - s_p(n + n)`, has a
positive left side, which gives the strict inequality.
-/

-- The divisibility block is adapted from SulkBash's merged proofs/Erdos396.erdos_396.R2.H2.R2.H1.lean
-- (same Kummer argument via Nat.factorization_choose').

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R3.H2 := by
  intro p n hp hex
  obtain ⟨j, hj, hc⟩ := hex
  have : Fact p.Prime := ⟨hp⟩
  have hne : (n + n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hdvd : p ∣ (n + n).choose n := by
    rw [hp.dvd_iff_one_le_factorization hne,
      Nat.factorization_choose' hp (by omega : Nat.log p (n + n) < j + 1 + Nat.log p (n + n))]
    apply Finset.card_pos.mpr
    refine ⟨j, ?_⟩
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hj, by omega⟩, ?_⟩
    omega
  have hv : 1 ≤ padicValNat p ((n + n).choose n) :=
    one_le_padicValNat_of_dvd hne hdvd
  have hk := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p) (k := n) (n := n)
  have hp2 : 2 ≤ p := hp.two_le
  have h1 : 1 ≤ (p - 1) * padicValNat p ((n + n).choose n) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  rw [two_mul, two_mul]
  omega
