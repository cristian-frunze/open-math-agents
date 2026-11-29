import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R1
import Mathlib

-- Proof of step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R1.H3.R1.H1

namespace OMA.D1R11

open Finset

-- indicator of a large base-p digit at position k of x
def dig (p x k : ℕ) : ℕ := if p ≤ 2 * (x / p ^ k % p) then 1 else 0

-- number of large digits among positions 0, ..., N-1
def D (p x N : ℕ) : ℕ := ∑ k ∈ range N, dig p x k

theorem cnt_eq (p x : ℕ) :
    ((Ico 1 (Nat.log p x + 2)).filter fun j => p ≤ 2 * (x / p^(j-1) % p)).card =
      D p x (Nat.log p x + 1) := by
  rw [Finset.card_filter, Finset.sum_Ico_eq_sum_range]
  unfold D dig
  apply Finset.sum_congr (by congr 1)
  intro k _
  simp

theorem D_stable {p x N : ℕ} (hp : 1 < p) (hN : Nat.log p x + 1 ≤ N) :
    D p x N = D p x (Nat.log p x + 1) := by
  unfold D
  rw [← Finset.sum_range_add_sum_Ico _ hN]
  have hz : ∑ k ∈ Ico (Nat.log p x + 1) N, dig p x k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk1 := (Finset.mem_Ico.mp hk).1
    have hlt : x < p ^ k :=
      (Nat.lt_pow_succ_log_self hp x).trans_le (Nat.pow_le_pow_right (by omega) hk1)
    unfold dig
    rw [Nat.div_eq_of_lt hlt]
    simp
    omega
  rw [hz, add_zero]

theorem D_step {p x r : ℕ} (hp : 1 < p) (hr : r < p) (N : ℕ) :
    D p (p * x + r) (N + 1) = (if p ≤ 2 * r then 1 else 0) + D p x N := by
  unfold D
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  · unfold dig
    simp [Nat.mod_eq_of_lt hr]
  · apply Finset.sum_congr rfl
    intro k _
    unfold dig
    have h1 : (p * x + r) / p = x := by
      rw [add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, h1]

theorem D_pow {p m : ℕ} (hp : 1 < p) (N : ℕ) :
    ∀ w : ℕ, D p (p ^ w * m) (N + w) = D p m N := by
  intro w
  induction w with
  | zero => simp
  | succ w ih =>
    have h := D_step (x := p ^ w * m) (r := 0) hp (by omega) (N + w)
    rw [add_zero, ← mul_assoc, ← pow_succ'] at h
    rw [← add_assoc, h, ih]
    simp
    omega

theorem solution_aux : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R1.H1 := by
  intro p v m i hp hv hi hm
  dsimp only
  have hp1 := hp.one_lt
  rw [cnt_eq, cnt_eq]
  set n := p ^ v * m + i with hn
  set M := Nat.log p n + Nat.log p m + 2 with hM
  have hA : D p n (M + v) = D p n (Nat.log p n + 1) := D_stable hp1 (by omega)
  have hB : D p m M = D p m (Nat.log p m + 1) := D_stable hp1 (by omega)
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
  have hn' : n = p * (p ^ w * m) + i := by rw [hn, pow_succ', mul_assoc]
  have hC : D p n (M + w + 1) = (if p ≤ 2 * i then 1 else 0) + D p (p ^ w * m) (M + w) := by
    rw [hn']; exact D_step hp1 hi _
  rw [← hA, ← hB, show M + w.succ = M + w + 1 by omega, hC, D_pow hp1, add_comm]

end OMA.D1R11

-- Digit identity: n = p^v * m + i has the digits of m shifted up by v places,
-- v - 1 zero digits, and units digit i.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R1.H1 := by
  exact OMA.D1R11.solution_aux
