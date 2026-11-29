import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R3
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R2.H2.R3.H2: a carry of n + n in base p (some j >= 1 with
-- p^j <= 2 (n mod p^j)) forces a base-p digit of n of size at least p/2.
-- Proof by contraposition: if every digit d_r = n / p^r mod p has 2 d_r < p, then by induction on j
-- (Nat.mod_pow_succ: n mod p^(j+1) = n mod p^j + p^j d_j) we get 2 (n mod p^j) < p^j for every j.

namespace Erdos396CarryDigit

theorem small_mod (p n : ℕ) (hd : ∀ r : ℕ, 2 * ((n / p ^ r) % p) < p) :
    ∀ j : ℕ, 2 * (n % p ^ j) < p ^ j := by
  intro j
  induction j with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    rw [Nat.mod_pow_succ, pow_succ]
    have h2 : 2 * (n / p ^ j % p) + 1 ≤ p := hd j
    have h3 : 2 * (n % p ^ j) + 1 ≤ p ^ j := ih
    have h4 : p ^ j * (2 * (n / p ^ j % p) + 1) ≤ p ^ j * p := Nat.mul_le_mul_left _ h2
    nlinarith [h3, h4]

end Erdos396CarryDigit

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R3.H2 := by
  intro p n _hp hj
  by_contra hcon
  have h0 : ¬ p ≤ 2 * (n % p) := fun h => hcon (Or.inl h)
  have hr : ∀ r : ℕ, 1 ≤ r → ¬ p ≤ 2 * ((n / p ^ r) % p) :=
    fun r hr1 h => hcon (Or.inr ⟨r, hr1, h⟩)
  have hd : ∀ r : ℕ, 2 * ((n / p ^ r) % p) < p := by
    intro r
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · simpa using h0
    · exact Nat.lt_of_not_le (hr r hr1)
  obtain ⟨j, _, hjle⟩ := hj
  have := Erdos396CarryDigit.small_mod p n hd j
  omega
