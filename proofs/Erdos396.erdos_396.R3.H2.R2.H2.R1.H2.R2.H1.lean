import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2
import Mathlib

/-!
Kummer's theorem in the window `1 ≤ j ≤ log_p (2n)`: the carry count equals the exponent of `p`
in `C(2n, n)`. Mathlib's `Nat.factorization_choose'` with `b = log_p (2n) + 1` gives the count over
`Ico 1 (log_p (2n) + 1)`, which is the same finset as `Icc 1 (log_p (2n))`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2.H1 := by
  intro n p hp
  have hlog : Nat.log p (n + n) < Nat.log p (n + n) + 1 := Nat.lt_succ_self _
  have hfac := Nat.factorization_choose' (p := p) (n := n) (k := n) hp hlog
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, hfac]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, by omega⟩, by omega⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, by omega⟩, by omega⟩
