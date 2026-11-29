import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro p e hp hp2 he
  have hodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
  have hpow : p ^ e % 4 = 1 := by
    rcases he with ⟨k, rfl⟩ | h4
    · have hsq : p ^ 2 % 4 = 1 := by
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h | h <;> simp [Nat.pow_mod, h]
      rw [← two_mul, pow_mul, Nat.pow_mod, hsq, one_pow]; rfl
    · rw [Nat.pow_mod, h4, one_pow]; rfl
  have hx : 1 + p ^ e = 2 * ((1 + p ^ e) / 2) := by omega
  have hm : ¬ 2 ∣ (1 + p ^ e) / 2 := by omega
  rw [hx, Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hm]
