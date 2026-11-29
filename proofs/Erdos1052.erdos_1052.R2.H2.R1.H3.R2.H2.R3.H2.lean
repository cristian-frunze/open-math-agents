import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R3
import Mathlib

/-!
Step Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H2.R3.H2, hypothesis H2 of the pending reduction
Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H2.R3. A prime `t ∈ S` divides the right side `2 * b * ∏ p`, so it divides
`u * ∏ (1 + p)`. If it divides some `1 + y` with `y ∈ S` we are done. Otherwise it divides a factor `1 + q ^ e` of
`u` with `q ^ e` the exact power of a prime `q` in `b = 2 ^ a * c`: for `q = 2` this factor is `1 + 2 ^ a`, and for
odd `q` it is a positive number at most `1 + c < t`, which `t` cannot divide.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R3.H2 := by
  intro c hc a S b u _ _ hS hbal t ht htc
  have htp : t.Prime := (hS t ht).1
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact absurd hc (by decide)
  have hc2 : ¬ 2 ∣ c := Nat.odd_iff.mp hc |> fun h h2 => by omega
  have hdvd : t ∣ u * ∏ p ∈ S, (1 + p) := by
    rw [hbal]
    exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ ht) _
  rcases (Nat.Prime.dvd_mul htp).1 hdvd with hu | hprod
  · left
    obtain ⟨q, hq, hqd⟩ := (Prime.dvd_finsetProd_iff htp.prime _).1 hu
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    by_cases hq2 : q = 2
    · subst hq2
      have hfb : b.factorization 2 = a := by
        simp only [b]
        rw [Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hc2]
        rfl
      rw [hfb] at hqd
      simpa [add_comm] using hqd
    · exfalso
      have hq2a : ¬ q ∣ 2 ^ a := fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).1
        (hqp.dvd_of_dvd_pow h))
      have hfb : b.factorization q = c.factorization q := by
        simp only [b]
        rw [Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hq2a, zero_add]
      rw [hfb] at hqd
      have hle : q ^ c.factorization q ≤ c := Nat.ordProj_le q hc0
      have := Nat.le_of_dvd (by positivity) hqd
      omega
  · right
    exact (Prime.dvd_finsetProd_iff htp.prime _).1 hprod
