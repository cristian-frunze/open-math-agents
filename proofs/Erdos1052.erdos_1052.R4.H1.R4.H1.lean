import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4
import Mathlib

-- Proof of step Erdos1052.erdos_1052.R4.H1.R4.H1

namespace OMA.D1R10

open Finset
open OMA.R_Erdos1052_erdos_1052_R4 (balance_eq prod_ppow_eq)

-- 3-adic count: each simple odd p with p % 3 = 2 puts a factor 3 into 1 + p, hence into 2 n.
theorem three_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3 := by
  have hbal := balance_eq hn
  have hnpos : 0 < n := hn.2
  have h2n_ne : 2 * n ≠ 0 := by omega
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2) with hS
  have hsub : S ⊆ n.primeFactors := Finset.filter_subset _ _
  have hprod_dvd : (∏ p ∈ S, (1 + p ^ n.factorization p)) ∣ 2 * n := by
    rw [← hbal]
    exact Finset.prod_dvd_prod_of_subset S n.primeFactors (fun p => 1 + p ^ n.factorization p) hsub
  have h3_each : ∀ p ∈ S, 3 ∣ (1 + p ^ n.factorization p) := by
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    rw [hmem.2.2.1, pow_one]
    omega
  have hpow : 3 ^ S.card ∣ ∏ p ∈ S, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ h3_each
  have h3pow : 3 ^ S.card ∣ 2 * n := hpow.trans hprod_dvd
  have hfac_le := (Nat.factorization_le_iff_dvd (by positivity) h2n_ne).mpr h3pow 3
  rw [Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
    Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply] at hfac_le
  have h23 : (Nat.factorization 2) 3 = 0 := by
    rw [Nat.Prime.factorization Nat.prime_two]
    simp
  omega

-- A unitary perfect number is even: for odd n every factor 1 + p ^ a is even, so 2 ^ ω(n) ∣ 2 n.
theorem two_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 2 ∣ n := by
  by_contra hodd
  have hbal := balance_eq hn
  have hnpos : 0 < n := hn.2
  have hppow := prod_ppow_eq hnpos.ne'
  have heach : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p % 2 = 1 := by
      rcases (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd with h | h
      · exact absurd (h ▸ hpn) hodd
      · exact h
    have hpm : (p ^ n.factorization p) % 2 = 1 := by
      rw [Nat.pow_mod, hp2]
      simp
    omega
  have hpow : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hbal, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ heach
  have hcard : n.primeFactors.card ≤ 1 := by
    by_contra h
    have h4 : 4 ∣ 2 * n :=
      (Nat.pow_dvd_pow 2 (show 2 ≤ n.primeFactors.card by omega)).trans hpow
    omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hbal
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    rw [hp, Finset.prod_singleton] at hbal hppow
    have hn1 : n = 1 := by omega
    have : p ∈ n.primeFactors := by rw [hp]; exact Finset.mem_singleton_self p
    rw [hn1, Nat.primeFactors_one] at this
    exact absurd this (Finset.notMem_empty p)

theorem one_le_prod_q (T : Finset ℕ) (g : ℕ → ℚ) (hg : ∀ p ∈ T, 0 ≤ g p) :
    1 ≤ ∏ p ∈ T, (1 + g p) := by
  have h := Finset.prod_le_prod (s := T) (f := fun _ : ℕ => (1 : ℚ))
    (g := fun p : ℕ => 1 + g p) (fun _ _ => zero_le_one) (fun p hp => by
      have := hg p hp
      linarith)
  simpa using h

theorem one_add_sum_le_prod (T : Finset ℕ) (g : ℕ → ℚ) (hg : ∀ p ∈ T, 0 ≤ g p) :
    1 + ∑ p ∈ T, g p ≤ ∏ p ∈ T, (1 + g p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ih' := ih (fun p hp => hg p (Finset.mem_insert_of_mem hp))
    have hga := hg a (Finset.mem_insert_self a T)
    have hs : 0 ≤ ∑ p ∈ T, g p :=
      Finset.sum_nonneg fun p hp => hg p (Finset.mem_insert_of_mem hp)
    have h1 := mul_le_mul_of_nonneg_left ih' (show (0 : ℚ) ≤ 1 + g a by linarith)
    nlinarith [mul_nonneg hga hs]

-- The rational balance equation: ∏ (1 + 1 / p ^ a) = 2 over p ^ a ∥ n.
theorem prod_inv_eq_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) = 2 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hpos : ∀ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ) ≠ 0 := fun p hp => by
    exact_mod_cast (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _).ne'
  rw [Finset.prod_congr rfl (fun p hp => by
    rw [add_comm (1 : ℚ), div_add_one (hpos p hp)])]
  rw [Finset.prod_div_distrib]
  have e1 : ∏ p ∈ n.primeFactors, ((1 : ℚ) + ((p ^ n.factorization p : ℕ) : ℚ)) = 2 * n := by
    have := congrArg (Nat.cast : ℕ → ℚ) (balance_eq hn)
    push_cast at this ⊢
    exact this
  have e2 : ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ) = n := by
    have := congrArg (Nat.cast : ℕ → ℚ) (prod_ppow_eq hn0)
    push_cast at this ⊢
    exact this
  rw [e1, e2]
  have : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
  field_simp

theorem prod_lt_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (1 + (1 : ℚ) / (p : ℚ))) < 2 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  set f : ℕ → ℚ := fun p => 1 / ((p ^ n.factorization p : ℕ) : ℚ) with hf
  have hf0 : ∀ p, 0 ≤ f p := fun p => by simp only [hf]; positivity
  have htot : ∏ p ∈ n.primeFactors, (1 + f p) = 2 := prod_inv_eq_two hn
  have hsplit := Finset.prod_filter_mul_prod_filter_not n.primeFactors
    (fun p => p ≠ 2 ∧ n.factorization p = 1) (fun p => 1 + f p)
  rw [htot] at hsplit
  have hS : (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (1 + (1 : ℚ) / (p : ℚ))) =
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + f p) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have h1 := (Finset.mem_filter.mp hp).2.2
    simp [hf, h1]
  rw [hS]
  set R := n.primeFactors.filter (fun p => ¬ (p ≠ 2 ∧ n.factorization p = 1)) with hR
  have h2mem : 2 ∈ R := by
    rw [hR, Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨⟨Nat.prime_two, two_dvd hn, hn0⟩, fun h => h.1 rfl⟩
  have hf2 : 0 < f 2 := by
    simp only [hf]
    positivity
  have hRgt : 1 < ∏ p ∈ R, (1 + f p) := by
    rw [← Finset.mul_prod_erase R _ h2mem]
    have h1 := one_le_prod_q (R.erase 2) f (fun p _ => hf0 p)
    nlinarith
  have hP1 := one_le_prod_q (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) f
    (fun p _ => hf0 p)
  nlinarith

end OMA.D1R10

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R4.H1 := by
  intro n hn
  refine ⟨OMA.D1R10.prod_lt_two hn, ?_, OMA.D1R10.three_bound hn⟩
  have h1 := OMA.D1R10.one_add_sum_le_prod
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
    (fun p => (1 : ℚ) / (p : ℚ)) (fun p _ => by positivity)
  have h2 := OMA.D1R10.prod_lt_two hn
  linarith
