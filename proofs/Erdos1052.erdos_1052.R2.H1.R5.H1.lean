import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5
import Mathlib

/-
2-adic conservation, harmonic ceiling and the 1 mod 4 law for the repeated odd core.
The counting bound |S| + |R| ≤ v₂(n) + 1 and the split balance
(1 + 2^a) ∏_R (1 + q^e) ∏_S (1 + p) = 2^(a+1) ∏_R q^e ∏_S p are adapted from the merged
proof of Erdos1052.erdos_1052.R2.H1.R2.H1.R2.H1 (DPS0340). Splitting R by p % 4 gives the
three-way count, and |S| ≥ 4 gives 3 ≤ v₂(n). Since ∏_S p ≤ ∏_S (1 + p) and 1 + 2^a > 2^a,
the balance forces ∏_R (1 + q^e) < 2 ∏_R q^e, i.e. ∏_R (1 + 1/q^e) < 2; then
1 + Σ_R 1/q^e ≤ ∏_R (1 + 1/q^e) gives the sum bound. Every power of p ≡ 1 mod 4 is 1 mod 4.
-/

namespace Desk5Core

open Finset
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod
  prod_primeFactors_pow_self)

-- Adapted from the merged proofs/Erdos1052.erdos_1052.R2.H1.R2.H1.R2.H1.lean by DPS0340:
-- the counting bound S.card + R.card ≤ v₂(n) + 1 and the split balance identity.
theorem core (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (hS4 : 4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card) :
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card ≤
        n.factorization 2 + 1 ∧
    (1 + 2 ^ n.factorization 2) *
        (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
          (1 + q ^ n.factorization q)) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) =
      2 ^ (n.factorization 2 + 1) *
        (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
          q ^ n.factorization q) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) := by
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  have hn0 : n ≠ 0 := hnpos.ne'
  rw [sum_udiv_eq_prod hn0] at hsum
  have hodd_part : n.primeFactors.erase 2 = R ∪ S := by
    ext p
    simp only [R, S, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisjRS : Disjoint R S := by
    refine Finset.disjoint_left.mpr fun p hpR hpS => ?_
    exact (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have h2dvd_each : ∀ p ∈ R ∪ S, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hp' : p ∈ n.primeFactors.erase 2 := hodd_part ▸ hp
    obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hp'
    have hodd : Odd p := (Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2
    obtain ⟨k, hk⟩ := hodd.pow (n := n.factorization p)
    exact ⟨k + 1, by omega⟩
  have hpow2_dvd : 2 ^ (R.card + S.card) ∣ ∏ p ∈ R ∪ S, (1 + p ^ n.factorization p) := by
    rw [← Finset.card_union_of_disjoint hdisjRS]
    have h1 : ∏ _p ∈ R ∪ S, (2 : ℕ) ∣ ∏ p ∈ R ∪ S, (1 + p ^ n.factorization p) :=
      Finset.prod_dvd_prod_of_dvd _ _ h2dvd_each
    simpa [Finset.prod_const] using h1
  have hsub_pf : R ∪ S ⊆ n.primeFactors := by
    rw [← hodd_part]; exact Finset.erase_subset 2 _
  have hpow2_2n : 2 ^ (R.card + S.card) ∣ 2 * n := by
    rw [← hsum]
    exact hpow2_dvd.trans (Finset.prod_dvd_prod_of_subset (R ∪ S) n.primeFactors _ hsub_pf)
  have hcnt : S.card + R.card ≤ n.factorization 2 + 1 := by
    have hv := (Nat.factorization_le_iff_dvd (by positivity : 2 ^ (R.card + S.card) ≠ 0)
      (by positivity : 2 * n ≠ 0)).mpr hpow2_2n 2
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two] at hv
    omega
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hprod_lhs : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q)) *
        (∏ p ∈ S, (1 + p)) := by
    rw [← Finset.mul_prod_erase _ _ h2mem, hodd_part, Finset.prod_union hdisjRS, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hprod_rhs : 2 * n =
      2 ^ (n.factorization 2 + 1) * (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) := by
    conv_lhs => rw [← prod_primeFactors_pow_self hn0]
    rw [← Finset.mul_prod_erase _ _ h2mem, hodd_part, Finset.prod_union hdisjRS]
    have hS1 : ∏ p ∈ S, p ^ n.factorization p = ∏ p ∈ S, p :=
      Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
    rw [hS1, pow_succ]
    ring
  refine ⟨hcnt, ?_⟩
  rw [← hprod_lhs, ← hprod_rhs, hsum]

-- Copied from the reduction file reductions/Erdos1052.erdos_1052.R2.H1.R5.lean (mattdorman).
theorem mod4_one {p : ℕ} (hp : p % 4 = 1) (e : ℕ) : (1 + p ^ e) % 4 = 2 := by
  have hpow : p ^ e % 4 = 1 := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ, Nat.mul_mod, ih, hp]
  rw [Nat.add_mod, hpow]

theorem one_add_sum_le_prod (s : Finset ℕ) (x : ℕ → ℚ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    1 + ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 + x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hxa : 0 ≤ x a := hx a (Finset.mem_insert_self a s)
    have ih' := ih fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hs : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi => hx i (Finset.mem_insert_of_mem hi)
    nlinarith

-- From (1 + 2^a) A C = 2^(a+1) B D with D ≤ C and B, D > 0 we get A < 2 B.
theorem ratio_lt {a A B C D : ℕ} (hB : 0 < B) (hD : 0 < D) (hDC : D ≤ C)
    (h : (1 + 2 ^ a) * A * C = 2 ^ (a + 1) * B * D) : A < 2 * B := by
  by_contra hc
  rw [not_lt] at hc
  have h1 : (1 + 2 ^ a) * (2 * B) * D ≤ (1 + 2 ^ a) * A * C :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hc) hDC
  have h2 : (1 + 2 ^ a) * (2 * B) * D = 2 ^ (a + 1) * B * D + 2 * (B * D) := by ring
  have h3 : 0 < B * D := Nat.mul_pos hB hD
  omega

theorem main (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (hS4 : 4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card) :
    3 ≤ n.factorization 2 ∧
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3)).card ≤
      n.factorization 2 + 1 ∧
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      (1 + (1 : ℚ) / (p ^ n.factorization p : ℚ))) < 2 ∧
    (∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      (1 : ℚ) / (p ^ n.factorization p : ℚ)) < 1 ∧
    (∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1),
      (1 + p ^ n.factorization p) % 4 = 2) := by
  obtain ⟨hcnt, hbal⟩ := core n hn hS4
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have hR1 : R.filter (fun p => p % 4 = 1) =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1) := by
    ext p; simp only [R, Finset.mem_filter]; tauto
  have hR3 : R.filter (fun p => ¬ p % 4 = 1) =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3) := by
    ext p
    simp only [R, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, hpne2, hfac⟩, hnot1⟩
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hodd : p % 2 = 1 := by
        rcases hprime.eq_two_or_odd with rfl | h
        · exact absurd rfl hpne2
        · exact h
      exact ⟨hp, hpne2, hfac, by omega⟩
    · rintro ⟨hp, hpne2, hfac, hp3⟩
      exact ⟨⟨hp, hpne2, hfac⟩, by omega⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := R) (fun p => p % 4 = 1)
  rw [hR1, hR3] at hsplit
  -- the product bound
  have hRpos : ∀ q ∈ R, 0 < q := fun q hq =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos
  have hSpos : ∀ q ∈ S, 0 < q := fun q hq =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos
  have hB : 0 < ∏ q ∈ R, q ^ n.factorization q :=
    Finset.prod_pos fun q hq => pow_pos (hRpos q hq) _
  have hD : 0 < ∏ p ∈ S, p := Finset.prod_pos hSpos
  have hDC : ∏ p ∈ S, p ≤ ∏ p ∈ S, (1 + p) :=
    Finset.prod_le_prod' fun p _ => Nat.le_add_left p 1
  have hlt := ratio_lt hB hD hDC hbal
  have hterm : ∀ q ∈ R, (1 + (1 : ℚ) / (q ^ n.factorization q : ℚ)) =
      ((1 + q ^ n.factorization q : ℕ) : ℚ) / ((q ^ n.factorization q : ℕ) : ℚ) := by
    intro q hq
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (hRpos q hq).ne'
    push_cast
    field_simp
    ring
  have hprodQ : (∏ p ∈ R, (1 + (1 : ℚ) / (p ^ n.factorization p : ℚ))) =
      ((∏ q ∈ R, (1 + q ^ n.factorization q) : ℕ) : ℚ) /
        ((∏ q ∈ R, q ^ n.factorization q : ℕ) : ℚ) := by
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, Nat.cast_prod, Nat.cast_prod]
  have hprod : (∏ p ∈ R, (1 + (1 : ℚ) / (p ^ n.factorization p : ℚ))) < 2 := by
    rw [hprodQ, div_lt_iff₀ (by exact_mod_cast hB)]
    exact_mod_cast hlt
  have hsumle := one_add_sum_le_prod R (fun p => (1 : ℚ) / (p ^ n.factorization p : ℚ))
    (fun p _ => by positivity)
  refine ⟨by omega, by omega, hprod, by linarith, ?_⟩
  intro p hp
  exact mod4_one (Finset.mem_filter.mp hp).2.2.2 _

end Desk5Core

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R5.H1 := Desk5Core.main
