import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R1
import Mathlib

/-! Mersenne children of a seed prime r. The primes of M are distinct and divide 1 + r, so their
product divides 1 + r. It is odd, hence coprime to the 2-power part, so it divides
ordCompl[2] (1 + r), and 7 ^ |M| is at most the product. Since r is odd, 2 also divides 1 + r,
so 2 times the product divides 1 + r. Each q in M divides the product, so 2 q <= 1 + r, and q < r
follows from q >= 7. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R1.H3 := by
  intro r M hr hr3 hM
  have hodd_r : Odd r := hr.odd_of_ne_two (by omega)
  have h2r : 2 ∣ 1 + r := by
    obtain ⟨k, hk⟩ := hodd_r
    exact ⟨k + 1, by omega⟩
  have hprod_dvd : (∏ q ∈ M, q) ∣ 1 + r :=
    Finset.prod_primes_dvd (1 + r) (fun q hq => (hM q hq).1.prime) (fun q hq => (hM q hq).2.2)
  have hcop : Nat.Coprime 2 (∏ q ∈ M, q) := by
    apply Nat.Coprime.prod_right
    intro q hq
    have hq' := hM q hq
    exact (Nat.coprime_primes Nat.prime_two hq'.1).mpr (by omega)
  have h2prod_dvd : 2 * (∏ q ∈ M, q) ∣ 1 + r :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2r hprod_dvd
  have hpos : 0 < 1 + r := by omega
  have h2prod_le : 2 * (∏ q ∈ M, q) ≤ 1 + r := Nat.le_of_dvd hpos h2prod_dvd
  have hdvd_compl : (∏ q ∈ M, q) ∣ ordCompl[2] (1 + r) := by
    have hdec := Nat.ordProj_mul_ordCompl_eq_self (1 + r) 2
    have hcop2 : Nat.Coprime (∏ q ∈ M, q) (2 ^ (1 + r).factorization 2) :=
      Nat.Coprime.pow_right _ hcop.symm
    rw [← hdec] at hprod_dvd
    exact hcop2.dvd_of_dvd_mul_left hprod_dvd
  have hcompl_pos : 0 < ordCompl[2] (1 + r) := Nat.ordCompl_pos 2 (by omega)
  have h7 : 7 ^ M.card ≤ ∏ q ∈ M, q :=
    Finset.pow_card_le_prod M (fun q => q) 7 (fun q hq => (hM q hq).2.1)
  refine ⟨le_trans h7 (Nat.le_of_dvd hcompl_pos hdvd_compl), h2prod_le, ?_⟩
  intro q hq
  have hprod_pos : 0 < ∏ q ∈ M, q :=
    Finset.prod_pos (fun x hx => (hM x hx).1.pos)
  have hqle : q ≤ ∏ q ∈ M, q := Nat.le_of_dvd hprod_pos (Finset.dvd_prod_of_mem _ hq)
  have hq7 := (hM q hq).2.1
  constructor <;> omega

