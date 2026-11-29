import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H2.R3
-- Credit for the reduction: Jiho Lee (DPS0340)
-- M is the set of t in S with 1 + t a power of 2. The product of 1 + t over M divides the product of 1 + p
-- over S, which divides 2 * b * (product of S) = 2 ^ (a + 1) * (odd number), since c is odd and every p in S
-- is an odd prime. So the 2-adic exponents e(t) = v2(1 + t) over M add up to at most a + 1.
-- The exponents are distinct (1 + t = 2 ^ e(t)) and at least 2 (t is at least 3), so their sum is at least
-- 2 + 3 + ... + (|M| + 1), which gives |M| * (|M| + 3) <= 2 * (a + 1).

namespace OMA.Erdos1052R2H2R1H3R2H2R3H1

open scoped BigOperators

/-- A finset of naturals, each at least 2, has `card * (card + 3) ≤ 2 * sum`:
the sum is at least `2 + 3 + ... + (card + 1)`. -/
theorem card_bound (E : Finset ℕ) (h : ∀ e ∈ E, 2 ≤ e) :
    E.card * (E.card + 3) ≤ 2 * ∑ e ∈ E, e := by
  induction E using Finset.induction_on_max with
  | empty => simp
  | insert m E hlt ih =>
    have hm : m ∉ E := fun hm => lt_irrefl m (hlt m hm)
    rw [Finset.card_insert_of_notMem hm, Finset.sum_insert hm]
    have ih' := ih (fun e he => h e (Finset.mem_insert_of_mem he))
    have h2 : 2 ≤ m := h m (Finset.mem_insert_self m E)
    have hsub : E ⊆ Finset.Ico 2 m := by
      intro e he
      rw [Finset.mem_Ico]
      exact ⟨h e (Finset.mem_insert_of_mem he), hlt e he⟩
    have hc : E.card ≤ m - 2 := by
      have := Finset.card_le_card hsub
      simpa using this
    have hk : E.card + 2 ≤ m := by omega
    nlinarith

end OMA.Erdos1052R2H2R1H3R2H2R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R3.H1 := by
  intro c hc a S
  dsimp only
  intro ha hsub hS hbal
  set M := S.filter (fun t => ordCompl[2] (1 + t) = 1) with hM
  have hMS : M ⊆ S := Finset.filter_subset _ _
  -- for t ∈ M, 1 + t is a power of 2
  have hpow : ∀ t ∈ M, 2 ^ ((1 + t).factorization 2) = 1 + t := by
    intro t ht
    have h1 := (Finset.mem_filter.1 ht).2
    have := Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2
    rw [h1, mul_one] at this
    exact this
  -- c times the product of S is odd
  have hnd : ¬ 2 ∣ c * ∏ p ∈ S, p := by
    intro h2
    rcases (Nat.prime_two.prime.dvd_mul).1 h2 with h2 | h2
    · exact (Nat.not_even_iff_odd.2 hc) (even_iff_two_dvd.2 h2)
    · obtain ⟨p, hp, hp2⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).1 h2
      have hpp := (hS p hp).1
      have h3 : 3 ≤ p := (Finset.mem_Icc.1 (hsub hp)).1
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).1 hp2
      omega
  -- the 2-adic valuations over M add up to at most a + 1
  have hsum : ∑ t ∈ M, (1 + t).factorization 2 ≤ a + 1 := by
    have hdvd1 : ∏ t ∈ M, (1 + t) ∣ ∏ p ∈ S, (1 + p) :=
      Finset.prod_dvd_prod_of_subset _ _ _ hMS
    have hprodM : ∏ t ∈ M, (1 + t) = 2 ^ (∑ t ∈ M, (1 + t).factorization 2) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl (fun t ht => (hpow t ht).symm)
    have hdvd2 : ∏ p ∈ S, (1 + p) ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
      have h0 : ∏ p ∈ S, (1 + p) ∣
          (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
            ∏ p ∈ S, (1 + p) := dvd_mul_left _ _
      rw [hbal] at h0
      have he : 2 * (2 ^ a * c) * ∏ p ∈ S, p = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by ring
      rw [he] at h0
      exact h0
    have hcop : Nat.Coprime (2 ^ (∑ t ∈ M, (1 + t).factorization 2)) (c * ∏ p ∈ S, p) :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hnd)
    have h3 : 2 ^ (∑ t ∈ M, (1 + t).factorization 2) ∣ 2 ^ (a + 1) :=
      hcop.dvd_of_dvd_mul_right (hprodM ▸ dvd_trans hdvd1 hdvd2)
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 h3
  have hinj : Set.InjOn (fun t => (1 + t).factorization 2) (M : Set ℕ) := by
    intro x hx y hy hxy
    have e1 := hpow x hx
    have e2 := hpow y hy
    simp only at hxy
    rw [hxy] at e1
    omega
  have hge : ∀ t ∈ M, 2 ≤ (1 + t).factorization 2 := by
    intro t ht
    have h3 : 3 ≤ t := (Finset.mem_Icc.1 (hsub (hMS ht))).1
    have e1 := hpow t ht
    by_contra hlt
    have : 2 ^ ((1 + t).factorization 2) ≤ 2 ^ 1 :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have key := OMA.Erdos1052R2H2R1H3R2H2R3H1.card_bound
    (M.image (fun t => (1 + t).factorization 2))
    (by
      intro e he
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 he
      exact hge t ht)
  rw [Finset.card_image_of_injOn hinj, Finset.sum_image hinj] at key
  calc M.card * (M.card + 3) ≤ 2 * ∑ t ∈ M, (1 + t).factorization 2 := key
    _ ≤ 2 * (a + 1) := by omega
