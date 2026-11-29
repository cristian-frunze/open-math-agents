import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R2_H2_R1
import Mathlib

/-!
# Proof of `Erdos1052.erdos_1052.R6.H2.R2.H2.R1.H1`

Let `n` be unitary perfect with `v_3(n) = 1`, `a = v_2(n)`, `n = 2 ^ a * 3 * m`. Then `m` is
coprime to `6`, and the primes of `m` keep their exponents from `n`, which gives the first two
conjuncts. Write `P x` for the product of `1 + p ^ v_p(x)` over the primes of `x`. It is
multiplicative on coprime arguments (`P_mul`), and the unitary divisor-sum identity
`P n = 2 * n` (`prod_eq_two_mul`) becomes `P (2 ^ a) * 4 * S = 2 * 2 ^ a * 3 * m`.

* `a = 0`: `4 * S = 6 * m` with `m` odd, impossible.
* `a ≥ 1`: `(1 + 2 ^ a) * 4 * S = 2 * 2 ^ a * 3 * m`. Comparing 2-adic valuations
  (`1 + 2 ^ a` and `3 * m` are odd) gives `a = v_2(S) + 1`. With `S = 2 ^ s * S'`, cancelling
  `4 * 2 ^ s` leaves `(1 + 2 ^ a) * S' = 3 * m`, that is `3 * m = 2 * S + S'`.
-/

namespace DeskOneR39b

open Finset

/- The unitary divisor-sum product formula. The block from `mem_udiv` to `prod_eq_two_mul` is
copied from the merged reduction `reductions/Erdos1052.erdos_1052.R6.H2.R2.lean` (credit Carson1903),
where these lemmas are private. -/

lemma mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔
      d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

lemma self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

lemma proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n =
      (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico,
    Finset.mem_erase, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

lemma factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

lemma ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

lemma factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

lemma primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

lemma ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

lemma eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

lemma prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  have hn0 : n ≠ 0 := hpos.ne'
  have hsum : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
    rw [← Finset.sum_erase_add _ _ (self_mem_udiv hn0), ← proper_eq_erase, hs]
    ring
  rw [← hsum, Finset.prod_one_add]
  exact (Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn0))
    (fun S hS => ppart_mem_udiv hn0 (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)).symm

/- New work: the product is multiplicative, and the split `n = 2 ^ a * 3 * m`. -/

/-- The product of `1 + p ^ v_p(x)` over the primes of `x`. -/
def P (x : ℕ) : ℕ := ∏ p ∈ x.primeFactors, (1 + p ^ x.factorization p)

lemma factorization_mul_left_of_coprime {x y p : ℕ} (hxy : Nat.Coprime x y)
    (hp : p ∈ x.primeFactors) : (x * y).factorization p = x.factorization p := by
  rw [Nat.factorization_mul_of_coprime hxy, Finsupp.add_apply]
  have hpy : ¬ p ∣ y := by
    intro hpy
    have := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpy
    rw [hxy.gcd_eq_one] at this
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one this
  rw [Nat.factorization_eq_zero_of_not_dvd hpy, add_zero]

lemma P_mul {x y : ℕ} (hxy : Nat.Coprime x y) : P (x * y) = P x * P y := by
  unfold P
  rw [Nat.Coprime.primeFactors_mul hxy, prod_union (Nat.Coprime.disjoint_primeFactors hxy)]
  congr 1
  · apply prod_congr rfl
    intro p hp
    rw [factorization_mul_left_of_coprime hxy hp]
  · apply prod_congr rfl
    intro p hp
    rw [mul_comm x y, factorization_mul_left_of_coprime hxy.symm hp]

lemma P_three : P 3 = 4 := by
  unfold P
  rw [Nat.prime_three.primeFactors, prod_singleton, Nat.prime_three.factorization_self]
  norm_num

lemma P_two_pow {a : ℕ} (ha : a ≠ 0) : P (2 ^ a) = 1 + 2 ^ a := by
  unfold P
  rw [Nat.primeFactors_prime_pow ha Nat.prime_two, prod_singleton,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_same]

lemma P_one : P 1 = 1 := by
  simp [P]

theorem core (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (h3 : n.factorization 3 = 1)
    (hc : (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤ 1)
    (a m S : ℕ) (ha : a = padicValNat 2 n) (hm : m = n / (3 * 2 ^ a))
    (hS : S = ∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1)) :
    m.Coprime 6 ∧
      (m.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (m.factorization p))).card ≤ 1 ∧
      a = padicValNat 2 S + 1 ∧ 3 * m = 2 * S + S / 2 ^ padicValNat 2 S := by
  have hn0 : n ≠ 0 := hn.2.ne'
  -- the odd part `c` of `n`
  have h2a : 2 ^ a ∣ n := ha ▸ pow_padicValNat_dvd
  obtain ⟨c, hcn⟩ := h2a
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hn0 (by simpa using hcn)
  have hcodd : ¬ 2 ∣ c := by
    rintro ⟨d, rfl⟩
    have hdvd : 2 ^ (a + 1) ∣ n := ⟨d, by rw [hcn, pow_succ]; ring⟩
    rw [ha] at hdvd
    exact pow_succ_padicValNat_not_dvd hn0 hdvd
  have h3n : 3 ∣ n := (Nat.prime_three.dvd_iff_one_le_factorization hn0).mpr (by omega)
  have h3c : 3 ∣ c := by
    have hcop : Nat.Coprime 3 (2 ^ a) :=
      Nat.Coprime.pow_right a (by decide : Nat.Coprime 3 2)
    exact hcop.dvd_of_dvd_mul_left (hcn ▸ h3n)
  obtain ⟨m', hm'⟩ := h3c
  have hmm : m = m' := by
    rw [hm, hcn, hm', Nat.mul_comm 3 (2 ^ a), ← Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (by positivity)]
  subst hmm
  have hneq : n = 2 ^ a * (3 * m) := by rw [hcn, hm']
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hc0 (by simpa using hm')
  have hmodd : ¬ 2 ∣ m := fun h => hcodd (hm' ▸ Dvd.dvd.mul_left h 3)
  have hfac (p : ℕ) : n.factorization p =
      (2 ^ a).factorization p + (Nat.factorization 3 p + m.factorization p) := by
    rw [hneq, Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_mul (by norm_num) hm0, Finsupp.add_apply]
  have hm3 : ¬ 3 ∣ m := by
    intro h
    have h1 : 1 ≤ m.factorization 3 := (Nat.prime_three.dvd_iff_one_le_factorization hm0).mp h
    have h2 := hfac 3
    rw [Nat.prime_three.factorization_self, h3] at h2
    omega
  have hcop2 : Nat.Coprime m 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hmodd).symm
  have hcop3 : Nat.Coprime m 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr hm3).symm
  have hcop6 : m.Coprime 6 := by
    have := Nat.Coprime.mul_right hcop2 hcop3
    simpa using this
  -- exponents of the primes of `m` agree in `m` and `n`
  have hsame (p : ℕ) (hp : p ∈ m.primeFactors) : n.factorization p = m.factorization p := by
    have hpdvd := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by rintro rfl; exact hmodd hpdvd
    have hp3 : p ≠ 3 := by rintro rfl; exact hm3 hpdvd
    rw [hfac p, Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hp2,
      Nat.prime_three.factorization, Finsupp.single_eq_of_ne hp3]
    simp
  refine ⟨hcop6, ?_, ?_⟩
  · refine le_trans (card_le_card ?_) hc
    intro p hp
    obtain ⟨hpm, hmod, hodd⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨?_, hmod, hsame p hpm ▸ hodd⟩
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpm,
      hneq ▸ Dvd.dvd.mul_left (Dvd.dvd.mul_left (Nat.dvd_of_mem_primeFactors hpm) 3) _, hn0⟩
  -- the product formula, split along `n = 2 ^ a * (3 * m)`
  have hPm : P m = S := by
    rw [hS]
    unfold P
    apply prod_congr rfl
    intro p _
    ring
  have hcopA : Nat.Coprime (2 ^ a) (3 * m) := by
    apply Nat.Coprime.pow_left
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro h
    exact hcodd (hm' ▸ h)
  have hcopB : Nat.Coprime 3 m := hcop3.symm
  have hprod : P (2 ^ a) * (4 * S) = 2 * (2 ^ a * (3 * m)) := by
    have := prod_eq_two_mul hn
    change P n = 2 * n at this
    rw [hneq, P_mul hcopA, P_mul hcopB, P_three, hPm] at this
    exact this
  have hS0 : S ≠ 0 := by
    rw [hS]
    exact prod_ne_zero_iff.mpr (fun p _ => by positivity)
  rcases Nat.eq_zero_or_pos a with ha0 | hapos
  · exfalso
    rw [ha0, pow_zero, P_one] at hprod
    have hmo : m % 2 = 1 := by omega
    omega
  rw [P_two_pow hapos.ne'] at hprod
  -- the 2-adic part of `S`
  set s := padicValNat 2 S with hs
  have hts : 2 ^ s ∣ S := pow_padicValNat_dvd
  obtain ⟨S', hS'⟩ := hts
  have hS'0 : S' ≠ 0 := by
    rintro rfl
    exact hS0 (by simpa using hS')
  have hS'odd : ¬ 2 ∣ S' := by
    rintro ⟨d, rfl⟩
    have hdvd : 2 ^ (s + 1) ∣ S := ⟨d, by rw [hS', pow_succ]; ring⟩
    exact pow_succ_padicValNat_not_dvd hS0 hdvd
  have hodd1 : ¬ 2 ∣ 1 + 2 ^ a := by
    intro h
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 hapos.ne'
    have := (Nat.dvd_add_right h2).mp (by rwa [Nat.add_comm] at h)
    omega
  have hodd3m : ¬ 2 ∣ 3 * m := fun h => hcodd (hm' ▸ h)
  have hval : padicValNat 2 ((1 + 2 ^ a) * (4 * S)) = padicValNat 2 (2 * (2 ^ a * (3 * m))) :=
    congrArg (padicValNat 2) hprod
  have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
  rw [padicValNat.mul (by positivity) (by positivity),
    padicValNat.mul (by norm_num) hS0, h4, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hodd1,
    padicValNat.mul (by norm_num) (by positivity), padicValNat.mul (by positivity) (by positivity),
    padicValNat.prime_pow, padicValNat.self (by norm_num),
    padicValNat.eq_zero_of_not_dvd hodd3m] at hval
  have has : a = s + 1 := by omega
  refine ⟨has, ?_⟩
  -- cancel `2 ^ a = 2 * 2 ^ s`
  have hdiv : S / 2 ^ s = S' := by
    rw [hS', Nat.mul_div_cancel_left _ (by positivity)]
  rw [hdiv]
  have ht : 0 < 2 ^ s := by positivity
  have hpow : 2 ^ a = 2 * 2 ^ s := by rw [has, pow_succ, mul_comm]
  rw [hpow, hS'] at hprod
  have hcancel : (4 * 2 ^ s) * ((1 + 2 * 2 ^ s) * S') = (4 * 2 ^ s) * (3 * m) := by
    calc (4 * 2 ^ s) * ((1 + 2 * 2 ^ s) * S') = (1 + 2 * 2 ^ s) * (4 * (2 ^ s * S')) := by ring
      _ = 2 * (2 * 2 ^ s * (3 * m)) := hprod
      _ = (4 * 2 ^ s) * (3 * m) := by ring
  have hkey := Nat.eq_of_mul_eq_mul_left (by positivity) hcancel
  rw [hS']
  nlinarith [hkey]

end DeskOneR39b

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H2_R1.H1 := by
  intro n hn h3 hc
  exact DeskOneR39b.core n hn h3 hc _ _ _ rfl rfl rfl
