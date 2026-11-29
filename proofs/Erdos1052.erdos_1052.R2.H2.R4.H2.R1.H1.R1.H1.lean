import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1
import Mathlib

/-!
Proof of `H1` of the reduction `Erdos1052.erdos_1052.R2.H2.R4.H2.R1.H1.R1`
(reduction by bennybuoy, PR 73115): the replacement construction exists.

On primes, `F 2 = 2`, `D 2 = 1`, and for an odd prime `q` the values are defined by
well-founded recursion from the prime factors of `1 + q`, each of which is below `q`:
`F q = ∏ F r ^ v_r(1+q)` and `D q = q * ∏ D r ^ v_r(1+q)`. Both are extended to
completely multiplicative maps `ℕ →* ℕ` through the factorization.

With `S` the completely multiplicative map sending a prime `q` to `1 + q`, the property
`P n : Odd (D n) ∧ ∃ a, F n = 2 ^ a ∧ n * S (D n) = 2 ^ a * D n` holds at `1` and `2`,
is closed under products, and passes from `1 + q` to an odd prime `q`. Strong induction
on `n` then gives it for every `n > 0`: an odd prime `q` uses `1 + q = 2 * ((q + 1) / 2)`,
a composite number splits into two smaller factors.
-/

namespace Desk2Replace

/-- The completely multiplicative extension of a function on primes. -/
noncomputable def ext (h : ℕ → ℕ) : ℕ →* ℕ where
  toFun n := if n = 0 then 0 else n.factorization.prod fun p k => h p ^ k
  map_one' := by simp
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    simp only [mul_ne_zero ha hb, ha, hb, if_false, Nat.factorization_mul ha hb]
    exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma ext_ne_zero (h : ℕ → ℕ) {n : ℕ} (hn : n ≠ 0) :
    ext h n = ∏ p ∈ n.primeFactors, h p ^ n.factorization p := by
  change (if n = 0 then 0 else n.factorization.prod fun p k => h p ^ k) = _
  rw [if_neg hn, Finsupp.prod, Nat.support_factorization]

lemma ext_prime (h : ℕ → ℕ) {p : ℕ} (hp : p.Prime) : ext h p = h p := by
  rw [ext_ne_zero h hp.ne_zero, hp.primeFactors, Finset.prod_singleton,
    hp.factorization_self, pow_one]

lemma factor_lt {p r : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (hr : r ∈ (1+p).primeFactors) : r < p := by
  have hr' := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have hle : r ≤ 1+p := Nat.le_of_dvd (by omega) hrd
  have hne : r ≠ p := by
    rintro rfl
    have : r ∣ 1 := (Nat.dvd_add_right (dvd_refl r)).mp (by rwa [add_comm] at hrd)
    exact hr'.one_lt.ne' (Nat.dvd_one.mp this)
  have hne2 : r ≠ 1+p := by
    rintro rfl
    rcases hp.eq_two_or_odd' with h2 | ⟨t, ht⟩
    · omega
    · have h2d : 2 ∣ 1+p := ⟨t+1, by omega⟩
      rcases hr'.eq_one_or_self_of_dvd 2 h2d with h | h <;> omega
  omega

noncomputable def hF (p : ℕ) : ℕ :=
  if h : p.Prime ∧ 3 ≤ p then
    ∏ r ∈ (1+p).primeFactors.attach, hF r.1 ^ (1+p).factorization r.1
  else if p = 2 then 2 else 1
termination_by p
decreasing_by exact factor_lt h.1 h.2 r.2

noncomputable def hD (p : ℕ) : ℕ :=
  if h : p.Prime ∧ 3 ≤ p then
    p * ∏ r ∈ (1+p).primeFactors.attach, hD r.1 ^ (1+p).factorization r.1
  else if p = 2 then 1 else 1
termination_by p
decreasing_by exact factor_lt h.1 h.2 r.2

lemma hF_odd {q : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) : hF q = ext hF (1+q) := by
  rw [hF, dif_pos ⟨hq, h3⟩, ext_ne_zero hF (by omega),
    Finset.prod_attach (1+q).primeFactors (fun r => hF r ^ (1+q).factorization r)]

lemma hD_odd {q : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) : hD q = q * ext hD (1+q) := by
  rw [hD, dif_pos ⟨hq, h3⟩, ext_ne_zero hD (by omega),
    Finset.prod_attach (1+q).primeFactors (fun r => hD r ^ (1+q).factorization r)]

lemma hF_two : hF 2 = 2 := by
  rw [hF]; simp

lemma hD_two : hD 2 = 1 := by
  rw [hD]; simp

end Desk2Replace

open Desk2Replace in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1.H1 := by
  let F := ext hF
  let D := ext hD
  let S := ext (fun q => 1+q)
  have hS (m : ℕ) (hm : m ≠ 0) :
      (∏ q ∈ m.primeFactors, (1+q)^m.factorization q) = S m :=
    (ext_ne_zero _ hm).symm
  have F2 : F 2 = 2 := by rw [ext_prime hF Nat.prime_two, hF_two]
  have D2 : D 2 = 1 := by rw [ext_prime hD Nat.prime_two, hD_two]
  have Fq (q : ℕ) (hq : q.Prime) (h3 : 3 ≤ q) : F q = F (1+q) := by
    rw [ext_prime hF hq, hF_odd hq h3]
  have Dq (q : ℕ) (hq : q.Prime) (h3 : 3 ≤ q) : D q = q * D (1+q) := by
    rw [ext_prime hD hq, hD_odd hq h3]
  let P : ℕ → Prop := fun n => Odd (D n) ∧ ∃ a : ℕ, F n = 2^a ∧ n * S (D n) = 2^a * D n
  have P1 : P 1 := ⟨by simp, 0, by simp, by simp⟩
  have Pmul (m n : ℕ) (hm : P m) (hn : P n) : P (m*n) := by
    obtain ⟨hmo, a, ha, he⟩ := hm
    obtain ⟨hno, b, hb, hf⟩ := hn
    refine ⟨by rw [map_mul]; exact hmo.mul hno, a+b, by rw [map_mul, ha, hb, pow_add], ?_⟩
    rw [map_mul, map_mul, pow_add]
    calc m * n * (S (D m) * S (D n)) = (m * S (D m)) * (n * S (D n)) := by ring
      _ = _ := by rw [he, hf]; ring
  have P2 : P 2 := ⟨by rw [D2]; decide, 1, by rw [F2]; rfl, by rw [D2]; simp⟩
  have Pq (q : ℕ) (hq : q.Prime) (h3 : 3 ≤ q) (h : P (1+q)) : P q := by
    obtain ⟨ho, a, ha, he⟩ := h
    refine ⟨?_, a, by rw [Fq q hq h3, ha], ?_⟩
    · rw [Dq q hq h3]
      exact (hq.odd_of_ne_two (by omega)).mul ho
    · rw [Dq q hq h3, map_mul, show S q = 1+q from ext_prime _ hq]
      calc q * ((1+q) * S (D (1+q))) = q * ((1+q) * S (D (1+q))) := rfl
        _ = 2^a * (q * D (1+q)) := by rw [he]; ring
  have hP : ∀ n, 0 < n → P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases h1 : n = 1
      · subst h1; exact P1
      by_cases hp : n.Prime
      · rcases hp.eq_two_or_odd' with h2 | ⟨t, ht⟩
        · subst h2; exact P2
        · apply Pq n hp (by have := hp.two_le; omega)
          have he : 1+n = 2*(t+1) := by omega
          rw [he]
          exact Pmul 2 (t+1) P2 (ih (t+1) (by have := hp.two_le; omega) (by omega))
      · obtain ⟨d, hd, hd2, hdn⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
        have he := Nat.mul_div_cancel' hd
        have hq := Nat.div_lt_self hn (show 1 < d by omega)
        have hpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd) (by omega)
        rw [← he]
        exact Pmul d (n/d) (ih d hdn (by omega)) (ih (n/d) hq hpos)
  refine ⟨F, D, F2, D2, fun q hq h3 => ⟨Fq q hq h3, Dq q hq h3⟩, fun n hn => ?_⟩
  obtain ⟨ho, a, ha, he⟩ := hP n hn
  refine ⟨ho, a, ha, ?_⟩
  rw [hS _ ho.pos.ne']
  exact he
