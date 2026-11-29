import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1
import Mathlib

namespace D3R14

/- The next three lemmas are copied verbatim from the merged reduction
reductions/Erdos1052.erdos_1052.R2.H2.R8.lean (jakubkrcmar, built on ubuwaits),
renamed into this namespace. They evaluate the unitary divisor sum of 2^a*3^7*139^2. -/
/- The unitary divisor sum of the odd powerful core, evaluated from
its two prime-power factors. -/
theorem core_sum_eq :
    (∏ q ∈ (3^7*139^2 : ℕ).primeFactors, (1+q^(3^7*139^2 : ℕ).factorization q)) = ((1+3^7)*(1+139^2) : ℕ) := by
  have p3 : Nat.Prime 3 := by norm_num
  have p139 : Nat.Prime 139 := by norm_num
  have h3 : (3:ℕ)^7 ≠ 0 := by decide
  have h139 : (139:ℕ)^2 ≠ 0 := by decide
  have hs : (3^7*139^2 : ℕ).primeFactors = ({3,139} : Finset ℕ) := by
    rw [Nat.primeFactors_mul h3 h139, Nat.primeFactors_prime_pow (by decide) p3,
      Nat.primeFactors_prime_pow (by decide) p139, Finset.singleton_union]
  have hf : (3^7*139^2 : ℕ).factorization =
      Finsupp.single 3 7 + Finsupp.single 139 2 := by
    rw [Nat.factorization_mul h3 h139,p3.factorization_pow,p139.factorization_pow]
  rw [hs, Finset.prod_pair (by decide : (3:ℕ)≠139)]
  simp only [hf, Finsupp.add_apply, Finsupp.single_apply, if_true,
    if_neg (by decide : (3:ℕ) ≠ 139), if_neg (by decide : (139:ℕ) ≠ 3), add_zero,zero_add]

-- Core-factor split from @ubuwaits (R2.H2.R3), as used in the fixed-core work.
theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) = (2^a+1)*(∏ p ∈ c.primeFactors, (1+p^c.factorization p)) := by
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬2 ∣ c := by obtain ⟨i,hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2^a*c).factorization p =
      (if 2=p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0,Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert h2,hfac]
  simp only [if_true,h2val,add_zero,Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

theorem balance_of_test {a : ℕ} {S : Finset ℕ}
    (ha : 0 < a)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*(3^7*139^2 : ℕ))
    (E : (∏ q ∈ (2^a*(3^7*139^2 : ℕ)).primeFactors,
        (1+q^(2^a*(3^7*139^2 : ℕ)).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*(3^7*139^2 : ℕ)))*(∏ p ∈ S,p)) :
    (∀ p ∈ S, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ S, p ∉ ({3,139} : Finset ℕ)) ∧
    (2^a+1)*((1+3^7)*(1+139^2) : ℕ)*(∏ p ∈ S, (p+1)) = 2^(a+1)*(3^7*139^2 : ℕ)*(∏ p ∈ S,p) := by
  have h2 : 2 ∣ 2^a*(3^7*139^2 : ℕ) := (dvd_pow_self 2 ha.ne').mul_right _
  have hps : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p h =>
    ⟨(hp p h).1, fun he => (hp p h).2 (he.symm ▸ h2)⟩
  have hout : ∀ p ∈ S, p ∉ ({3,139} : Finset ℕ) := by
    intro p hm hx
    have hd : p ∣ (3^7*139^2 : ℕ) := by
      rcases Finset.mem_insert.mp hx with rfl|hh
      · decide
      · rw [Finset.mem_singleton.mp hh]
        decide
    exact (hp p hm).2 (hd.mul_left _)
  rw [sigma_power_two_times (c:=(3^7*139^2 : ℕ)) ha (Nat.odd_iff.mpr (by decide)) (by decide),
    core_sum_eq] at E
  have eprod : (∏ p ∈ S, (1+p)) = ∏ p ∈ S, (p+1) :=
    Finset.prod_congr rfl (fun p _ => Nat.add_comm 1 p)
  rw [eprod] at E
  refine ⟨hps, hout, ?_⟩
  calc
    _ = (2*(2^a*(3^7*139^2 : ℕ)))*(∏ p ∈ S,p) := E
    _ = _ := by rw [pow_succ (2:ℕ) a]; ac_rfl


/- Abundance bound: at most seven numbers, each at least 5 and prime to 6, have
prod (1+1/p) at most the value on the seven smallest ones 5,7,11,13,17,19,23. -/
theorem prod_le_seven (T : Finset ℕ) (hT : T.card ≤ 7)
    (h : ∀ p ∈ T, 5 ≤ p ∧ p % 2 = 1 ∧ p % 3 ≠ 0) :
    ∏ p ∈ T, ((1 + p : ℚ) / p) ≤ 1990656 / 1062347 := by
  set L : Finset ℕ := {5,7,11,13,17,19,23} with hL
  set f : ℕ → ℚ := fun p => (1 + p : ℚ) / p with hf
  have hpos : ∀ p : ℕ, 0 ≤ f p := fun p => by simp only [hf]; positivity
  have hY : ∀ p ∈ T.filter (fun p => p ∉ L), f p ≤ 26/25 := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpT, hpL⟩ := hp
    have h25 : 25 ≤ p := by
      obtain ⟨h5, h2, h3⟩ := h p hpT
      simp only [hL, Finset.mem_insert, Finset.mem_singleton, not_or] at hpL
      omega
    have h25q : (25:ℚ) ≤ p := by exact_mod_cast h25
    simp only [hf]
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hLge : ∀ p ∈ L, (26/25 : ℚ) ≤ f p := by
    intro p hp
    simp only [hL, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [hf]
  have hXL : T.filter (fun p => p ∈ L) ⊆ L := fun p hp => (Finset.mem_filter.mp hp).2
  have hcard : (T.filter (fun p => p ∉ L)).card ≤ (L \ T.filter (fun p => p ∈ L)).card := by
    rw [Finset.card_sdiff_of_subset hXL]
    have h1 := Finset.card_filter_add_card_filter_not (s := T) (fun p => p ∈ L)
    have hL7 : L.card = 7 := by rw [hL]; rfl
    omega
  have hval : ∏ p ∈ L, f p = 1990656 / 1062347 := by
    rw [hL, hf]; norm_num
  rw [← hval]
  calc ∏ p ∈ T, f p
      = (∏ p ∈ T.filter (fun p => p ∈ L), f p) * ∏ p ∈ T.filter (fun p => p ∉ L), f p :=
        (Finset.prod_filter_mul_prod_filter_not T (fun p => p ∈ L) f).symm
    _ ≤ (∏ p ∈ T.filter (fun p => p ∈ L), f p) * (26/25 : ℚ) ^ (T.filter (fun p => p ∉ L)).card := by
        gcongr
        calc ∏ p ∈ T.filter (fun p => p ∉ L), f p
            ≤ ∏ p ∈ T.filter (fun p => p ∉ L), (26/25 : ℚ) :=
              Finset.prod_le_prod (fun i _ => hpos i) hY
          _ = _ := Finset.prod_const _
    _ ≤ (∏ p ∈ T.filter (fun p => p ∈ L), f p) * (26/25 : ℚ) ^ (L \ T.filter (fun p => p ∈ L)).card := by
        gcongr
        norm_num
    _ ≤ (∏ p ∈ T.filter (fun p => p ∈ L), f p) * ∏ p ∈ L \ T.filter (fun p => p ∈ L), f p := by
        gcongr
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod (fun _ _ => by norm_num)
          (fun i hi => hLge i (Finset.mem_sdiff.mp hi).1)
    _ = ∏ p ∈ L, f p := by rw [mul_comm]; exact Finset.prod_sdiff hXL

end D3R14

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1.H1 := by
  intro a S b u ha hS hp E
  obtain ⟨hp2, hp3, hbal⟩ := D3R14.balance_of_test (a := a) (S := S) (by omega) hp E
  have hpr : ∀ p ∈ S, p.Prime := fun p h => (hp2 p h).1
  -- the two large primes of the core sum must lie in S
  have notdvd : ∀ q : ℕ, q.Prime → ¬ q ∣ 2 → ¬ q ∣ (3^7*139^2 : ℕ) →
      ¬ q ∣ 2^(a+1)*(3^7*139^2 : ℕ) := by
    intro q hq h2 h3 hd
    rcases (Nat.Prime.dvd_mul hq).mp hd with h|h
    · exact h2 (hq.dvd_of_dvd_pow h)
    · exact h3 h
  have key : ∀ q : ℕ, q.Prime → q ∣ ((1+3^7)*(1+139^2) : ℕ) → ¬ q ∣ 2 →
      ¬ q ∣ (3^7*139^2 : ℕ) → q ∈ S := by
    intro q hq hqd h2 h3
    have h1 : q ∣ 2^(a+1)*(3^7*139^2 : ℕ)*(∏ p ∈ S,p) := by
      rw [← hbal]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hqd _) _
    rcases (Nat.Prime.dvd_mul hq).mp h1 with h|h
    · exact absurd h (notdvd q hq h2 h3)
    · obtain ⟨p, hpS, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h
      rwa [(Nat.prime_dvd_prime_iff_eq hq (hpr p hpS)).mp hqp]
  have h547 : 547 ∈ S := key 547 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9661 : 9661 ∈ S := key 9661 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9661' : 9661 ∈ S.erase 547 := Finset.mem_erase.mpr ⟨by norm_num, h9661⟩
  -- the remaining primes
  set T := (S.erase 547).erase 9661 with hTdef
  have hTc : T.card ≤ 7 := by
    rw [hTdef, Finset.card_erase_of_mem h9661', Finset.card_erase_of_mem h547]
    omega
  have hTp : ∀ p ∈ T, 5 ≤ p ∧ p % 2 = 1 ∧ p % 3 ≠ 0 := by
    intro p hpT
    have hpS : p ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hpT)
    have hpp := hpr p hpS
    have hn2 := (hp2 p hpS).2
    have hn3 : p ≠ 3 := fun e => hp3 p hpS (by rw [e]; simp)
    have hodd : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left hn2
    have h3 : p % 3 ≠ 0 := by
      intro h0
      have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      exact hn3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hpp).mp this).symm
    have := hpp.two_le
    refine ⟨?_, hodd, h3⟩
    omega
  have hTb := D3R14.prod_le_seven T hTc hTp
  -- pass to ℚ
  have hSpos : (0:ℚ) < ∏ p ∈ S, (p:ℚ) :=
    Finset.prod_pos fun p h => by exact_mod_cast (hpr p h).pos
  have hratio : ∏ p ∈ S, ((1 + p : ℚ) / p)
      = (548/547) * ((9662/9661) * ∏ p ∈ T, ((1 + p : ℚ) / p)) := by
    rw [hTdef, ← Finset.mul_prod_erase S _ h547, ← Finset.mul_prod_erase _ _ h9661']
    norm_num
  have hS1 : ∏ p ∈ S, ((1 + p : ℚ) / p) ≤ (548/547) * ((9662/9661) * (1990656 / 1062347)) := by
    rw [hratio]; gcongr
  rw [Finset.prod_div_distrib, div_le_iff₀ hSpos] at hS1
  have hq := congrArg (Nat.cast : ℕ → ℚ) hbal
  push_cast at hq
  have hx : (32:ℚ) ≤ 2^a := by
    calc (32:ℚ) = 2^5 := by norm_num
      _ ≤ 2^a := pow_le_pow_right₀ (by norm_num) ha
  have hA : ∏ p ∈ S, ((p:ℚ) + 1) = ∏ p ∈ S, (1 + (p:ℚ)) :=
    Finset.prod_congr rfl fun p _ => add_comm _ _
  rw [hA] at hq
  set A := ∏ p ∈ S, (1 + (p:ℚ))
  set B := ∏ p ∈ S, (p:ℚ)
  set x : ℚ := 2^a
  have hx1 : (2:ℚ)^(a+1) = 2 * x := by rw [pow_succ]; ring
  rw [hx1] at hq
  have h3 : (x+1) * 42276536 * A ≤ (x+1) * 42276536 *
      ((548/547) * ((9662/9661) * (1990656 / 1062347)) * B) :=
    mul_le_mul_of_nonneg_left hS1 (by positivity)
  rw [hq] at h3
  have h5 : (2 * x * 42255027) * B ≤ ((x+1) * 42276536 *
      ((548/547) * ((9662/9661) * (1990656 / 1062347)))) * B := by
    linarith
  have h4 := le_of_mul_le_mul_right h5 hSpos
  norm_num at h4
  linarith
