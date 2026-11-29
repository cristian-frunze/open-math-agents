import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R4
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R4.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R4
-- Credit for the reduction: yuka30240
-- For a fixed prime p, the n with v_p(C(2n,n)) < L have density 0.
-- 1. Kummer (Nat.factorization_choose'): a base-p digit d of n with p ≤ 2 d forces a carry one place up, so
--    cr p m n (the number of such big digits among the lowest m digits) is at most v_p(C(2n,n)).
-- 2. Weight 1 for a big digit and 2 for a small one: wt p m n * 2 ^ cr p m n = 2 ^ m, and the sum of wt p m n
--    over n < p ^ m is F ^ m with F = sum over d < p of the weights, F ≤ 2 p - 1 (the digit p - 1 is big).
--    Hence (count of n < p ^ m with cr p m n < L) * 2 ^ m ≤ 2 ^ L * (2 p - 1) ^ m.
-- 3. Bernoulli: K * a ^ m ≤ (a + 1) ^ m once m ≥ K a. With p ^ (m - 1) ≤ X < p ^ m this gives A * count ≤ X.

open Finset

namespace OMA.Erdos396R4H1

/-- Product over the lowest `m` base-`p` digits of `n` of `1` (big digit, `p ≤ 2 d`) or `2`. -/
def wt (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m + 1, n => (if p ≤ 2 * (n % p) then 1 else 2) * wt p m (n / p)

/-- Number of big digits (`p ≤ 2 d`) among the lowest `m` base-`p` digits of `n`. -/
def cr (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, n => (if p ≤ 2 * (n % p) then 1 else 0) + cr p m (n / p)

theorem wt_mul_pow (p m n : ℕ) : wt p m n * 2 ^ cr p m n = 2 ^ m := by
  induction m generalizing n with
  | zero => simp [wt, cr]
  | succ m ih =>
    have h := ih (n / p)
    simp only [wt, cr, pow_add]
    calc (if p ≤ 2 * (n % p) then 1 else 2) * wt p m (n / p) *
          (2 ^ (if p ≤ 2 * (n % p) then 1 else 0) * 2 ^ cr p m (n / p))
        = ((if p ≤ 2 * (n % p) then 1 else 2) * 2 ^ (if p ≤ 2 * (n % p) then 1 else 0)) *
          (wt p m (n / p) * 2 ^ cr p m (n / p)) := by ring
      _ = 2 ^ m * 2 ^ 1 := by rw [h]; split_ifs <;> ring

theorem sum_range_mul_eq (g : ℕ → ℕ) (a b : ℕ) :
    ∑ n ∈ range (a * b), g n = ∑ i ∈ range a, ∑ j ∈ range b, g (i * b + j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

theorem sum_wt (p : ℕ) (hp : 0 < p) (m : ℕ) :
    ∑ n ∈ range (p ^ m), wt p m n = (∑ d ∈ range p, (if p ≤ 2 * d then 1 else 2)) ^ m := by
  induction m with
  | zero => simp [wt]
  | succ m ih =>
    rw [show p ^ (m + 1) = p ^ m * p from pow_succ p m, sum_range_mul_eq, pow_succ _ m, ← ih,
      sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' : j < p := mem_range.mp hj
    have h1 : (i * p + j) % p = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj']
    have h2 : (i * p + j) / p = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hj', zero_add]
    simp only [wt, h1, h2]
    ring

theorem card_cr_lt (p : ℕ) (hp : 0 < p) (m L : ℕ) :
    ((range (p ^ m)).filter (fun n => cr p m n < L)).card * 2 ^ m ≤
      2 ^ L * (∑ d ∈ range p, (if p ≤ 2 * d then 1 else 2)) ^ m := by
  rw [← sum_wt p hp m, mul_sum, card_eq_sum_ones, sum_mul]
  calc ∑ n ∈ (range (p ^ m)).filter (fun n => cr p m n < L), 1 * 2 ^ m
      ≤ ∑ n ∈ (range (p ^ m)).filter (fun n => cr p m n < L), 2 ^ L * wt p m n := by
        apply sum_le_sum
        intro n hn
        have hc := (mem_filter.mp hn).2
        rw [one_mul, ← wt_mul_pow p m n, mul_comm]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hc.le)
    _ ≤ ∑ n ∈ range (p ^ m), 2 ^ L * wt p m n :=
        sum_le_sum_of_subset (filter_subset _ _)

theorem F_le (p : ℕ) (hp : 2 ≤ p) :
    (∑ d ∈ range p, (if p ≤ 2 * d then 1 else 2)) + 1 ≤ 2 * p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [sum_range_succ]
  have h1 : (∑ d ∈ range q, (if q + 1 ≤ 2 * d then 1 else 2)) ≤ ∑ d ∈ range q, 2 :=
    sum_le_sum (fun d _ => by split_ifs <;> norm_num)
  simp only [sum_const, card_range, smul_eq_mul] at h1
  have h2 : (if q + 1 ≤ 2 * q then 1 else 2) = 1 := if_pos (by omega)
  omega

theorem bern (a m : ℕ) : a ^ m * (a + m) ≤ a * (a + 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc a ^ (m + 1) * (a + (m + 1)) = a ^ m * (a * (a + m + 1)) := by ring
      _ ≤ a ^ m * ((a + 1) * (a + m)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = (a + 1) * (a ^ m * (a + m)) := by ring
      _ ≤ (a + 1) * (a * (a + 1) ^ m) := Nat.mul_le_mul_left _ ih
      _ = a * (a + 1) ^ (m + 1) := by ring

theorem exp_gap (K a : ℕ) (ha : 0 < a) : ∀ m ≥ K * a, K * a ^ m ≤ (a + 1) ^ m := by
  intro m hm
  have h := bern a m
  have h3 : a * (K * a ^ m) ≤ a * (a + 1) ^ m := by
    calc a * (K * a ^ m) = a ^ m * (K * a) := by ring
      _ ≤ a ^ m * (a + m) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := h
  exact Nat.le_of_mul_le_mul_left h3 ha

theorem fact_step (p n : ℕ) (hp : p.Prime) :
    (if p ≤ 2 * (n % p) then 1 else 0) + (Nat.centralBinom (n / p)).factorization p ≤
      (Nat.centralBinom n).factorization p := by
  have hp1 : 1 < p := hp.one_lt
  have hlt : Nat.log p (n + n) < Nat.log p (n + n) + 1 + 1 := by omega
  have hlt' : Nat.log p (n / p + n / p) < Nat.log p (n + n) + 1 := by
    have h0 : n / p + n / p ≤ n + n := by have := Nat.div_le_self n p; omega
    have := Nat.log_mono_right (b := p) h0
    omega
  have e1 : (Nat.centralBinom n).factorization p =
      ((Ico 1 (Nat.log p (n + n) + 1 + 1)).filter
        (fun i => p ^ i ≤ n % p ^ i + n % p ^ i)).card := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact Nat.factorization_choose' hp hlt
  have e2 : (Nat.centralBinom (n / p)).factorization p =
      ((Ico 1 (Nat.log p (n + n) + 1)).filter
        (fun i => p ^ i ≤ n / p % p ^ i + n / p % p ^ i)).card := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact Nat.factorization_choose' hp hlt'
  rw [e1, e2]
  set b := Nat.log p (n + n) + 1 with hb
  set T := (Ico 1 b).filter (fun i => p ^ i ≤ n / p % p ^ i + n / p % p ^ i) with hT
  set S := (Ico 1 (b + 1)).filter (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) with hS
  have himg : T.map (addRightEmbedding 1) ⊆ S.filter (fun i => 2 ≤ i) := by
    intro i hi
    rw [mem_map] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    obtain ⟨hj1, hj2⟩ := mem_filter.mp hj
    rw [mem_Ico] at hj1
    simp only [addRightEmbedding_apply]
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
    have hmod : n % p ^ (j + 1) = n % p + p * (n / p % p ^ j) := by
      rw [pow_succ']
      exact Nat.mod_mul
    rw [hmod, pow_succ']
    calc p * p ^ j ≤ p * (n / p % p ^ j + n / p % p ^ j) := Nat.mul_le_mul_left p hj2
      _ = p * (n / p % p ^ j) + p * (n / p % p ^ j) := by ring
      _ ≤ n % p + p * (n / p % p ^ j) + (n % p + p * (n / p % p ^ j)) :=
        Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _)
  have hcard := card_filter_add_card_filter_not (s := S) (fun i => 2 ≤ i)
  have h1 : T.card ≤ (S.filter (fun i => 2 ≤ i)).card := by
    rw [← card_map (addRightEmbedding 1)]
    exact card_le_card himg
  split_ifs with hbig
  · have h2 : 1 ≤ (S.filter (fun i => ¬ 2 ≤ i)).card := by
      apply card_pos.mpr
      refine ⟨1, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨le_refl _, by omega⟩, ?_⟩, by omega⟩⟩
      simp only [pow_one]
      omega
    omega
  · omega

theorem cr_le (p : ℕ) (hp : p.Prime) (m n : ℕ) :
    cr p m n ≤ (Nat.centralBinom n).factorization p := by
  induction m generalizing n with
  | zero => simp [cr]
  | succ m ih =>
    simp only [cr]
    exact (Nat.add_le_add_left (ih (n / p)) _).trans (fact_step p n hp)

end OMA.Erdos396R4H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R4.H1 := by
  intro p hp L A
  have hp2 := hp.two_le
  have hp0 : 0 < p := hp.pos
  have hFle := OMA.Erdos396R4H1.F_le p hp2
  set F := ∑ d ∈ range p, (if p ≤ 2 * d then 1 else 2) with hF
  set K := A * p * 2 ^ L with hK
  set a := 2 * p - 1 with ha
  have ha0 : 0 < a := by omega
  have ha1 : a + 1 = 2 * p := by omega
  have hFa : F ≤ a := by omega
  refine ⟨p ^ (K * a), fun X hX => ?_⟩
  have hX0 : X ≠ 0 := by
    have := Nat.one_le_pow (K * a) p hp0
    omega
  set m := Nat.log p X + 1 with hm
  have hXlt : X < p ^ m := Nat.lt_pow_succ_log_self (by omega) X
  have hXge : p ^ (m - 1) ≤ X := by
    simp only [hm, Nat.add_sub_cancel]
    exact Nat.pow_log_le_self p hX0
  have hmM : K * a ≤ m := by
    have : K * a ≤ Nat.log p X := (Nat.le_log_iff_pow_le (by omega) hX0).mpr hX
    omega
  have hgap := OMA.Erdos396R4H1.exp_gap K a ha0 m hmM
  have hsub : (range X).filter (fun n => (Nat.centralBinom n).factorization p < L) ⊆
      (range (p ^ m)).filter (fun n => OMA.Erdos396R4H1.cr p m n < L) := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hn1).trans hXlt),
      lt_of_le_of_lt (OMA.Erdos396R4H1.cr_le p hp m n) hn2⟩
  have hc := OMA.Erdos396R4H1.card_cr_lt p hp0 m L
  have hcc := card_le_card hsub
  set c := ((range X).filter (fun n => (Nat.centralBinom n).factorization p < L)).card
  set c' := ((range (p ^ m)).filter (fun n => OMA.Erdos396R4H1.cr p m n < L)).card
  have hpm : p ^ m = p * p ^ (m - 1) := by
    rw [hm, Nat.add_sub_cancel, pow_succ']
  have key : (A * c) * (2 ^ m * p) ≤ X * (2 ^ m * p) := by
    calc (A * c) * (2 ^ m * p) = A * p * (c * 2 ^ m) := by ring
      _ ≤ A * p * (c' * 2 ^ m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcc)
      _ ≤ A * p * (2 ^ L * F ^ m) := Nat.mul_le_mul_left _ hc
      _ = K * F ^ m := by rw [hK]; ring
      _ ≤ K * a ^ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hFa m)
      _ ≤ (a + 1) ^ m := hgap
      _ = 2 ^ m * p * p ^ (m - 1) := by rw [ha1, mul_pow, hpm]; ring
      _ ≤ 2 ^ m * p * X := Nat.mul_le_mul_left _ hXge
      _ = X * (2 ^ m * p) := by ring
  exact Nat.le_of_mul_le_mul_right key (by positivity)
