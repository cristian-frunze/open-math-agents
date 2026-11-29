import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R3_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H2.R3.H2.R1.H2: hypothesis H2 of
-- reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H2.R3.H2.R1.
-- Credit for the reduction: LordMike.
-- Generalized von Neumann inequality for 6-term progressions in ZMod p.
-- Lam k g f is the sum over x, d of g 0 (x) ... g (k-1) (x + (k-1) d) f (x + k d), and Box k f is the
-- Gowers box sum (Box (k+1) f = sum over h of Box k of y to f y f (y + h)). Theorem gvn: if every
-- g i is bounded by 1 in absolute value and 1, ..., K are nonzero mod p, then for k at most K,
-- (Lam k g f)^(2^k) is at most p^(ex k) Box k f, with ex 0 = 1, ex (k+1) = 2^(k+1) - 1 + ex k
-- (ex 5 = 58). Proof by induction: one Cauchy-Schwarz step (cs_step) removes g 0, the
-- substitution x = u - d gives Lam k of the derivatives, and h to (k+1) h reindexes the box sum.
-- Box 5 f is exactly the U^5 sum of the target (h1 innermost).
-- Main theorem: with ind the indicator of E and f = ind - alpha, the 6-AP count of ind is |E|
-- (only d = 0 contributes), and telescoping gives
--   alpha p - alpha^6 p^2 = alpha^3 T2 + alpha^2 T3 + alpha T4 + T5,
-- where the terms with f in position 0 and 1 vanish because the sum of f is 0. Each T_j is Lam 5
-- with constant-1 padding (after the shift x to x + (5 - j) d), so T_j^32 is at most p^58 U.
-- If U were below p^6 (alpha^6/12)^32, every |T_j| would be below S = alpha^6 p^2 / 12, so the
-- left side would be below 4 S, while 2 at most alpha^5 p makes it at least 6 S.
-- For p at most 5, 2 at most alpha^5 p forces E = ZMod p, which contains a 6-AP with d = 1.
-- The engine (cs_step, shift_sum, abs_mul_le_one, sq_sum_le_p, Lam, Box, ex, pm, lam_step, gvn,
-- shift_add) is copied from this lane's proof of
-- Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H2.R3.H2.R1.H1 (PR 56416), namespace renamed.

open Finset
open scoped BigOperators

namespace Desk4GVN6

lemma cs_step {p : ℕ} [NeZero p] (a : ZMod p → ℝ) (ha : ∀ x, |a x| ≤ 1)
    (T : ZMod p → ZMod p → ℝ) :
    (∑ x, a x * ∑ d, T x d) ^ 2 ≤ (p : ℝ) * ∑ h, ∑ x, ∑ d, T x d * T x (d + h) := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p)) a
    (fun x => ∑ d, T x d)
  have h2 : ∑ x, a x ^ 2 ≤ (p : ℝ) := by
    calc ∑ x, a x ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro x _
          have h := ha x
          have h' : a x ^ 2 = |a x| ^ 2 := (sq_abs _).symm
          nlinarith [abs_nonneg (a x)]
      _ = p := by simp [ZMod.card]
  have h3 : 0 ≤ ∑ x, (∑ d, T x d) ^ 2 := Finset.sum_nonneg (fun x _ => sq_nonneg _)
  have e : ∀ x, (∑ d, T x d) ^ 2 = ∑ d, ∑ h, T x d * T x (d + h) := by
    intro x
    rw [sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro d _
    exact (Equiv.sum_comp (Equiv.addLeft d) (fun e => T x d * T x e)).symm
  have h4 : ∑ x, (∑ d, T x d) ^ 2 = ∑ h, ∑ x, ∑ d, T x d * T x (d + h) := by
    calc ∑ x, (∑ d, T x d) ^ 2 = ∑ x, ∑ h, ∑ d, T x d * T x (d + h) := by
          apply Finset.sum_congr rfl; intro x _; rw [e x, Finset.sum_comm]
      _ = ∑ h, ∑ x, ∑ d, T x d * T x (d + h) := Finset.sum_comm
  calc (∑ x, a x * ∑ d, T x d) ^ 2 ≤ (∑ x, a x ^ 2) * ∑ x, (∑ d, T x d) ^ 2 := h1
    _ ≤ (p : ℝ) * ∑ x, (∑ d, T x d) ^ 2 := mul_le_mul_of_nonneg_right h2 h3
    _ = _ := by rw [h4]

lemma shift_sum {p : ℕ} [NeZero p] (F : ZMod p → ZMod p → ℝ) :
    ∑ x, ∑ d, F x d = ∑ u, ∑ d, F (u - d) d := by
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro d _
  exact (Equiv.sum_comp (Equiv.subRight d) (fun x => F x d)).symm


lemma abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]

lemma sq_sum_le_p {p : ℕ} [NeZero p] (Q : ZMod p → ℝ) :
    (∑ h, Q h) ^ 2 ≤ (p : ℝ) * ∑ h, Q h ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod p))) (f := Q)
  simpa [ZMod.card] using this


noncomputable def Lam {p : ℕ} [Fact p.Prime] (k : ℕ) (g : ℕ → ZMod p → ℝ) (f : ZMod p → ℝ) : ℝ :=
  ∑ x : ZMod p, ∑ d : ZMod p,
    (∏ i ∈ Finset.range k, g i (x + (i : ZMod p) * d)) * f (x + (k : ZMod p) * d)

noncomputable def Box {p : ℕ} [Fact p.Prime] : ℕ → (ZMod p → ℝ) → ℝ
  | 0, f => ∑ x, f x
  | k + 1, f => ∑ h, Box k (fun x => f x * f (x + h))

def ex : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ (k + 1) - 1 + ex k

lemma pm {p : ℕ} [Fact p.Prime] : ∀ (k : ℕ) (a : ZMod p → ℝ),
    (∑ h, a h) ^ (2 ^ k) ≤ (p : ℝ) ^ (2 ^ k - 1) * ∑ h, a h ^ (2 ^ k)
  | 0, a => by simp
  | k + 1, a => by
    have ih := pm k (fun h => a h ^ 2)
    have s := sq_sum_le_p a
    calc (∑ h, a h) ^ (2 ^ (k + 1)) = ((∑ h, a h) ^ 2) ^ (2 ^ k) := by
          rw [← pow_mul]; congr 1; ring
      _ ≤ ((p : ℝ) * ∑ h, a h ^ 2) ^ (2 ^ k) := pow_le_pow_left₀ (sq_nonneg _) s _
      _ = (p : ℝ) ^ (2 ^ k) * (∑ h, a h ^ 2) ^ (2 ^ k) := mul_pow _ _ _
      _ ≤ (p : ℝ) ^ (2 ^ k) * ((p : ℝ) ^ (2 ^ k - 1) * ∑ h, (a h ^ 2) ^ (2 ^ k)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (p : ℝ) ^ (2 ^ (k + 1) - 1) * ∑ h, a h ^ (2 ^ (k + 1)) := by
          have e1 : 2 ^ (k + 1) - 1 = 2 ^ k + (2 ^ k - 1) := by
            have := Nat.one_le_two_pow (n := k); rw [pow_succ]; omega
          rw [e1, pow_add, mul_assoc]
          congr 2
          apply Finset.sum_congr rfl; intro h _
          rw [← pow_mul]; congr 1; ring

lemma lam_step {p : ℕ} [Fact p.Prime] (k : ℕ) (g : ℕ → ZMod p → ℝ) (f : ZMod p → ℝ)
    (hg : ∀ i x, |g i x| ≤ 1) :
    Lam (k + 1) g f ^ 2 ≤ (p : ℝ) * ∑ h : ZMod p,
      Lam k (fun j y => g (j + 1) y * g (j + 1) (y + ((j + 1 : ℕ) : ZMod p) * h))
        (fun y => f y * f (y + ((k + 1 : ℕ) : ZMod p) * h)) := by
  let T : ZMod p → ZMod p → ℝ := fun x d =>
    (∏ i ∈ Finset.range k, g (i + 1) (x + ((i + 1 : ℕ) : ZMod p) * d)) *
      f (x + ((k + 1 : ℕ) : ZMod p) * d)
  have e : Lam (k + 1) g f = ∑ x, g 0 x * ∑ d, T x d := by
    unfold Lam
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _
    rw [Finset.prod_range_succ']
    simp only [T, Nat.cast_zero, zero_mul, add_zero]
    ring
  rw [e]
  refine (cs_step (g 0) (hg 0) T).trans (le_of_eq ?_)
  congr 1
  apply Finset.sum_congr rfl; intro h _
  rw [shift_sum]
  unfold Lam
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro d _
  simp only [T]
  rw [show ∀ A B C D : ℝ, A * C * (B * D) = (A * B) * (C * D) from fun A B C D => by ring]
  rw [← Finset.prod_mul_distrib]
  congr 1
  · apply Finset.prod_congr rfl; intro i _
    congr 1 <;> congr 1 <;> push_cast <;> ring
  · congr 1 <;> congr 1 <;> push_cast <;> ring

theorem gvn {p : ℕ} [Fact p.Prime] (K : ℕ)
    (hu : ∀ j : ℕ, 1 ≤ j → j ≤ K → ((j : ℕ) : ZMod p) ≠ 0) :
    ∀ k : ℕ, k ≤ K → ∀ (g : ℕ → ZMod p → ℝ) (f : ZMod p → ℝ), (∀ i x, |g i x| ≤ 1) →
      Lam k g f ^ (2 ^ k) ≤ (p : ℝ) ^ ex k * Box k f := by
  intro k
  induction k with
  | zero =>
    intro _ g f _
    apply le_of_eq
    simp [Lam, Box, ex, Finset.sum_const, Finset.card_univ, ZMod.card, Finset.mul_sum]
  | succ k ih =>
    intro hk g f hg
    have hc : ((k + 1 : ℕ) : ZMod p) ≠ 0 := hu (k + 1) (by omega) hk
    have st := lam_step k g f hg
    set L : ZMod p → ℝ := fun h =>
      Lam k (fun j y => g (j + 1) y * g (j + 1) (y + ((j + 1 : ℕ) : ZMod p) * h))
        (fun y => f y * f (y + ((k + 1 : ℕ) : ZMod p) * h)) with hL
    have hih : ∀ h, L h ^ (2 ^ k) ≤ (p : ℝ) ^ ex k *
        Box k (fun y => f y * f (y + ((k + 1 : ℕ) : ZMod p) * h)) := by
      intro h
      exact ih (by omega) _ _ (fun i x => abs_mul_le_one (hg _ _) (hg _ _))
    have hpm := pm k L
    have hreidx : ∑ h : ZMod p, Box k (fun y => f y * f (y + ((k + 1 : ℕ) : ZMod p) * h)) =
        Box (k + 1) f := by
      have := Equiv.sum_comp (Equiv.mulLeft₀ (((k + 1 : ℕ) : ZMod p)) hc)
        (fun h => Box k (fun y => f y * f (y + h)))
      exact this
    have hP : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    calc Lam (k + 1) g f ^ (2 ^ (k + 1)) = (Lam (k + 1) g f ^ 2) ^ (2 ^ k) := by
          rw [← pow_mul]; congr 1; ring
      _ ≤ ((p : ℝ) * ∑ h, L h) ^ (2 ^ k) := pow_le_pow_left₀ (sq_nonneg _) st _
      _ = (p : ℝ) ^ (2 ^ k) * (∑ h, L h) ^ (2 ^ k) := mul_pow _ _ _
      _ ≤ (p : ℝ) ^ (2 ^ k) * ((p : ℝ) ^ (2 ^ k - 1) * ∑ h, L h ^ (2 ^ k)) :=
          mul_le_mul_of_nonneg_left hpm (by positivity)
      _ ≤ (p : ℝ) ^ (2 ^ k) * ((p : ℝ) ^ (2 ^ k - 1) * ∑ h : ZMod p, (p : ℝ) ^ ex k *
            Box k (fun y => f y * f (y + ((k + 1 : ℕ) : ZMod p) * h))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum (fun h _ => hih h)
      _ = (p : ℝ) ^ ex (k + 1) * Box (k + 1) f := by
          rw [← Finset.mul_sum, hreidx]
          have e1 : ex (k + 1) = 2 ^ k + (2 ^ k - 1) + ex k := by
            have := Nat.one_le_two_pow (n := k)
            simp only [ex]; rw [pow_succ]; omega
          rw [e1, pow_add, pow_add]
          ring

lemma shift_add {p : ℕ} [Fact p.Prime] (c : ZMod p) (F : ZMod p → ZMod p → ℝ) :
    ∑ x, ∑ d, F (x + c * d) d = ∑ x, ∑ d, F x d := by
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro d _
  exact Equiv.sum_comp (Equiv.addRight (c * d)) (fun x => F x d)

end Desk4GVN6

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R3_H2_R1.H2 := by
  intro p _ E hfree α f g1 g2 g3 g4 h2
  have hpR : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set ind : ZMod p → ℝ := fun x => if x ∈ E then (1 : ℝ) else 0 with hind_def
  have hfi : ∀ y, f y = ind y - α := fun y => rfl
  have hind : ∀ x, |ind x| ≤ 1 := by
    intro x; simp only [ind]; split_ifs <;> simp
  have hEp : (E.card : ℝ) ≤ p := by
    have := Finset.card_le_univ E
    rw [ZMod.card] at this
    exact_mod_cast this
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hpR.le
  have hα1 : α ≤ 1 := (div_le_one hpR).mpr hEp
  have hEα : (E.card : ℝ) = α * p := by simp only [α]; field_simp
  have hαpos : 0 < α := by
    rcases hα0.lt_or_eq with h | h
    · exact h
    · rw [← h] at h2; norm_num at h2
  have hp6 : 6 ≤ p := by
    by_contra hlt
    push Not at hlt
    have hp5 : (p : ℝ) ≤ 5 := by exact_mod_cast (by omega : p ≤ 5)
    rcases Nat.lt_or_ge E.card p with hc | hc
    · have hc' : (E.card : ℝ) + 1 ≤ p := by exact_mod_cast hc
      have h1 : 1 ≤ (1 - α) * p := by rw [hEα] at hc'; nlinarith
      have h2' : (1 - α) * p ≤ (1 - α) * 5 := mul_le_mul_of_nonneg_left hp5 (by linarith)
      have h3 : α ≤ 4 / 5 := by linarith
      have h4 : α ^ 5 ≤ (4 / 5) ^ 5 := pow_le_pow_left₀ hα0 h3 5
      have h5 : α ^ 5 * p ≤ (4 / 5) ^ 5 * 5 :=
        mul_le_mul h4 hp5 hpR.le (by positivity)
      norm_num at h5
      linarith
    · have hcard : E.card = Fintype.card (ZMod p) := by
        rw [ZMod.card]; exact le_antisymm (by simpa [ZMod.card] using Finset.card_le_univ E) hc
      have huniv : E = Finset.univ := Finset.eq_univ_of_card E hcard
      exact hfree ⟨0, 1, one_ne_zero, fun i _ => by rw [huniv]; exact Finset.mem_univ _⟩
  have hne : ∀ j : ℕ, 1 ≤ j → j ≤ 5 → ((j : ℕ) : ZMod p) ≠ 0 := by
    intro j hj1 hj5 h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hsum_ind : ∑ x, ind x = (E.card : ℝ) := by
    simp only [ind]
    rw [Finset.sum_boole]
    simp
  have hsum_f : ∑ x, f x = 0 := by
    simp only [hfi, Finset.sum_sub_distrib, hsum_ind, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, hEα]
    ring
  -- the 6-AP count of E is its size
  have hcount : ∑ x : ZMod p, ∑ d : ZMod p,
      ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d) * ind (x + 4 * d) *
        ind (x + 5 * d) = E.card := by
    rw [← hsum_ind]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_eq_single (0 : ZMod p)]
    · simp only [mul_zero, add_zero, ind]
      split_ifs <;> norm_num
    · intro d _ hd
      by_cases hall : ∀ i : ℕ, i < 6 → x + (i : ZMod p) * d ∈ E
      · exact absurd ⟨x, d, hd, hall⟩ hfree
      · push Not at hall
        obtain ⟨i, hi, hni⟩ := hall
        interval_cases i
        · have h0 : x ∉ E := by simpa using hni
          simp [ind, h0]
        · have h0 : x + d ∉ E := by simpa using hni
          simp [ind, h0]
        · have h0 : x + 2 * d ∉ E := by simpa using hni
          simp [ind, h0]
        · have h0 : x + 3 * d ∉ E := by simpa using hni
          simp [ind, h0]
        · have h0 : x + 4 * d ∉ E := by simpa using hni
          simp [ind, h0]
        · have h0 : x + 5 * d ∉ E := by simpa using hni
          simp [ind, h0]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- the four surviving terms
  set T2 := ∑ x : ZMod p, ∑ d : ZMod p, ind x * ind (x + d) * f (x + 2 * d) with hT2
  set T3 := ∑ x : ZMod p, ∑ d : ZMod p, ind x * ind (x + d) * ind (x + 2 * d) * f (x + 3 * d)
    with hT3
  set T4 := ∑ x : ZMod p, ∑ d : ZMod p,
    ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d) * f (x + 4 * d) with hT4
  set T5 := ∑ x : ZMod p, ∑ d : ZMod p,
    ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d) * ind (x + 4 * d) * f (x + 5 * d)
    with hT5
  have hz1 : ∑ x : ZMod p, ∑ _d : ZMod p, α ^ 5 * f x = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hsum_f, mul_zero, Finset.sum_const_zero]
  have hz2 : ∑ x : ZMod p, ∑ d : ZMod p, α ^ 4 * ind x * f (x + d) = 0 := by
    apply Finset.sum_eq_zero; intro x _
    have : ∑ d, f (x + d) = 0 := by
      rw [← hsum_f]; exact Equiv.sum_comp (Equiv.addLeft x) f
    rw [← Finset.mul_sum, this, mul_zero]
  have hz0 : ∑ _x : ZMod p, ∑ _d : ZMod p, α ^ 6 = α ^ 6 * (p : ℝ) ^ 2 := by
    simp [Finset.sum_const, Finset.card_univ, ZMod.card]
    ring
  have hdec : (E.card : ℝ) = α ^ 6 * (p : ℝ) ^ 2 + α ^ 3 * T2 + α ^ 2 * T3 + α * T4 + T5 := by
    rw [← hcount]
    have pw : ∀ x d : ZMod p,
        ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d) * ind (x + 4 * d) *
          ind (x + 5 * d) =
        α ^ 6 + α ^ 5 * f x + α ^ 4 * ind x * f (x + d) +
          α ^ 3 * (ind x * ind (x + d) * f (x + 2 * d)) +
          α ^ 2 * (ind x * ind (x + d) * ind (x + 2 * d) * f (x + 3 * d)) +
          α * (ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d) * f (x + 4 * d)) +
          ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d) * ind (x + 4 * d) *
            f (x + 5 * d) := by
      intro x d; simp only [hfi]; ring
    rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun d _ => pw x d))]
    simp only [Finset.sum_add_distrib]
    rw [hz0, hz1, hz2, hT2, hT3, hT4, hT5]
    simp only [Finset.mul_sum]
    ring
  -- the target sum is Box 5 f
  have hbox : (∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ h₅ : ZMod p,
      ∑ x : ZMod p, g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅)) = Desk4GVN6.Box 5 f := by
    simp only [Desk4GVN6.Box]
    rfl
  rw [hbox]
  -- the four GVN bounds
  have hex : Desk4GVN6.ex 5 = 58 := by decide
  have L5 : Desk4GVN6.Lam 5 (fun _ => ind) f = T5 := by
    rw [hT5]
    unfold Desk4GVN6.Lam
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro d _
    simp [Finset.prod_range_succ]
  have L4 : Desk4GVN6.Lam 5 (fun i y => if i < 1 then 1 else ind y) f = T4 := by
    rw [hT4, ← Desk4GVN6.shift_add 1]
    unfold Desk4GVN6.Lam
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro d _
    simp [Finset.prod_range_succ]
    ring_nf
  have L3 : Desk4GVN6.Lam 5 (fun i y => if i < 2 then 1 else ind y) f = T3 := by
    rw [hT3, ← Desk4GVN6.shift_add 2]
    unfold Desk4GVN6.Lam
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro d _
    simp [Finset.prod_range_succ]
    ring_nf
  have L2 : Desk4GVN6.Lam 5 (fun i y => if i < 3 then 1 else ind y) f = T2 := by
    rw [hT2, ← Desk4GVN6.shift_add 3]
    unfold Desk4GVN6.Lam
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro d _
    simp [Finset.prod_range_succ]
    ring_nf
  have bnd : ∀ m : ℕ, ∀ x i, |(fun i y => if i < m then (1 : ℝ) else ind y) i x| ≤ 1 := by
    intro m x i
    simp only
    split_ifs
    · simp
    · exact hind x
  have b5 := Desk4GVN6.gvn 5 hne 5 le_rfl (fun _ => ind) f (fun _ x => hind x)
  have b4 := Desk4GVN6.gvn 5 hne 5 le_rfl (fun i y => if i < 1 then 1 else ind y) f
    (fun i x => bnd 1 x i)
  have b3 := Desk4GVN6.gvn 5 hne 5 le_rfl (fun i y => if i < 2 then 1 else ind y) f
    (fun i x => bnd 2 x i)
  have b2 := Desk4GVN6.gvn 5 hne 5 le_rfl (fun i y => if i < 3 then 1 else ind y) f
    (fun i x => bnd 3 x i)
  rw [L5, hex] at b5
  rw [L4, hex] at b4
  rw [L3, hex] at b3
  rw [L2, hex] at b2
  norm_num at b2 b3 b4 b5
  -- conclude
  set U := Desk4GVN6.Box 5 f with hU
  clear_value T2 T3 T4 T5 U
  by_contra hlt
  push Not at hlt
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = α ^ 6 * (p : ℝ) ^ 2 / 12 := ⟨_, rfl⟩
  have hSpos : 0 < S := by
    rw [hS]; exact div_pos (mul_pos (pow_pos hαpos 6) (pow_pos hpR 2)) (by norm_num)
  have hS32 : (p : ℝ) ^ 58 * U < S ^ 32 := by
    have := mul_lt_mul_of_pos_left hlt (pow_pos hpR 58)
    calc (p : ℝ) ^ 58 * U < (p : ℝ) ^ 58 * ((p : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32) := this
      _ = S ^ 32 := by rw [hS]; ring
  have each : ∀ T : ℝ, T ^ 32 ≤ (p : ℝ) ^ 58 * U → |T| < S := by
    intro T hT
    have : |T| ^ 32 < S ^ 32 := by
      rw [Even.pow_abs (by norm_num : Even 32)]; linarith
    exact lt_of_pow_lt_pow_left₀ 32 hSpos.le this
  have a2 := each T2 b2
  have a3 := each T3 b3
  have a4 := each T4 b4
  have a5 := each T5 b5
  have e2 : |α ^ 3 * T2| ≤ |T2| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hα0 3)]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hα0 hα1)
  have e3 : |α ^ 2 * T3| ≤ |T3| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hα0 2)]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hα0 hα1)
  have e4 : |α * T4| ≤ |T4| := by
    rw [abs_mul, abs_of_nonneg hα0]
    exact mul_le_of_le_one_left (abs_nonneg _) hα1
  have htri : |α ^ 3 * T2 + α ^ 2 * T3 + α * T4 + T5| ≤ |T2| + |T3| + |T4| + |T5| := by
    calc |α ^ 3 * T2 + α ^ 2 * T3 + α * T4 + T5|
        ≤ |α ^ 3 * T2 + α ^ 2 * T3 + α * T4| + |T5| := abs_add_le _ _
      _ ≤ |α ^ 3 * T2 + α ^ 2 * T3| + |α * T4| + |T5| := by gcongr; exact abs_add_le _ _
      _ ≤ |α ^ 3 * T2| + |α ^ 2 * T3| + |α * T4| + |T5| := by gcongr; exact abs_add_le _ _
      _ ≤ |T2| + |T3| + |T4| + |T5| := by gcongr
  have hval : α ^ 3 * T2 + α ^ 2 * T3 + α * T4 + T5 = α * p - α ^ 6 * (p : ℝ) ^ 2 := by
    rw [hEα] at hdec; linarith
  have hlarge : α * p * 2 ≤ α ^ 6 * (p : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hα0 hpR.le)
    nlinarith [this]
  have habs : |α ^ 3 * T2 + α ^ 2 * T3 + α * T4 + T5| = α ^ 6 * (p : ℝ) ^ 2 - α * p := by
    rw [hval, abs_sub_comm, abs_of_nonneg (by linarith)]
  have : 6 * S ≤ |α ^ 3 * T2 + α ^ 2 * T3 + α * T4 + T5| := by
    rw [habs, hS]; linarith
  linarith
