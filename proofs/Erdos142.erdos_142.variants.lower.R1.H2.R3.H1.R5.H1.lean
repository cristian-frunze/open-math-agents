import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5
import Mathlib

/-!
# The base-`2n` digit box is progression-free (step `H1`)

Let `A ⊆ [1, n]` be `k`-AP-free with `|A| = r_k(n)` and `X = {1 + ∑ i < k, (x i - 1) (2n)^i : x ∈ A^k}`.
Digits `x i - 1 ≤ n - 1` add without carries in base `2n`, so a `k`-term progression in `X` is a progression
(possibly constant) in every digit; `A` has no nonconstant one, hence the first two terms agree and the
difference is `0`. So `X ⊆ [1, (2n)^k]` is `k`-AP-free with `r_k(n)^k` elements and each of its
`(2n)^(k-1)`-subsets lies in the free layer.

The two lemmas `apFree_iff` and `exists_maximizer` are taken from the merged proof of
`Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R1.H2.R3.H1` (credit: @DPS0340).
-/

namespace E142DigitBox

open Erdos142

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.mpr; simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

/-- Base-`B` digits are unique. -/
lemma digits_unique (B : ℕ) (hB : 0 < B) : ∀ (k : ℕ) (c c' : Fin k → ℕ),
    (∀ i, c i < B) → (∀ i, c' i < B) →
    ∑ i, c i * B ^ (i : ℕ) = ∑ i, c' i * B ^ (i : ℕ) → c = c' := by
  intro k
  induction k with
  | zero =>
    intro c c' _ _ _
    exact Subsingleton.elim _ _
  | succ k ih =>
    intro c c' hc hc' h
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    have e : ∀ c : Fin (k + 1) → ℕ, ∑ i : Fin k, c i.succ * B ^ ((i.succ : Fin (k + 1)) : ℕ) =
        B * ∑ i : Fin k, c i.succ * B ^ (i : ℕ) := by
      intro c
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.val_succ, pow_succ]
      ring
    rw [e c, e c'] at h
    simp only [Fin.val_zero, pow_zero, mul_one] at h
    have h0 : c 0 = c' 0 := by
      have h1 := congrArg (fun v => v % B) h
      simp only [Nat.add_mul_mod_self_left] at h1
      rwa [Nat.mod_eq_of_lt (hc 0), Nat.mod_eq_of_lt (hc' 0)] at h1
    have ht : ∑ i : Fin k, c i.succ * B ^ (i : ℕ) = ∑ i : Fin k, c' i.succ * B ^ (i : ℕ) := by
      rw [h0] at h
      exact Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel h)
    have h2 := ih (fun i => c i.succ) (fun i => c' i.succ) (fun i => hc _) (fun i => hc' _) ht
    funext i
    refine Fin.cases h0 (fun j => congrFun h2 j) i

lemma digit_sum_lt (B : ℕ) : ∀ (k : ℕ) (c : Fin k → ℕ), (∀ i, c i + 1 ≤ B) →
    ∑ i, c i * B ^ (i : ℕ) < B ^ k := by
  intro k
  induction k with
  | zero =>
    intro c _
    simp
  | succ k ih =>
    intro c hc
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun i => c i.castSucc) (fun i => hc _)
    have h2 : (c (Fin.last k) + 1) * B ^ k ≤ B * B ^ k :=
      Nat.mul_le_mul_right (B ^ k) (hc (Fin.last k))
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [pow_succ]
    linarith

/-- A sequence with vanishing second differences is an arithmetic progression (form without subtraction). -/
lemma ap_of_second_diff (k : ℕ) (y : ℕ → ℕ)
    (h : ∀ j, j + 2 < k → y j + y (j + 2) = 2 * y (j + 1)) :
    ∀ j, j < k → y j + j * y 0 = y 0 + j * y 1 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    match j, ih, hj with
    | 0, _, _ => simp
    | 1, _, _ => ring
    | (j + 2), ih, hj =>
      have h0 := ih j (by omega) (by omega)
      have h1 := ih (j + 1) (by omega) (by omega)
      have h2 := h j hj
      linarith

theorem h1_main (k n : ℕ) (hk : 4 ≤ k) (hn : 2 ≤ n)
    [DecidablePred fun S : Finset ℕ => (S : Set ℕ).IsAPOfLengthFree k] :
    ((r k n)^k).choose ((2*n)^(k-1)) ≤
      (((Finset.Icc 1 ((2*n)^k)).powersetCard ((2*n)^(k-1))).filter
        fun S : Finset ℕ => (S : Set ℕ).IsAPOfLengthFree k).card := by
  obtain ⟨A, hA, hAfree, hAr⟩ := exists_maximizer (k := k) (by omega) n
  have hAno := (apFree_iff (A := (A : Set ℕ)) (k := k) (by omega)).mp hAfree
  have hB : 0 < 2 * n := by omega
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin k → ℕ) → ℕ,
      ∀ x, φ x = 1 + ∑ i, (x i - 1) * (2 * n) ^ (i : ℕ) := ⟨_, fun _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Finset (Fin k → ℕ), P = Fintype.piFinset (fun _ : Fin k => A) :=
    ⟨_, rfl⟩
  have hmemP : ∀ x, x ∈ P ↔ ∀ i, x i ∈ A := by
    intro x
    rw [hP, Fintype.mem_piFinset]
  have hbd : ∀ x ∈ P, ∀ i, 1 ≤ x i ∧ x i ≤ n := by
    intro x hx i
    exact Finset.mem_Icc.mp (hA ((hmemP x).mp hx i))
  have hinj : ∀ x ∈ P, ∀ y ∈ P, φ x = φ y → x = y := by
    intro x hx y hy h
    rw [hφ, hφ] at h
    have h' := digits_unique (2 * n) hB k (fun i => x i - 1) (fun i => y i - 1)
      (fun i => by have b := hbd x hx i; omega) (fun i => by have b := hbd y hy i; omega)
      (Nat.add_left_cancel h)
    funext i
    have h1 : x i - 1 = y i - 1 := congrFun h' i
    have h2 := hbd x hx i
    have h3 := hbd y hy i
    omega
  obtain ⟨X, hX⟩ : ∃ X : Finset ℕ, X = P.image φ := ⟨_, rfl⟩
  have hXcard : X.card = (r k n) ^ k := by
    rw [hX, Finset.card_image_of_injOn
      (fun x hx y hy h => hinj x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) h), hP,
      Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hAr]
  have hXsub : X ⊆ Finset.Icc 1 ((2 * n) ^ k) := by
    intro v hv
    rw [hX] at hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    rw [Finset.mem_Icc, hφ]
    have h1 := digit_sum_lt (2 * n) k (fun i => x i - 1)
      (fun i => by have b := hbd x hx i; omega)
    constructor <;> omega
  have hXfree : (X : Set ℕ).IsAPOfLengthFree k := by
    rw [apFree_iff (by omega)]
    rintro ⟨a, d, hd, hterms⟩
    have hex : ∀ j : ℕ, j < k → ∃ x, x ∈ P ∧ φ x = a + j * d := by
      intro j hj
      have h := hterms j hj
      rw [hX] at h
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h)
      exact ⟨x, hx, hxe⟩
    choose! x hxP hxφ using hex
    have hdig : ∀ j, j + 2 < k → ∀ i, x j i + x (j + 2) i = 2 * x (j + 1) i := by
      intro j hj i
      have e0 := hxφ j (by omega)
      have e1 := hxφ (j + 1) (by omega)
      have e2 := hxφ (j + 2) (by omega)
      rw [hφ] at e0 e1 e2
      have hsum : ∑ i, ((x j i - 1) + (x (j + 2) i - 1)) * (2 * n) ^ (i : ℕ) =
          ∑ i, (2 * (x (j + 1) i - 1)) * (2 * n) ^ (i : ℕ) := by
        have l : ∑ i, ((x j i - 1) + (x (j + 2) i - 1)) * (2 * n) ^ (i : ℕ) =
            ∑ i, (x j i - 1) * (2 * n) ^ (i : ℕ) +
              ∑ i, (x (j + 2) i - 1) * (2 * n) ^ (i : ℕ) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
        have rr : ∑ i, (2 * (x (j + 1) i - 1)) * (2 * n) ^ (i : ℕ) =
            2 * ∑ i, (x (j + 1) i - 1) * (2 * n) ^ (i : ℕ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [l, rr]
        linarith
      have h' := digits_unique (2 * n) hB k
        (fun i => (x j i - 1) + (x (j + 2) i - 1)) (fun i => 2 * (x (j + 1) i - 1))
        (fun i => by
          have b0 := hbd _ (hxP j (by omega)) i
          have b2 := hbd _ (hxP (j + 2) (by omega)) i
          omega)
        (fun i => by
          have b1 := hbd _ (hxP (j + 1) (by omega)) i
          omega) hsum
      have h1 : (x j i - 1) + (x (j + 2) i - 1) = 2 * (x (j + 1) i - 1) := congrFun h' i
      have b0 := hbd _ (hxP j (by omega)) i
      have b1 := hbd _ (hxP (j + 1) (by omega)) i
      have b2 := hbd _ (hxP (j + 2) (by omega)) i
      omega
    have hconst : ∀ i, x 0 i = x 1 i := by
      intro i
      by_contra hne
      have hyA : ∀ j, j < k → x j i ∈ (A : Set ℕ) := fun j hj =>
        Finset.mem_coe.mpr ((hmemP _).mp (hxP j hj) i)
      have key : ∀ j, j < k → x j i + j * x 0 i = x 0 i + j * x 1 i :=
        ap_of_second_diff k (fun j => x j i) (fun j hj => hdig j hj i)
      apply hAno
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨e, he, he0⟩ : ∃ e, x 1 i = x 0 i + e ∧ 0 < e := ⟨x 1 i - x 0 i, by omega, by omega⟩
        refine ⟨x 0 i, e, he0, fun j hj => ?_⟩
        have h1 := key j hj
        rw [he] at h1
        have h2 : x 0 i + j * e = x j i := by linarith
        rw [h2]
        exact hyA j hj
      · obtain ⟨e, he, he0⟩ : ∃ e, x 0 i = x 1 i + e ∧ 0 < e := ⟨x 0 i - x 1 i, by omega, by omega⟩
        refine ⟨x (k - 1) i, e, he0, fun j hj => ?_⟩
        obtain ⟨t, ht⟩ : ∃ t, k - 1 = t + j := ⟨k - 1 - j, by omega⟩
        have h1 := key (t + j) (by omega)
        have h2 := key t (by omega)
        rw [he] at h1 h2
        have h3 : x (k - 1) i + j * e = x t i := by
          rw [ht]
          nlinarith
        rw [h3]
        exact hyA t (by omega)
    have hx01 : x 0 = x 1 := funext hconst
    have e0 := hxφ 0 (by omega)
    have e1 := hxφ 1 (by omega)
    rw [hx01] at e0
    rw [e0] at e1
    omega
  calc ((r k n) ^ k).choose ((2 * n) ^ (k - 1))
      = (X.powersetCard ((2 * n) ^ (k - 1))).card := by
        rw [Finset.card_powersetCard, hXcard]
    _ ≤ _ := by
        apply Finset.card_le_card
        intro S hS
        rw [Finset.mem_powersetCard] at hS
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨⟨hS.1.trans hXsub, hS.2⟩,
          fun t ht => hXfree t (ht.trans (Finset.coe_subset.mpr hS.1))⟩

open scoped Classical in
/-- The statement of `H1` exactly as the reduction elaborates it: there the layer is coerced to a
`Finset (Set ℕ)` (the image of the layer under the injective coercion) before it is filtered. -/
theorem h1_classical :
  let freeLayer (k n : ℕ) :=
    let layer := (Finset.Icc 1 ((2*n)^k)).powersetCard ((2*n)^(k-1))
    (layer.filter fun S => (S : Set ℕ).IsAPOfLengthFree k).card
  ∀ k n : ℕ, 4 ≤ k → 2 ≤ n →
    ((r k n)^k).choose ((2*n)^(k-1)) ≤ freeLayer k n := by
  intro freeLayer k n hk hn
  refine (h1_main k n hk hn).trans ?_
  apply Finset.card_le_card_of_injOn (fun S : Finset ℕ => (S : Set ℕ))
  · intro S hS
    have hS' := Finset.mem_filter.mp (Finset.mem_coe.mp hS)
    apply Finset.mem_coe.mpr
    apply Finset.mem_filter.mpr
    refine ⟨?_, hS'.2⟩
    simp only [Finset.bind_def, Finset.pure_def, Finset.mem_sup, Finset.mem_singleton]
    exact ⟨S, hS'.1, rfl⟩
  · exact fun a _ b _ h => Finset.coe_injective h

end E142DigitBox

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5.H1 :=
  E142DigitBox.h1_classical
