import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H2_R4
import Mathlib

/-!
# Pulling a progression-free set of `ZMod p` back along a progression (step `H1`)

Let `A ⊆ ZMod p`, `p` prime, have no progression `u, u + v, ..., u + (k - 1) v` with `v ≠ 0`, let `d ≠ 0` and
`M ≤ p`, and let `T = {j < M : a + j d ∈ A}`.

* `T` has no `k`-term progression `b + i e`, `e > 0`: its image `a + b d + i (e d)` would be a progression in
  `A` with step `e d ≠ 0`, because `0 < e < M ≤ p`.
* Hence `T + 1 ⊆ [1, M]` has none either, and `|T| = |T + 1| ≤ r k M`.

The lemma `apFree_iff` is taken from the merged proof of
`Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R1.H2.R3.H1` (credit: DPS0340).
-/

namespace E142Pull

open Erdos142

-- From the merged proof `proofs/Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R1.H2.R3.H1.lean`, written by DPS0340.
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

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

theorem h1_main : ∀ (p k M : ℕ), p.Prime → 5 ≤ k → 1 ≤ M → M ≤ p →
    ∀ (A : Finset (ZMod p)) (a d : ZMod p), d ≠ 0 →
    (¬ ∃ u v : ZMod p, v ≠ 0 ∧ ∀ i : ℕ, i < k → u + (i : ZMod p) * v ∈ A) →
    ((Finset.range M).filter (fun j : ℕ => a + (j : ZMod p) * d ∈ A)).card ≤ Erdos142.r k M ∧
    (¬ ∃ b e : ℕ, 0 < e ∧ ∀ i : ℕ, i < k →
      b + i * e ∈ (Finset.range M).filter (fun j : ℕ => a + (j : ZMod p) * d ∈ A)) := by
  intro p k M hp hk hM hMp A a d hd hA
  have hfact : Fact p.Prime := ⟨hp⟩
  have h2 : ¬ ∃ b e : ℕ, 0 < e ∧ ∀ i : ℕ, i < k →
      b + i * e ∈ (Finset.range M).filter (fun j : ℕ => a + (j : ZMod p) * d ∈ A) := by
    rintro ⟨b, e, he, h⟩
    apply hA
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp (h 1 (by omega))).1
    have hep : ¬ p ∣ e := by
      intro hdvd
      have hle := Nat.le_of_dvd he hdvd
      omega
    have he0 : (e : ZMod p) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
      exact hep
    refine ⟨a + (b : ZMod p) * d, (e : ZMod p) * d, mul_ne_zero he0 hd, fun i hi => ?_⟩
    have hi' : a + ((b + i * e : ℕ) : ZMod p) * d ∈ A := (Finset.mem_filter.mp (h i hi)).2
    have e1 : a + ((b + i * e : ℕ) : ZMod p) * d =
        a + (b : ZMod p) * d + (i : ZMod p) * ((e : ZMod p) * d) := by
      push_cast
      ring
    rw [← e1]
    exact hi'
  refine ⟨?_, h2⟩
  have hcard := Finset.card_image_of_injective
    ((Finset.range M).filter (fun j : ℕ => a + (j : ZMod p) * d ∈ A)) (add_left_injective 1)
  refine le_trans (le_of_eq hcard.symm) (card_le_r ?_ ?_)
  · intro x hx
    obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp hx
    have hjx' : j + 1 = x := hjx
    have hjM := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    rw [Finset.mem_Icc]
    omega
  · rw [apFree_iff (by omega)]
    rintro ⟨b, e, he, h⟩
    apply h2
    obtain ⟨j0, -, hj0⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (h 0 (by omega)))
    have hb : j0 + 1 = b + 0 * e := hj0
    refine ⟨b - 1, e, he, fun i hi => ?_⟩
    obtain ⟨j, hj, hje⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (h i hi))
    have hje' : j + 1 = b + i * e := hje
    have hij : b - 1 + i * e = j := by omega
    rw [hij]
    exact hj

end E142Pull

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H2_R4.H1 :=
  E142Pull.h1_main
