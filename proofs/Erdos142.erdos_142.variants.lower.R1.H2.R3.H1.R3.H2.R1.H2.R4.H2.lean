import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R1_H2_R4
import Mathlib

/-!
# Few progressions of length `k - 1` force a small set (step `H2`)

If `S ⊆ [1, M]`, `k ≥ 3`, and twice the number of pairs `(x, d)`, `x ≤ M`, `d ∈ [1, M]`, whose progression
`x, x + d, ..., x + (k - 2) d` lies in `S` is at most `|S|`, then `|S| ≤ 2 r_{k-1}(M)`.

Proof. Remove from `S` the first term of each such progression. At most `|S| / 2` points go, and what is left has
no progression of length `k - 1`, so it has at most `r_{k-1}(M)` points.

The lemma `apFree_iff` is taken from the merged proof of
`Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R1.H2.R3.H1` (credit: DPS0340).
-/

namespace E142DelK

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

theorem h1_main : ∀ (k M : ℕ) (S : Finset ℕ), 3 ≤ k → S ⊆ Finset.Icc 1 M →
    2 * ((Finset.range (M + 1) ×ˢ Finset.Icc 1 M).filter
      (fun p => ∀ i : ℕ, i < k - 1 → p.1 + i * p.2 ∈ S)).card ≤ S.card →
    S.card ≤ 2 * Erdos142.r (k - 1) M := by
  intro k M S hk hS hT
  have hDcard : (((Finset.range (M + 1) ×ˢ Finset.Icc 1 M).filter
      (fun p => ∀ i : ℕ, i < k - 1 → p.1 + i * p.2 ∈ S)).image Prod.fst).card ≤
      ((Finset.range (M + 1) ×ˢ Finset.Icc 1 M).filter
      (fun p => ∀ i : ℕ, i < k - 1 → p.1 + i * p.2 ∈ S)).card :=
    Finset.card_image_le
  generalize hD : ((Finset.range (M + 1) ×ˢ Finset.Icc 1 M).filter
      (fun p => ∀ i : ℕ, i < k - 1 → p.1 + i * p.2 ∈ S)).image Prod.fst = D at hDcard
  have hfree : ((S \ D : Finset ℕ) : Set ℕ).IsAPOfLengthFree ((k - 1 : ℕ) : ℕ∞) := by
    rw [apFree_iff (by omega)]
    rintro ⟨a, d, hd, h⟩
    have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    simp only [zero_mul, add_zero, one_mul, Finset.mem_coe, Finset.mem_sdiff] at h0 h1
    have ha := Finset.mem_Icc.mp (hS h0.1)
    have ha1 := Finset.mem_Icc.mp (hS h1.1)
    apply h0.2
    rw [← hD]
    refine Finset.mem_image.mpr ⟨(a, d), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    refine ⟨⟨by omega, by omega, by omega⟩, fun i hi => ?_⟩
    exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp (h i hi))).1
  have h3 := card_le_r (Finset.sdiff_subset.trans hS) hfree
  have h4 := Finset.card_le_card_sdiff_add_card (s := S) (t := D)
  omega

end E142DelK

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R1_H2_R4.H2 :=
  E142DelK.h1_main
