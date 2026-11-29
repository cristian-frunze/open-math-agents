import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R1_H2_R4
import Mathlib

/-!
# `r k N ≤ 3 r k M` for `N ≤ 3 M` (step `H1`)

`[1, 3 M]` is the union of three translates of `[1, M]`, a translate of a set without `k`-term progressions has
none either, and `r k` is monotone. So `r k N ≤ r k (3 M) ≤ 3 r k M`.

The lemmas `apFree_iff`, `exists_maximizer`, `card_le_r`, `r_mono`, `r_add_le` and `r_le_mul_of_le` below are taken
from the merged proof `proofs/Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R1.H2.R3.H1.lean`, written by DPS0340.
-/

namespace E142Sub3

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

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

lemma r_mono {k : ℕ} (hk : 1 < k) : Monotone (r k) := by
  intro M N hMN
  obtain ⟨S, hS, hf, hcard⟩ := exists_maximizer hk M
  rw [hcard]
  exact card_le_r (hS.trans (Finset.Icc_subset_Icc_right hMN)) hf

lemma r_add_le {k : ℕ} (hk : 1 < k) (M N : ℕ) :
    r k (M + N) ≤ r k M + r k N := by
  classical
  obtain ⟨S, hS, hf, hcard⟩ := exists_maximizer hk (M + N)
  let L := S.filter (· ≤ M)
  let R := S.filter (fun x => ¬ x ≤ M)
  let U := (Finset.Icc 1 N).filter (fun x => M + x ∈ S)
  have hL : L.card ≤ r k M := by
    apply card_le_r
    · intro x hx
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hxS)).1, hxM⟩
    · exact fun T hT hAP => hf T (hT.trans (Finset.filter_subset _ _)) hAP
  have hU : U.card ≤ r k N := by
    apply card_le_r (Finset.filter_subset _ _)
    rw [apFree_iff hk] at hf ⊢
    rintro ⟨a, d, hd, h⟩
    refine hf ⟨M + a, d, hd, fun i hi => ?_⟩
    have hm := (Finset.mem_filter.mp (h i hi)).2
    simpa [Nat.add_assoc] using hm
  have hRU : R.card ≤ U.card := by
    have hinj : Set.InjOn (fun x : ℕ => x - M) (R : Set ℕ) := by
      intro x hx y hy hxy
      dsimp at hxy
      have hxM : ¬ x ≤ M := (Finset.mem_filter.mp hx).2
      have hyM : ¬ y ≤ M := (Finset.mem_filter.mp hy).2
      omega
    rw [← Finset.card_image_of_injOn hinj]
    apply Finset.card_le_card
    intro z hz
    obtain ⟨x, hxR, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hxR
    have hxI := Finset.mem_Icc.mp (hS hxS)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    have hadd : M + (x - M) = x := by omega
    rwa [hadd]
  have hpart : S.card = L.card + R.card :=
    (Finset.card_filter_add_card_filter_not (· ≤ M)).symm
  omega

theorem r_le_mul_of_le {k q M N : ℕ} (hk : 2 ≤ k) (hN : N ≤ q * M) :
    r k N ≤ q * r k M := by
  have hk1 : 1 < k := by omega
  have hmul : ∀ m : ℕ, r k (m * M) ≤ m * r k M := by
    intro m
    induction m with
    | zero =>
      rw [Nat.zero_mul, Nat.zero_mul]
      obtain ⟨S, hS, -, hcard⟩ := exists_maximizer hk1 0
      have hemp : S = ∅ := by
        ext x
        simp only [Finset.notMem_empty, iff_false]
        intro hx
        have := Finset.mem_Icc.mp (hS hx)
        omega
      rw [hcard, hemp]
      rfl
    | succ m ih =>
      calc
        r k ((m + 1) * M) = r k (m * M + M) := by rw [Nat.succ_mul]
        _ ≤ r k (m * M) + r k M := r_add_le hk1 (m * M) M
        _ ≤ m * r k M + r k M := Nat.add_le_add_right ih _
        _ = (m + 1) * r k M := by rw [Nat.succ_mul]
  exact (r_mono hk1 hN).trans (hmul q)

theorem h1_main : ∀ (k N M : ℕ), 2 ≤ k → 1 ≤ M → N ≤ 3 * M →
    Erdos142.r k N ≤ 3 * Erdos142.r k M := by
  intro k N M hk _ hN
  exact r_le_mul_of_le hk hN

end E142Sub3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R1_H2_R4.H1 :=
  E142Sub3.h1_main
