import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4
import Mathlib

/-!
# Monochromatic pairs of a colouring (step `H1`)

Let `f` colour `[1, N]` with colours below `q`, and let `P` be the set of pairs `(x, d) ∈ [1, N]²` with
`x + d ≤ N` and `f (x + d) = f x`. Then `N (N - q) ≤ 2 q |P|`, and some `d₀ ∈ [1, N]` has
`N - q ≤ 2 q |{x ∈ [1, N] : x + d₀ ≤ N, f (x + d₀) = f x}|` (truncated subtraction).

Proof. With `n_c` the size of the colour class `c`, Cauchy–Schwarz gives
`N² = (∑_{c < q} n_c)² ≤ q ∑_c n_c² = q |Q|`, where `Q` is the set of ordered monochromatic pairs (`quad`).
`Q` consists of the diagonal and, for every `(x, d) ∈ P`, of `(x, x + d)` and `(x + d, x)`, so
`|Q| ≤ N + 2 |P|` (`offdiag`). The second claim is the first one averaged over `d`.
-/

namespace E142Pigeon

open Finset

/-- The monochromatic pairs `(x, d)` with `x + d ≤ N`. -/
def pairs (N : ℕ) (f : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 N ×ˢ Icc 1 N).filter (fun p => p.1 + p.2 ≤ N ∧ f (p.1 + p.2) = f p.1)

/-- The ordered monochromatic pairs. -/
def mono (N : ℕ) (f : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 N ×ˢ Icc 1 N).filter (fun p => f p.1 = f p.2)

lemma quad (N q : ℕ) (f : ℕ → ℕ) (hf : ∀ x ∈ Icc 1 N, f x < q) :
    N ^ 2 ≤ q * (mono N f).card := by
  have hfib : (Icc 1 N).card = ∑ c ∈ range q, ((Icc 1 N).filter (fun x => f x = c)).card :=
    card_eq_sum_card_fiberwise (fun x hx => mem_range.mpr (hf x hx))
  have hcs : (∑ c ∈ range q, ((Icc 1 N).filter (fun x => f x = c)).card) ^ 2 ≤
      (range q).card * ∑ c ∈ range q, ((Icc 1 N).filter (fun x => f x = c)).card ^ 2 := by
    exact_mod_cast sq_sum_le_card_mul_sum_sq (s := range q)
      (f := fun c => ((Icc 1 N).filter (fun x => f x = c)).card)
  have hQ : (mono N f).card =
      ∑ c ∈ range q, ((Icc 1 N).filter (fun x => f x = c)).card ^ 2 := by
    have hmap : ∀ p ∈ mono N f, f p.1 ∈ range q := by
      intro p hp
      rw [mono, mem_filter, mem_product] at hp
      exact mem_range.mpr (hf p.1 hp.1.1)
    rw [card_eq_sum_card_fiberwise hmap]
    refine sum_congr rfl fun c _ => ?_
    have hset : (mono N f).filter (fun p => f p.1 = c) =
        (Icc 1 N).filter (fun x => f x = c) ×ˢ (Icc 1 N).filter (fun x => f x = c) := by
      ext ⟨x, y⟩
      simp only [mono, mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hc⟩
        exact ⟨⟨hx, hc⟩, hy, hxy ▸ hc⟩
      · rintro ⟨⟨hx, hxc⟩, hy, hyc⟩
        exact ⟨⟨⟨hx, hy⟩, hxc.trans hyc.symm⟩, hxc⟩
    rw [hset, card_product, sq]
  rw [card_range] at hcs
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hfib
  rw [hQ]
  calc N ^ 2 = (∑ c ∈ range q, ((Icc 1 N).filter (fun x => f x = c)).card) ^ 2 := by rw [← hfib]
    _ ≤ q * ∑ c ∈ range q, ((Icc 1 N).filter (fun x => f x = c)).card ^ 2 := hcs

lemma offdiag (N : ℕ) (f : ℕ → ℕ) : (mono N f).card ≤ N + 2 * (pairs N f).card := by
  have hsub : mono N f ⊆ ((Icc 1 N).image (fun x => (x, x)) ∪
      (pairs N f).image (fun p => (p.1, p.1 + p.2))) ∪
      (pairs N f).image (fun p => (p.1 + p.2, p.1)) := by
    rintro ⟨x, y⟩ hxy
    simp only [mono, mem_filter, mem_product, mem_Icc] at hxy
    obtain ⟨⟨⟨hx1, hxN⟩, hy1, hyN⟩, hf⟩ := hxy
    rcases Nat.lt_trichotomy x y with h | h | h
    · refine mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(x, y - x), ?_, ?_⟩))
      · simp only [pairs, mem_filter, mem_product, mem_Icc]
        have e : x + (y - x) = y := by omega
        rw [e]
        exact ⟨⟨⟨hx1, hxN⟩, by omega, by omega⟩, hyN, hf.symm⟩
      · have e : x + (y - x) = y := by omega
        simp only [e]
    · subst h
      exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨x, mem_Icc.mpr ⟨hx1, hxN⟩, rfl⟩))
    · refine mem_union_right _ (mem_image.mpr ⟨(y, x - y), ?_, ?_⟩)
      · simp only [pairs, mem_filter, mem_product, mem_Icc]
        have e : y + (x - y) = x := by omega
        rw [e]
        exact ⟨⟨⟨hy1, hyN⟩, by omega, by omega⟩, hxN, hf⟩
      · have e : y + (x - y) = x := by omega
        simp only [e]
  have h1 := card_le_card hsub
  have h2 := card_union_le ((Icc 1 N).image (fun x => (x, x)) ∪
      (pairs N f).image (fun p => (p.1, p.1 + p.2))) ((pairs N f).image (fun p => (p.1 + p.2, p.1)))
  have h3 := card_union_le ((Icc 1 N).image (fun x : ℕ => (x, x)))
      ((pairs N f).image (fun p => (p.1, p.1 + p.2)))
  have h4 : ((Icc 1 N).image (fun x : ℕ => (x, x))).card ≤ N := by
    refine le_trans card_image_le ?_
    simp
  have h5 : ((pairs N f).image (fun p : ℕ × ℕ => (p.1, p.1 + p.2))).card ≤ (pairs N f).card :=
    card_image_le
  have h6 : ((pairs N f).image (fun p : ℕ × ℕ => (p.1 + p.2, p.1))).card ≤ (pairs N f).card :=
    card_image_le
  omega

theorem h1_main : ∀ N q : ℕ, 1 ≤ N → 1 ≤ q → ∀ f : ℕ → ℕ,
    (∀ x ∈ Finset.Icc 1 N, f x < q) →
    N * (N - q) ≤
      2 * q *
        (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
          (fun p => p.1 + p.2 ≤ N ∧ f (p.1 + p.2) = f p.1)).card) ∧
    ∃ d₀ ∈ Finset.Icc 1 N,
      N - q ≤
        2 * q *
          (((Finset.Icc 1 N).filter
            (fun x => x + d₀ ≤ N ∧ f (x + d₀) = f x)).card) := by
  intro N q hN _ f hf
  have hfirst : N * (N - q) ≤ 2 * q * (pairs N f).card := by
    have h1 := quad N q f hf
    have h2 := Nat.mul_le_mul_left q (offdiag N f)
    have h3 : N * N ≤ N * q + 2 * q * (pairs N f).card := by
      calc N * N = N ^ 2 := (sq N).symm
        _ ≤ q * (mono N f).card := h1
        _ ≤ q * (N + 2 * (pairs N f).card) := h2
        _ = N * q + 2 * q * (pairs N f).card := by ring
    rw [Nat.mul_sub, Nat.sub_le_iff_le_add]
    linarith
  refine ⟨hfirst, ?_⟩
  have hsum : (pairs N f).card =
      ∑ d ∈ Icc 1 N, ((Icc 1 N).filter (fun x => x + d ≤ N ∧ f (x + d) = f x)).card := by
    rw [pairs, card_filter, sum_product_right]
    refine sum_congr rfl fun d _ => ?_
    rw [card_filter]
  obtain ⟨d₀, hd₀, hmax⟩ := (Icc 1 N).exists_max_image
    (fun d => ((Icc 1 N).filter (fun x => x + d ≤ N ∧ f (x + d) = f x)).card)
    ⟨1, mem_Icc.mpr ⟨le_refl 1, hN⟩⟩
  refine ⟨d₀, hd₀, ?_⟩
  have hle : (pairs N f).card ≤
      N * ((Icc 1 N).filter (fun x => x + d₀ ≤ N ∧ f (x + d₀) = f x)).card := by
    rw [hsum]
    calc ∑ d ∈ Icc 1 N, ((Icc 1 N).filter (fun x => x + d ≤ N ∧ f (x + d) = f x)).card
        ≤ ∑ _d ∈ Icc 1 N, ((Icc 1 N).filter (fun x => x + d₀ ≤ N ∧ f (x + d₀) = f x)).card :=
          sum_le_sum hmax
      _ = N * ((Icc 1 N).filter (fun x => x + d₀ ≤ N ∧ f (x + d₀) = f x)).card := by
          rw [sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  refine Nat.le_of_mul_le_mul_left ?_ hN
  calc N * (N - q) ≤ 2 * q * (pairs N f).card := hfirst
    _ ≤ 2 * q * (N * ((Icc 1 N).filter (fun x => x + d₀ ≤ N ∧ f (x + d₀) = f x)).card) :=
        Nat.mul_le_mul_left _ hle
    _ = N * (2 * q * ((Icc 1 N).filter (fun x => x + d₀ ≤ N ∧ f (x + d₀) = f x)).card) := by ring

end E142Pigeon

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4.H1 :=
  E142Pigeon.h1_main
