import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1
import Mathlib

/-!
# Order-type pigeonhole and minimum-degree core pruning

Step `Erdos101.erdos_101.R2.H1.R2.H2.R2.H2.R2.H3.R1.H2`.

Given a family `A'` of four-point lines with `ρ |S|^2 ≤ |A'|`, each meeting the disjoint parts
`W0, W1, W2, W3` in exactly one point:

1. Order type. On every line `L` the `W0, W1, W2` points `x, y, z` satisfy `z = (1 - t) x + t y` for a
   unique `t` (since `x ≠ y`), and `t ≠ 0, 1` by disjointness. Classify `L` by `t < 0`, `0 < t < 1`,
   `1 < t`; by pigeonhole one class `A_s` has `|A_s| ≥ (ρ / 3) |S|^2`.
2. Pruning without recursion. With `c = (ρ / 6) |S|` and `P(B)` the points of `W0 ∪ W1 ∪ W2 ∪ W3`
   on some line of `B`, take `B ⊆ A_s` maximizing `|B| - c |P(B)|`. Deleting the lines through a point
   of degree `< c` would raise this value, so every point of `P(B)` has degree `≥ c`, and
   `|B| ≥ |A_s| - c |S| ≥ (ρ / 6) |S|^2`.
3. Part sizes. `W_i' = W_i ∩ P(B)`. Each line of `B` is the span of its `W_i'` point and its `W_j`
   point (`j ≠ i`), so `|B| ≤ |W_i'| |W_j| ≤ |W_i'| |S|`, which gives `|W_i'| ≥ (ρ / 6) |S|`.
-/

namespace D6R2H3R1H2

open EuclideanGeometry
open scoped Classical

/- The next two lemmas are copied from the merged proofs/Erdos101.erdos_101.R3.H1.lean
   (author SlipstreamAI): a line through two distinct points is the span of those points. -/

lemma affineSpan_pair_eq_of_mem {a b p q : ℝ²} (hpq : p ≠ q) (hab : a ≠ b)
    (ha : a ∈ affineSpan ℝ ({p, q} : Set ℝ²)) (hb : b ∈ affineSpan ℝ ({p, q} : Set ℝ²)) :
    affineSpan ℝ ({a, b} : Set ℝ²) = affineSpan ℝ ({p, q} : Set ℝ²) := by
  have hle : affineSpan ℝ ({a, b} : Set ℝ²) ≤ affineSpan ℝ ({p, q} : Set ℝ²) := by
    rw [affineSpan_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  have hdir_le : (affineSpan ℝ ({a, b} : Set ℝ²)).direction ≤
      (affineSpan ℝ ({p, q} : Set ℝ²)).direction :=
    AffineSubspace.direction_le hle
  have hfin1 : Module.finrank ℝ (affineSpan ℝ ({a, b} : Set ℝ²)).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hab)
  have hfin2 : Module.finrank ℝ (affineSpan ℝ ({p, q} : Set ℝ²)).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq)
  have hdir_eq : (affineSpan ℝ ({a, b} : Set ℝ²)).direction =
      (affineSpan ℝ ({p, q} : Set ℝ²)).direction :=
    Submodule.eq_of_le_of_finrank_eq hdir_le (hfin1.trans hfin2.symm)
  refine le_antisymm hle fun x hx => ?_
  have hmem : x -ᵥ a ∈ (affineSpan ℝ ({a, b} : Set ℝ²)).direction := by
    rw [hdir_eq]
    exact AffineSubspace.vsub_mem_direction hx ha
  simpa [vsub_vadd] using
    AffineSubspace.vadd_mem_of_mem_direction hmem
      (subset_affineSpan ℝ ({a, b} : Set ℝ²) (Set.mem_insert a {b}))

lemma determined_line_eq_of_two_mem {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ { affineSpan ℝ ({p, q} : Set ℝ²) | (p ∈ S) (q ∈ S) (_ : p ≠ q) })
    {a b : ℝ²} (hab : a ≠ b) (ha : a ∈ L) (hb : b ∈ L) :
    line[ℝ, a, b] = L := by
  rcases hL with ⟨p, _, q, _, hpq, rfl⟩
  exact affineSpan_pair_eq_of_mem hpq hab ha hb

/- New work for this step. -/

lemma eq_of_filter_card_one {W : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : (W.filter (fun p => p ∈ L)).card = 1) {a b : ℝ²}
    (ha : a ∈ W) (haL : a ∈ L) (hb : b ∈ W) (hbL : b ∈ L) : a = b :=
  Finset.card_le_one.mp h.le a (Finset.mem_filter.mpr ⟨ha, haL⟩) b
    (Finset.mem_filter.mpr ⟨hb, hbL⟩)

lemma ne_of_disj {U V : Finset ℝ²} (h : Disjoint U V) {a b : ℝ²} (ha : a ∈ U) (hb : b ∈ V) :
    a ≠ b := by
  rintro rfl
  exact Finset.disjoint_left.mp h ha hb

lemma param_unique {x y : ℝ²} (hxy : x ≠ y) {t t' : ℝ}
    (h : (1 - t) • x + t • y = (1 - t') • x + t' • y) : t = t' := by
  have h2 : (t - t') • (y - x) = 0 := by
    have e : (t - t') • (y - x) = ((1 - t) • x + t • y) - ((1 - t') • x + t' • y) := by
      simp only [sub_smul, smul_sub, one_smul]
      abel
    rw [e, h, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · linarith
  · exact absurd (sub_eq_zero.mp h3).symm hxy

/-- Lines whose `W0, W1, W2` points satisfy `z = (1 - t) x + t y` with `t < 0`. -/
def P0 (W0 W1 W2 : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) : Prop :=
  ∃ x ∈ W0, ∃ y ∈ W1, ∃ z ∈ W2, x ∈ L ∧ y ∈ L ∧ z ∈ L ∧
    ∃ t : ℝ, z = (1 - t) • x + t • y ∧ t < 0

/-- Lines whose `W0, W1, W2` points satisfy `z = (1 - t) x + t y` with `0 < t < 1`. -/
def P1 (W0 W1 W2 : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) : Prop :=
  ∃ x ∈ W0, ∃ y ∈ W1, ∃ z ∈ W2, x ∈ L ∧ y ∈ L ∧ z ∈ L ∧
    ∃ t : ℝ, z = (1 - t) • x + t • y ∧ 0 < t ∧ t < 1

/-- The order type of a line. -/
noncomputable def cls (W0 W1 W2 : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) : Fin 3 :=
  if P0 W0 W1 W2 L then 0 else if P1 W0 W1 W2 L then 1 else 2

lemma cls_spec {W0 W1 W2 : Finset ℝ²} (h01 : Disjoint W0 W1) (h02 : Disjoint W0 W2)
    (h12 : Disjoint W1 W2) {L : AffineSubspace ℝ ℝ²}
    (c0 : (W0.filter (fun p => p ∈ L)).card = 1)
    (c1 : (W1.filter (fun p => p ∈ L)).card = 1)
    (c2 : (W2.filter (fun p => p ∈ L)).card = 1)
    {x y z : ℝ²} (hx : x ∈ W0) (hy : y ∈ W1) (hz : z ∈ W2)
    (hxL : x ∈ L) (hyL : y ∈ L) (hzL : z ∈ L) {t : ℝ} (ht : z = (1 - t) • x + t • y) :
    (cls W0 W1 W2 L = 0 ∧ t < 0) ∨ (cls W0 W1 W2 L = 1 ∧ 0 < t ∧ t < 1) ∨
      (cls W0 W1 W2 L = 2 ∧ 1 < t) := by
  have hxy : x ≠ y := ne_of_disj h01 hx hy
  by_cases hP0 : P0 W0 W1 W2 L
  · obtain ⟨x0, hx0, y0, hy0, z0, hz0, hx0L, hy0L, hz0L, t0, ht0, ht0n⟩ := hP0
    have ex : x0 = x := eq_of_filter_card_one c0 hx0 hx0L hx hxL
    have ey : y0 = y := eq_of_filter_card_one c1 hy0 hy0L hy hyL
    have ez : z0 = z := eq_of_filter_card_one c2 hz0 hz0L hz hzL
    subst ex ey ez
    have : t = t0 := param_unique hxy (ht.symm.trans ht0)
    left
    refine ⟨?_, by linarith⟩
    have hP0' : P0 W0 W1 W2 L := ⟨x0, hx0, y0, hy0, z0, hz0, hx0L, hy0L, hz0L, t0, ht0, ht0n⟩
    simp only [cls, if_pos hP0']
  · by_cases hP1 : P1 W0 W1 W2 L
    · obtain ⟨x0, hx0, y0, hy0, z0, hz0, hx0L, hy0L, hz0L, t0, ht0, ht0a, ht0b⟩ := hP1
      have ex : x0 = x := eq_of_filter_card_one c0 hx0 hx0L hx hxL
      have ey : y0 = y := eq_of_filter_card_one c1 hy0 hy0L hy hyL
      have ez : z0 = z := eq_of_filter_card_one c2 hz0 hz0L hz hzL
      subst ex ey ez
      have : t = t0 := param_unique hxy (ht.symm.trans ht0)
      right; left
      refine ⟨?_, by linarith, by linarith⟩
      have hP1' : P1 W0 W1 W2 L := ⟨x0, hx0, y0, hy0, z0, hz0, hx0L, hy0L, hz0L, t0, ht0, ht0a, ht0b⟩
      simp only [cls, if_neg hP0, if_pos hP1']
    · right; right
      refine ⟨by simp only [cls, if_neg hP0, if_neg hP1], ?_⟩
      rcases lt_trichotomy t 0 with h | h | h
      · exact absurd ⟨x, hx, y, hy, z, hz, hxL, hyL, hzL, t, ht, h⟩ hP0
      · subst h
        simp at ht
        exact absurd ht (ne_of_disj h02 hx hz).symm
      · rcases lt_trichotomy t 1 with h' | h' | h'
        · exact absurd ⟨x, hx, y, hy, z, hz, hxL, hyL, hzL, t, ht, h, h'⟩ hP1
        · subst h'
          simp at ht
          exact absurd ht (ne_of_disj h12 hy hz).symm
        · exact h'

/-- Lines with one point in `U'` and one point in `V` (disjoint) number at most `|U'| |V|`. -/
lemma card_le_mul {S : Finset ℝ²} {U' V : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hUV : Disjoint U' V)
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (U'.filter (fun p => p ∈ L)).card = 1 ∧ (V.filter (fun p => p ∈ L)).card = 1) :
    B.card ≤ U'.card * V.card := by
  have hsub : B ⊆ (U' ×ˢ V).image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2]) := by
    intro L hL
    obtain ⟨hline, hu, hv⟩ := hB L hL
    obtain ⟨u, hu'⟩ := Finset.card_eq_one.mp hu
    obtain ⟨v, hv'⟩ := Finset.card_eq_one.mp hv
    have hu2 : u ∈ U'.filter (fun p => p ∈ L) := by rw [hu']; exact Finset.mem_singleton_self u
    have hv2 : v ∈ V.filter (fun p => p ∈ L) := by rw [hv']; exact Finset.mem_singleton_self v
    rw [Finset.mem_filter] at hu2 hv2
    rw [Finset.mem_image]
    exact ⟨(u, v), Finset.mem_product.mpr ⟨hu2.1, hv2.1⟩,
      determined_line_eq_of_two_mem hline.1 (ne_of_disj hUV hu2.1 hv2.1) hu2.2 hv2.2⟩
  calc B.card ≤ ((U' ×ˢ V).image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])).card :=
        Finset.card_le_card hsub
    _ ≤ (U' ×ˢ V).card := Finset.card_image_le
    _ = U'.card * V.card := Finset.card_product _ _

lemma filter_restrict {W : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ B) :
    (W.filter (fun p => ∃ M ∈ B, p ∈ M)).filter (fun p => p ∈ L) = W.filter (fun p => p ∈ L) := by
  rw [Finset.filter_filter]
  refine Finset.filter_congr fun p _ => ?_
  exact ⟨fun h => h.2, fun h => ⟨⟨L, hL, h⟩, h⟩⟩

lemma size_bound {ρ : ℝ} {S W' V : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hS : 1 ≤ S.card) (hV : V ⊆ S) (hB : (ρ / 6) * (S.card : ℝ) ^ 2 ≤ B.card)
    (hBc : B.card ≤ W'.card * V.card) : (ρ / 6) * S.card ≤ W'.card := by
  have hVc : (V.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hV
  have hS0 : (0 : ℝ) < S.card := by exact_mod_cast hS
  have hBc' : (B.card : ℝ) ≤ W'.card * V.card := by exact_mod_cast hBc
  have hW0 : (0 : ℝ) ≤ W'.card := Nat.cast_nonneg _
  have h1 : (ρ / 6) * S.card * S.card ≤ W'.card * S.card := by
    calc (ρ / 6) * S.card * S.card = (ρ / 6) * (S.card : ℝ) ^ 2 := by ring
      _ ≤ B.card := hB
      _ ≤ W'.card * V.card := hBc'
      _ ≤ W'.card * S.card := mul_le_mul_of_nonneg_left hVc hW0
  exact le_of_mul_le_mul_right h1 hS0

theorem core_prune : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1.H2 := by
  intro ρ hρ S hS1 _ W0 W1 W2 W3 hW0 hW1 hW2 hW3 h01 h02 h03 h12 h13 h23 A' hA' hArb
  have hSr : (1 : ℝ) ≤ S.card := by exact_mod_cast hS1
  set c : ℝ := ρ / 6 * S.card with hc
  have hc0 : 0 ≤ c := by positivity
  -- pigeonhole on the order type
  obtain ⟨s, -, hs⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := A') (t := (Finset.univ : Finset (Fin 3))) (f := cls W0 W1 W2)
    (b := ρ / 3 * (S.card : ℝ) ^ 2) (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty
    (by simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; linarith)
  set As := A'.filter (fun L => cls W0 W1 W2 L = s) with hAs
  set U := W0 ∪ W1 ∪ W2 ∪ W3 with hU
  have hUS : U ⊆ S := Finset.union_subset (Finset.union_subset (Finset.union_subset hW0 hW1) hW2) hW3
  let P : Finset (AffineSubspace ℝ ℝ²) → Finset ℝ² := fun B => U.filter (fun p => ∃ L ∈ B, p ∈ L)
  let f : Finset (AffineSubspace ℝ ℝ²) → ℝ := fun B => (B.card : ℝ) - c * (P B).card
  obtain ⟨B, hBmem, hBmax⟩ :=
    Finset.exists_max_image As.powerset f ⟨∅, Finset.empty_mem_powerset _⟩
  have hBAs : B ⊆ As := Finset.mem_powerset.mp hBmem
  have hBA' : B ⊆ A' := hBAs.trans (Finset.filter_subset _ _)
  -- minimum degree of the maximizer
  have hdeg : ∀ p ∈ U, (∃ L ∈ B, p ∈ L) → c ≤ (B.filter (fun L => p ∈ L)).card := by
    intro p hpU hpB
    by_contra hlt
    push Not at hlt
    have hB'mem : B.filter (fun L => ¬ p ∈ L) ∈ As.powerset :=
      Finset.mem_powerset.mpr ((Finset.filter_subset _ _).trans hBAs)
    have hcard : ((B.filter (fun L => p ∈ L)).card : ℝ) + (B.filter (fun L => ¬ p ∈ L)).card
        = B.card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := B) (fun L => p ∈ L)
    have hP : P (B.filter (fun L => ¬ p ∈ L)) ⊆ (P B).erase p := by
      intro q hq
      simp only [P, Finset.mem_filter] at hq
      obtain ⟨hqU, L, hL, hqL⟩ := hq
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_filter.mpr ⟨hqU, L, hL.1, hqL⟩⟩
      rintro rfl
      exact hL.2 hqL
    have hp : p ∈ P B := Finset.mem_filter.mpr ⟨hpU, hpB⟩
    have hPc : ((P (B.filter (fun L => ¬ p ∈ L))).card : ℝ) + 1 ≤ (P B).card := by
      have h1 := Finset.card_le_card hP
      rw [Finset.card_erase_of_mem hp] at h1
      have h2 : 1 ≤ (P B).card := Finset.card_pos.mpr ⟨p, hp⟩
      exact_mod_cast (by omega : (P (B.filter (fun L => ¬ p ∈ L))).card + 1 ≤ (P B).card)
    have hmax := hBmax _ hB'mem
    simp only [f] at hmax
    nlinarith
  -- size of the maximizer
  have hPAs : ((P As).card : ℝ) ≤ S.card := by
    exact_mod_cast Finset.card_le_card ((Finset.filter_subset _ _).trans hUS)
  have hBbig : (ρ / 6) * (S.card : ℝ) ^ 2 ≤ B.card := by
    have hmax := hBmax As (Finset.mem_powerset_self _)
    simp only [f] at hmax
    have hPB : (0 : ℝ) ≤ (P B).card := Nat.cast_nonneg _
    have hcPB : 0 ≤ c * (P B).card := mul_nonneg hc0 hPB
    have hcPAs : c * (P As).card ≤ c * S.card := mul_le_mul_of_nonneg_left hPAs hc0
    have hAsr : ρ / 3 * (S.card : ℝ) ^ 2 ≤ As.card := hs
    have : c * S.card = ρ / 6 * (S.card : ℝ) ^ 2 := by rw [hc]; ring
    linarith
  -- the parts
  refine ⟨W0.filter (fun p => ∃ L ∈ B, p ∈ L), W1.filter (fun p => ∃ L ∈ B, p ∈ L),
    W2.filter (fun p => ∃ L ∈ B, p ∈ L), W3.filter (fun p => ∃ L ∈ B, p ∈ L),
    Finset.filter_subset _ _, Finset.filter_subset _ _, Finset.filter_subset _ _,
    Finset.filter_subset _ _, ?_⟩
  have hrb : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      ((W0.filter (fun p => ∃ L ∈ B, p ∈ L)).filter (fun p => p ∈ L)).card = 1 ∧
      ((W1.filter (fun p => ∃ L ∈ B, p ∈ L)).filter (fun p => p ∈ L)).card = 1 ∧
      ((W2.filter (fun p => ∃ L ∈ B, p ∈ L)).filter (fun p => p ∈ L)).card = 1 ∧
      ((W3.filter (fun p => ∃ L ∈ B, p ∈ L)).filter (fun p => p ∈ L)).card = 1 := by
    intro L hL
    obtain ⟨h1, h2, h3, h4, h5⟩ := hArb L (hBA' hL)
    rw [filter_restrict hL, filter_restrict hL, filter_restrict hL, filter_restrict hL]
    exact ⟨h1, h2, h3, h4, h5⟩
  have hd' : ∀ {Wa Wb : Finset ℝ²}, Disjoint Wa Wb →
      Disjoint (Wa.filter (fun p => ∃ L ∈ B, p ∈ L)) Wb :=
    fun h => h.mono_left (Finset.filter_subset _ _)
  refine ⟨size_bound hS1 hW1 hBbig (card_le_mul (S := S) (hd' h01) fun L hL =>
      ⟨(hrb L hL).1, (hrb L hL).2.1, (hArb L (hBA' hL)).2.2.1⟩),
    size_bound hS1 hW0 hBbig (card_le_mul (S := S) (hd' h01.symm) fun L hL =>
      ⟨(hrb L hL).1, (hrb L hL).2.2.1, (hArb L (hBA' hL)).2.1⟩),
    size_bound hS1 hW0 hBbig (card_le_mul (S := S) (hd' h02.symm) fun L hL =>
      ⟨(hrb L hL).1, (hrb L hL).2.2.2.1, (hArb L (hBA' hL)).2.1⟩),
    size_bound hS1 hW0 hBbig (card_le_mul (S := S) (hd' h03.symm) fun L hL =>
      ⟨(hrb L hL).1, (hrb L hL).2.2.2.2, (hArb L (hBA' hL)).2.1⟩),
    B, hBA', hBbig, hrb, ?_, s, ?_⟩
  · intro p hp
    simp only [Finset.mem_union, Finset.mem_filter] at hp
    have hpU : p ∈ U := by
      simp only [hU, Finset.mem_union]
      rcases hp with ((⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩) | ⟨h, -⟩ <;> tauto
    have hpB : ∃ L ∈ B, p ∈ L := by
      rcases hp with ((⟨-, h⟩ | ⟨-, h⟩) | ⟨-, h⟩) | ⟨-, h⟩ <;> exact h
    exact hdeg p hpU hpB
  · intro L hL x hx y hy z hz hxL hyL hzL t ht
    have hLs : cls W0 W1 W2 L = s := (Finset.mem_filter.mp (hBAs hL)).2
    obtain ⟨-, c0, c1, c2, -⟩ := hArb L (hBA' hL)
    have := cls_spec h01 h02 h12 c0 c1 c2 (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
      (Finset.mem_filter.mp hz).1 hxL hyL hzL ht
    rw [hLs] at this
    exact this

end D6R2H3R1H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1.H2 :=
  D6R2H3R1H2.core_prune
