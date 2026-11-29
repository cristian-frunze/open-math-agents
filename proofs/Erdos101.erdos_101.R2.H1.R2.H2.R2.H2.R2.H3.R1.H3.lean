import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1
import Mathlib

/-
The ratio is positive by sign casework on the common order class. Lines of linesWithPointsFor
are affine spans of two distinct points, so two of them sharing two distinct points are equal
(line_eq). If two of L1, L2, L3 coincide, all three do; the card-one filters then give w3 = x,
w2 = y, w1 = z, the parameters agree (x ≠ y), and the ratio is (1-t)(t/(1-t))/t = 1. If the
lines are pairwise distinct, w1 = z, w2 = y or w3 = x would put two distinct points on two of them.
-/

namespace Desk5Menelaus

open EuclideanGeometry
open scoped Classical

theorem line_eq_pair {L : AffineSubspace ℝ ℝ²} {S : Set ℝ²}
    (hL : L ∈ linesWithPointsFor 4 S) {a b : ℝ²} (hab : a ≠ b) (ha : a ∈ L) (hb : b ∈ L) :
    L = affineSpan ℝ {a, b} := by
  obtain ⟨⟨p, _, q, _, hpq, rfl⟩, _⟩ := hL
  symm
  have hle : affineSpan ℝ {a, b} ≤ affineSpan ℝ {p, q} := affineSpan_pair_le_of_mem_of_mem ha hb
  apply AffineSubspace.eq_of_direction_eq_of_nonempty_of_le _ _ hle
  · apply Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
    rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair,
      finrank_span_singleton, finrank_span_singleton]
    · exact vsub_ne_zero.mpr hpq
    · exact vsub_ne_zero.mpr hab
  · exact ⟨a, mem_affineSpan ℝ (Set.mem_insert a _)⟩

theorem line_eq {L M : AffineSubspace ℝ ℝ²} {S : Set ℝ²}
    (hL : L ∈ linesWithPointsFor 4 S) (hM : M ∈ linesWithPointsFor 4 S) {a b : ℝ²} (hab : a ≠ b)
    (haL : a ∈ L) (hbL : b ∈ L) (haM : a ∈ M) (hbM : b ∈ M) : L = M := by
  rw [line_eq_pair hL hab haL hbL, line_eq_pair hM hab haM hbM]

theorem eq_of_card_one {W : Finset ℝ²} {P : ℝ² → Prop} [DecidablePred P]
    (h : (W.filter P).card = 1) {a b : ℝ²} (ha : a ∈ W) (hPa : P a) (hb : b ∈ W) (hPb : P b) :
    a = b := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h
  have ha' : a ∈ W.filter P := Finset.mem_filter.mpr ⟨ha, hPa⟩
  have hb' : b ∈ W.filter P := Finset.mem_filter.mpr ⟨hb, hPb⟩
  rw [hc, Finset.mem_singleton] at ha' hb'
  rw [ha', hb']

theorem param_eq {x y : ℝ²} (hxy : x ≠ y) {a b : ℝ}
    (h : (1 - a) • x + a • y = (1 - b) • x + b • y) : a = b := by
  have h0 : (a - b) • (y - x) = 0 := by
    have : (a - b) • (y - x) = ((1 - a) • x + a • y) - ((1 - b) • x + b • y) := by module
    rw [this, h, sub_self]
  rcases smul_eq_zero.mp h0 with h1 | h1
  · linarith
  · exact absurd (sub_eq_zero.mp h1).symm hxy

theorem ne_of_disj {U V : Finset ℝ²} (h : Disjoint U V) {a b : ℝ²} (ha : a ∈ U) (hb : b ∈ V) :
    a ≠ b := fun e => Finset.disjoint_left.mp h ha (e ▸ hb)

theorem ratio_pos (s : Fin 3) (t1 t2 t3 : ℝ)
    (h1 : (s = 0 ∧ t1 < 0) ∨ (s = 1 ∧ 0 < t1 ∧ t1 < 1) ∨ (s = 2 ∧ 1 < t1))
    (h2 : (s = 0 ∧ t2 < 0) ∨ (s = 1 ∧ 0 < t2 ∧ t2 < 1) ∨ (s = 2 ∧ 1 < t2))
    (h3 : (s = 0 ∧ t3 < 0) ∨ (s = 1 ∧ 0 < t3 ∧ t3 < 1) ∨ (s = 2 ∧ 1 < t3)) :
    0 < (1 - t2) * (t1 / (1 - t1)) / t3 := by
  fin_cases s <;> simp at h1 h2 h3
  · exact div_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (by linarith) (div_neg_of_neg_of_pos h1 (by linarith))) h3
  · exact div_pos (mul_pos (by linarith) (div_pos h1.1 (by linarith))) h3.1
  · exact div_pos
      (mul_pos_of_neg_of_neg (by linarith) (div_neg_of_pos_of_neg (by linarith) (by linarith)))
      (by linarith)

theorem ratio_one (s : Fin 3) (t : ℝ)
    (h1 : (s = 0 ∧ t < 0) ∨ (s = 1 ∧ 0 < t ∧ t < 1) ∨ (s = 2 ∧ 1 < t)) :
    (1 - t) * (t / (1 - t)) / t = 1 := by
  have ht : t ≠ 0 := by
    rcases h1 with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, h⟩ <;> intro e <;> rw [e] at h <;> linarith
  have ht1 : 1 - t ≠ 0 := by
    rcases h1 with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> intro e <;> linarith
  field_simp

theorem menelaus : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1.H3 := by
  intro s S W0 W1 W2 _ _ _ h01 h02 h12 L1 L2 L3 hL1 hL2 hL3
    c01 c11 c21 c02 c12 c22 c03 c13 c23
    x hx y hy z hz w1 hw1 w2 hw2 w3 hw3 hx1 hy1 hw11 hx2 hw22 hz2 hw33 hy3 hz3
    t1 t2 t3 ht1 ht2 ht3 o1 o2 o3
  have hxy : x ≠ y := ne_of_disj h01 hx hy
  have hxz : x ≠ z := ne_of_disj h02 hx hz
  have hyz : y ≠ z := ne_of_disj h12 hy hz
  refine ⟨ratio_pos s t1 t2 t3 o1 o2 o3, ?_, ?_⟩
  · intro hd
    have hall : L1 = L2 ∧ L1 = L3 := by
      rcases hd with e | e | e
      · refine ⟨e, line_eq hL1 hL3 hyz hy1 (e ▸ hz2) hy3 hz3⟩
      · exact ⟨line_eq hL1 hL2 hxz hx1 (e ▸ hz3) hx2 hz2, e⟩
      · have e12 : L1 = L2 := line_eq hL1 hL2 hxy hx1 hy1 hx2 (e ▸ hy3)
        exact ⟨e12, e12.trans e⟩
    obtain ⟨e12, e13⟩ := hall
    have hw3x : w3 = x := eq_of_card_one c01 hw3 (e13 ▸ hw33) hx hx1
    have hw2y : w2 = y := eq_of_card_one c11 hw2 (e12 ▸ hw22) hy hy1
    have hw1z : w1 = z := eq_of_card_one c21 hw1 hw11 hz (e12 ▸ hz2)
    subst hw3x hw2y hw1z
    have e12' : t1 = t2 := param_eq hxy (ht1.symm.trans ht2)
    have e23' : t3 = t2 := param_eq hxy (ht3.symm.trans ht2)
    rw [← e12', e23', ← e12']
    exact ratio_one s t1 o1
  · rintro ⟨n12, n13, n23⟩
    refine ⟨?_, ?_, ?_⟩
    · intro e
      exact n12 (line_eq hL1 hL2 hxz hx1 (e ▸ hw11) hx2 hz2)
    · intro e
      exact n12 (line_eq hL1 hL2 hxy hx1 hy1 hx2 (e ▸ hw22))
    · intro e
      exact n13 (line_eq hL1 hL3 hxy hx1 hy1 (e ▸ hw33) hy3)

end Desk5Menelaus

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1.H3 := Desk5Menelaus.menelaus
