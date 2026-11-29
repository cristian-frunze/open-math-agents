import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R3
import Mathlib

/-! Double counting of point-line incidences gives the total `4 * A.card`. Two distinct lines
meet in at most one point, so the lines of `A` through a fixed point `p` meet `S` in disjoint
triples outside `p`. -/

namespace FourPointLines

open EuclideanGeometry

/-- A line through two distinct points `a`, `b` that contains two distinct points `x`, `y`
is the line through `x` and `y`. -/
theorem line_eq_of_mem {a b x y : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) (hxy : x ≠ y)
    (hx : x ∈ affineSpan ℝ {a, b}) (hy : y ∈ affineSpan ℝ {a, b}) :
    affineSpan ℝ {x, y} = affineSpan ℝ {a, b} := by
  have hle : affineSpan ℝ {x, y} ≤ affineSpan ℝ {a, b} := affineSpan_pair_le_of_mem_of_mem hx hy
  apply AffineSubspace.eq_of_direction_eq_of_nonempty_of_le _ _ hle
  · apply Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
    rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair,
      finrank_span_singleton (vsub_ne_zero.mpr hxy), finrank_span_singleton (vsub_ne_zero.mpr hab)]
  · exact ⟨x, mem_affineSpan ℝ (by simp)⟩

/-- Two lines (spans of two distinct points) sharing two distinct points coincide. -/
theorem lines_eq_of_two_common {a b c d x y : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    (hcd : c ≠ d) (hxy : x ≠ y)
    (hx1 : x ∈ affineSpan ℝ {a, b}) (hy1 : y ∈ affineSpan ℝ {a, b})
    (hx2 : x ∈ affineSpan ℝ {c, d}) (hy2 : y ∈ affineSpan ℝ {c, d}) :
    affineSpan ℝ {a, b} = affineSpan ℝ {c, d} := by
  rw [← line_eq_of_mem hab hxy hx1 hy1, line_eq_of_mem hcd hxy hx2 hy2]

/-- Unpacking membership in `linesWithPointsFor`. -/
theorem mem_lines {k : ℕ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (h : L ∈ linesWithPointsFor k S) :
    (∃ a b : EuclideanSpace ℝ (Fin 2), a ≠ b ∧ L = affineSpan ℝ {a, b}) ∧
      ((L : Set (EuclideanSpace ℝ (Fin 2))) ∩ S).ncard = k := by
  obtain ⟨⟨a, -, b, -, hab, rfl⟩, hk⟩ := h
  exact ⟨⟨a, b, hab, rfl⟩, hk⟩

end FourPointLines

open FourPointLines

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R3.H2 := by
  intro S A hA
  classical
  have hT : ∀ L ∈ A, (S.filter (fun x => x ∈ L)).card = 4 := by
    intro L hL
    rw [← (mem_lines (hA L hL)).2, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [and_comm]
  refine ⟨?_, ?_⟩
  · have h1 : ∀ p ∈ S, (A.filter (fun L => p ∈ L)).card = ∑ L ∈ A, if p ∈ L then 1 else 0 :=
      fun p _ => Finset.card_filter _ _
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ L ∈ A, (∑ p ∈ S, if p ∈ L then 1 else 0) = 4 := by
      intro L hL
      rw [← Finset.card_filter]
      exact hT L hL
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro p hp
    set D := A.filter (fun L => p ∈ L) with hD
    have hU : ∀ L ∈ D, ((S.filter (fun x => x ∈ L)).erase p).card = 3 := by
      intro L hL
      rw [Finset.mem_filter] at hL
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hL.2⟩), hT L hL.1]
    have hdisj : ∀ L₁ ∈ D, ∀ L₂ ∈ D, L₁ ≠ L₂ →
        Disjoint ((S.filter (fun x => x ∈ L₁)).erase p) ((S.filter (fun x => x ∈ L₂)).erase p) := by
      intro L₁ h₁ L₂ h₂ hne
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      apply hne
      rw [Finset.mem_erase, Finset.mem_filter] at hx1 hx2
      rw [Finset.mem_filter] at h₁ h₂
      obtain ⟨⟨a, b, hab, rfl⟩, -⟩ := mem_lines (hA _ h₁.1)
      obtain ⟨⟨c, d, hcd, rfl⟩, -⟩ := mem_lines (hA _ h₂.1)
      exact lines_eq_of_two_common hab hcd hx1.1 hx1.2.2 h₁.2 hx2.2.2 h₂.2
    have hsub : D.biUnion (fun L => (S.filter (fun x => x ∈ L)).erase p) ⊆ S.erase p :=
      Finset.biUnion_subset.mpr (fun L _ => Finset.erase_subset_erase _ (Finset.filter_subset _ _))
    have hcard := Finset.card_biUnion hdisj
    have hsum : ∑ L ∈ D, ((S.filter (fun x => x ∈ L)).erase p).card = D.card * 3 :=
      Finset.sum_const_nat hU
    have h3 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hp] at h3
    omega
