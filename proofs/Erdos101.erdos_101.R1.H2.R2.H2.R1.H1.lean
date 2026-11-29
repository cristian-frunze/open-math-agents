import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R1

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R1
-- Credit: @cristian-frunze

/-! Each vertical four-point line meets `S` in exactly four points, and two distinct vertical
lines are disjoint (their directions are both the vertical direction, so sharing a point
forces equality). The four-point sets are therefore disjoint subsets of `S`. -/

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

/-- Unpacking membership in `linesWithPointsFor`. -/
theorem mem_lines {k : ℕ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (h : L ∈ linesWithPointsFor k S) :
    (∃ a b : EuclideanSpace ℝ (Fin 2), a ≠ b ∧ L = affineSpan ℝ {a, b}) ∧
      ((L : Set (EuclideanSpace ℝ (Fin 2))) ∩ S).ncard = k := by
  obtain ⟨⟨a, -, b, -, hab, rfl⟩, hk⟩ := h
  exact ⟨⟨a, b, hab, rfl⟩, hk⟩

/-- Two nonzero vectors of the plane with zero first coordinate span the same line. -/
theorem span_vertical {v w : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (hw : w ≠ 0)
    (hv0 : v 0 = 0) (hw0 : w 0 = 0) : (ℝ ∙ w) = (ℝ ∙ v) := by
  have hv1 : v 1 ≠ 0 := by
    intro h
    apply hv
    ext i
    fin_cases i <;> simp [hv0, h]
  have hw1 : w 1 ≠ 0 := by
    intro h
    apply hw
    ext i
    fin_cases i <;> simp [hw0, h]
  have hwv : w = (w 1 / v 1) • v := by
    ext i
    fin_cases i
    · simp [hv0, hw0]
    · simp
      field_simp
  rw [hwv, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (div_ne_zero hw1 hv1))]

end FourPointLines

open FourPointLines

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R1.H1 := by
  intro S A hA
  classical
  set V := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0) with hV
  have hT : ∀ L ∈ A, (S.filter (fun x => x ∈ L)).card = 4 := by
    intro L hL
    rw [← (mem_lines (hA L hL)).2, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [and_comm]
  -- a vertical four-point line is determined by any one of its points
  have hdir : ∀ L ∈ V, ∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ v 0 = 0 ∧ L.direction = ℝ ∙ v := by
    intro L hL
    rw [Finset.mem_filter] at hL
    obtain ⟨hLA, p, hp, q, hq, hpL, hqL, hpq, hpq0⟩ := hL
    obtain ⟨⟨a, b, hab, rfl⟩, -⟩ := mem_lines (hA _ hLA)
    refine ⟨p -ᵥ q, vsub_ne_zero.mpr hpq, ?_, ?_⟩
    · simp [hpq0]
    · rw [← line_eq_of_mem hab hpq hpL hqL, direction_affineSpan, vectorSpan_pair]
  have hdisj : ∀ L₁ ∈ V, ∀ L₂ ∈ V, L₁ ≠ L₂ →
      Disjoint (S.filter (fun x => x ∈ L₁)) (S.filter (fun x => x ∈ L₂)) := by
    intro L₁ h₁ L₂ h₂ hne
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    apply hne
    rw [Finset.mem_filter] at hs1 hs2
    obtain ⟨v, hv, hv0, hd1⟩ := hdir L₁ h₁
    obtain ⟨w, hw, hw0, hd2⟩ := hdir L₂ h₂
    apply AffineSubspace.ext_of_direction_eq
    · rw [hd1, hd2, span_vertical hv hw hv0 hw0]
    · exact ⟨s, hs1.2, hs2.2⟩
  have hsub : V.biUnion (fun L => S.filter (fun x => x ∈ L)) ⊆ S :=
    Finset.biUnion_subset.mpr (fun L _ => Finset.filter_subset _ _)
  have hcard := Finset.card_biUnion hdisj
  have hsum : ∑ L ∈ V, (S.filter (fun x => x ∈ L)).card = V.card * 4 :=
    Finset.sum_const_nat (fun L hL => hT L (Finset.mem_filter.mp hL).1)
  have := Finset.card_le_card hsub
  omega
