import OMAReductions.R_Erdos101_erdos_101_R7_H2_R3
import Mathlib

namespace D3R7H2R3H1

open EuclideanGeometry
open scoped Classical Finset

-- The next five lemmas are copied from reductions/Erdos101.erdos_101.R7.lean (mattdorman).
lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma lineMap_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

-- Copied from the pending reduction reductions/Erdos101.erdos_101.R7.H2.R3.lean (mattdorman).
theorem parallel_four_lines_cap {U : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²)) (s : ℝ) :
    4 * (A.filter (fun L => ∃ c0 : ℝ, ∀ p ∈ L, p 1 = s * p 0 + c0)).card ≤ U.card := by
  let P := A.filter (fun L => ∃ c0 : ℝ, ∀ p ∈ L, p 1 = s * p 0 + c0)
  let pts : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => U.filter (fun p => p ∈ L)
  have hdisj : (P : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pts := by
    intro L1 hL1 L2 hL2 hne
    apply Finset.disjoint_left.mpr
    intro p hp1 hp2
    obtain ⟨hL1A, c1, hc1⟩ := Finset.mem_filter.mp hL1
    obtain ⟨hL2A, c2, hc2⟩ := Finset.mem_filter.mp hL2
    have hpL1 : p ∈ L1 := (Finset.mem_filter.mp hp1).2
    have hpL2 : p ∈ L2 := (Finset.mem_filter.mp hp2).2
    have hc12 : c1 = c2 := by
      have e1 := hc1 p hpL1
      have e2 := hc2 p hpL2
      linarith
    have h4 : (pts L1).card = 4 := four_points (hA L1 hL1A)
    have h1lt : 1 < (pts L1).card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1lt
    have haL1 : a ∈ L1 := (Finset.mem_filter.mp ha).2
    have hbL1 : b ∈ L1 := (Finset.mem_filter.mp hb).2
    have h4_2 : (pts L2).card = 4 := four_points (hA L2 hL2A)
    have h1lt2 : 1 < (pts L2).card := by omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1lt2
    have huL2 : u ∈ L2 := (Finset.mem_filter.mp hu).2
    have hvL2 : v ∈ L2 := (Finset.mem_filter.mp hv).2
    have hL2eq : line[ℝ, u, v] = L2 := line_through (hA L2 hL2A) huL2 hvL2 huv
    have hvu0 : v 0 - u 0 ≠ 0 := by
      intro h0
      apply huv
      have eu := hc2 u huL2
      have ev := hc2 v hvL2
      exact r2_ext (by linarith) (by rw [eu, ev]; linear_combination -s * h0)
    have hinL2 : ∀ x : ℝ², x 1 = s * x 0 + c2 → x ∈ L2 := by
      intro x hx
      rw [← hL2eq, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨(x 0 - u 0) / (v 0 - u 0), ?_⟩
      apply r2_ext
      · rw [lineMap_coord]; field_simp [hvu0]; ring
      · rw [lineMap_coord, hc2 u huL2, hc2 v hvL2, hx]
        field_simp [hvu0]; ring
    have haL2 : a ∈ L2 := hinL2 a (by rw [← hc12]; exact hc1 a haL1)
    have hbL2 : b ∈ L2 := hinL2 b (by rw [← hc12]; exact hc1 b hbL1)
    exact hne ((line_through (hA L1 hL1A) haL1 hbL1 hab).symm.trans
      (line_through (hA L2 hL2A) haL2 hbL2 hab))
  have hcard : ∀ L ∈ P, (pts L).card = 4 :=
    fun L hL => four_points (hA L (Finset.mem_filter.mp hL).1)
  have hsub : P.biUnion pts ⊆ U := by
    intro p hp
    obtain ⟨L, _, hpL⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hpL).1
  calc
    4 * P.card = ∑ L ∈ P, (pts L).card := by
      rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (P.biUnion pts).card := (Finset.card_biUnion hdisj).symm
    _ ≤ U.card := Finset.card_le_card hsub

/-- Through a point `p ∈ W`, the four-point lines of `W` in `A` are at most `(|W| - 1) / 3`:
their other three points are pairwise disjoint subsets of `W \ {p}`. -/
theorem deg_bound {W : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²)) {p : ℝ²} (hp : p ∈ W) :
    3 * (A.filter (fun L => p ∈ L)).card ≤ W.card - 1 := by
  let P := A.filter (fun L => p ∈ L)
  let fiber : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (W.filter (fun q => q ∈ L)).erase p
  have hdisj : (P : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint fiber := by
    intro L1 hL1 L2 hL2 hne
    apply Finset.disjoint_left.mpr
    intro x hx1 hx2
    obtain ⟨hxp, hx1'⟩ := Finset.mem_erase.mp hx1
    obtain ⟨_, hx2'⟩ := Finset.mem_erase.mp hx2
    obtain ⟨hL1A, hpL1⟩ := Finset.mem_filter.mp hL1
    obtain ⟨hL2A, hpL2⟩ := Finset.mem_filter.mp hL2
    exact hne ((line_through (hA L1 hL1A) (Finset.mem_filter.mp hx1').2 hpL1 hxp).symm.trans
      (line_through (hA L2 hL2A) (Finset.mem_filter.mp hx2').2 hpL2 hxp))
  have hcard : ∀ L ∈ P, (fiber L).card = 3 := by
    intro L hL
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    simp only [fiber]
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpL⟩), four_points (hA L hLA)]
  have hsub : P.biUnion fiber ⊆ W.erase p := by
    intro x hx
    obtain ⟨L, _, hxL⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hxp, hxW⟩ := Finset.mem_erase.mp hxL
    exact Finset.mem_erase.mpr ⟨hxp, (Finset.mem_filter.mp hxW).1⟩
  calc
    3 * P.card = ∑ L ∈ P, (fiber L).card := by
      rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (P.biUnion fiber).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (W.erase p).card := Finset.card_le_card hsub
    _ = W.card - 1 := Finset.card_erase_of_mem hp

/-- A four-point line of `W` that misses `p` is a four-point line of `W \ {p}`. -/
theorem good_erase {W : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {p : ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (W : Set ℝ²)) (hp : p ∉ L) :
    L ∈ linesWithPointsFor 4 ((W.erase p : Finset ℝ²) : Set ℝ²) := by
  obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, hcard⟩ := hL
  have hap : a ≠ p := fun h => hp (h ▸ left_mem_affineSpan_pair ℝ a b)
  have hbp : b ≠ p := fun h => hp (h ▸ right_mem_affineSpan_pair ℝ a b)
  refine ⟨⟨a, ?_, b, ?_, hab, rfl⟩, ?_⟩
  · rw [Finset.coe_erase]; exact ⟨ha, hap⟩
  · rw [Finset.coe_erase]; exact ⟨hb, hbp⟩
  · have he : ((line[ℝ, a, b] : Set ℝ²) ∩ ((W.erase p : Finset ℝ²) : Set ℝ²)) =
        (line[ℝ, a, b] : Set ℝ²) ∩ (W : Set ℝ²) := by
      ext x
      simp only [Set.mem_inter_iff, Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff,
        SetLike.mem_coe]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2, fun h => hp (h ▸ h1)⟩
    rw [he]; exact hcard

/-- Minimum-degree core extraction: repeatedly delete a point of degree `< c |W|` together with
every line through it. -/
theorem core_extract (c : ℝ) (hc : 0 ≤ c) : ∀ (n : ℕ) (W : Finset ℝ²)
    (A : Finset (AffineSubspace ℝ ℝ²)), W.card = n →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²)) →
    ∃ W' ⊆ W, ∃ A' ⊆ A, (∀ L ∈ A', L ∈ linesWithPointsFor 4 (W' : Set ℝ²)) ∧
      (∀ p ∈ W', c * (W'.card : ℝ) ≤ (A'.filter (fun L => p ∈ L)).card) ∧
      (A.card : ℝ) ≤ A'.card + c * (W.card : ℝ) ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro W A hW hA
    refine ⟨W, subset_rfl, A, subset_rfl, hA, ?_, ?_⟩
    · intro p hp
      rw [Finset.card_eq_zero.mp hW] at hp
      simp at hp
    · nlinarith [sq_nonneg (W.card : ℝ)]
  | succ n ih =>
    intro W A hW hA
    by_cases hmin : ∀ p ∈ W, c * (W.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card
    · exact ⟨W, subset_rfl, A, subset_rfl, hA, hmin, by nlinarith [sq_nonneg (W.card : ℝ)]⟩
    · push Not at hmin
      obtain ⟨p, hpW, hlow⟩ := hmin
      have hW1 : (W.erase p).card = n := by
        rw [Finset.card_erase_of_mem hpW, hW]; rfl
      have hA1 : ∀ L ∈ A.filter (fun L => p ∉ L),
          L ∈ linesWithPointsFor 4 ((W.erase p : Finset ℝ²) : Set ℝ²) := by
        intro L hL
        obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
        exact good_erase (hA L hLA) hpL
      obtain ⟨W', hW'sub, A', hA'sub, hgood, hdeg, hbound⟩ :=
        ih (W.erase p) (A.filter (fun L => p ∉ L)) hW1 hA1
      refine ⟨W', hW'sub.trans (Finset.erase_subset p W), A',
        hA'sub.trans (Finset.filter_subset _ _), hgood, hdeg, ?_⟩
      have hsplit := Finset.card_filter_add_card_filter_not (s := A) (p := fun L => p ∈ L)
      have hcast : (A.card : ℝ) =
          (A.filter (fun L => p ∈ L)).card + (A.filter (fun L => p ∉ L)).card := by
        exact_mod_cast hsplit.symm
      rw [hW1] at hbound
      have hWc : (W.card : ℝ) = n + 1 := by rw [hW]; push_cast; ring
      rw [hWc] at hlow ⊢
      have hcn : 0 ≤ c * (n : ℝ) := mul_nonneg hc (Nat.cast_nonneg n)
      nlinarith

/-- Dyadic bucket of a degree `d ≥ D₀`. -/
theorem bucket (d D₀ : ℕ) (hD₀ : 0 < D₀) (hd : D₀ ≤ d) :
    D₀ * 2 ^ Nat.log 2 (d / D₀) ≤ d ∧ d < 2 * (D₀ * 2 ^ Nat.log 2 (d / D₀)) := by
  have hx : d / D₀ ≠ 0 := (Nat.div_pos hd hD₀).ne'
  constructor
  · calc D₀ * 2 ^ Nat.log 2 (d / D₀) ≤ D₀ * (d / D₀) :=
          Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hx)
      _ ≤ d := Nat.mul_div_le d D₀
  · have h1 : d / D₀ < 2 ^ (Nat.log 2 (d / D₀)).succ := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : d < D₀ * (d / D₀ + 1) := Nat.lt_mul_div_succ d hD₀
    calc d < D₀ * (d / D₀ + 1) := h2
      _ ≤ D₀ * 2 ^ (Nat.log 2 (d / D₀)).succ := Nat.mul_le_mul_left _ h1
      _ = 2 * (D₀ * 2 ^ Nat.log 2 (d / D₀)) := by rw [pow_succ]; ring

/-- At most `|U|` four-point lines of `U` are parallel to one of the four slopes `m k`. -/
theorem oblique_count (U : Finset ℝ²) (m : Fin 4 → ℝ) :
    (four_lines_finite U).toFinset.card ≤ ((four_lines_finite U).toFinset.filter
      (fun L => ∀ k : Fin 4, ∀ c0 : ℝ, ¬ (∀ p ∈ L, p 1 = m k * p 0 + c0))).card + U.card := by
  have hLVgood : ∀ L ∈ (four_lines_finite U).toFinset, L ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
    fun L hL => (four_lines_finite U).mem_toFinset.mp hL
  have hsub : (four_lines_finite U).toFinset.filter
        (fun L => ¬ ∀ k : Fin 4, ∀ c0 : ℝ, ¬ (∀ p ∈ L, p 1 = m k * p 0 + c0))
      ⊆ Finset.univ.biUnion (fun k : Fin 4 => (four_lines_finite U).toFinset.filter
          (fun L => ∃ c0 : ℝ, ∀ p ∈ L, p 1 = m k * p 0 + c0)) := by
    intro L hL
    obtain ⟨hLV', hnot⟩ := Finset.mem_filter.mp hL
    push Not at hnot
    obtain ⟨k, c0, hk⟩ := hnot
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨hLV', c0, hk⟩⟩
  have hcap : ∀ k : Fin 4, 4 * ((four_lines_finite U).toFinset.filter
      (fun L => ∃ c0 : ℝ, ∀ p ∈ L, p 1 = m k * p 0 + c0)).card ≤ U.card :=
    fun k => parallel_four_lines_cap hLVgood (m k)
  have hle := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  rw [Fin.sum_univ_four] at hle
  have hsplit : ((four_lines_finite U).toFinset.filter
        (fun L => ∀ k : Fin 4, ∀ c0 : ℝ, ¬ (∀ p ∈ L, p 1 = m k * p 0 + c0))).card +
      ((four_lines_finite U).toFinset.filter
        (fun L => ¬ ∀ k : Fin 4, ∀ c0 : ℝ, ¬ (∀ p ∈ L, p 1 = m k * p 0 + c0))).card =
      (four_lines_finite U).toFinset.card :=
    Finset.card_filter_add_card_filter_not _
  have h0 := hcap 0
  have h1 := hcap 1
  have h2 := hcap 2
  have h3 := hcap 3
  omega

/-- Dyadic degree bucketing with `K` buckets `[D₀ 2^j, 2 D₀ 2^j)`, `D₀ = ⌈c₀ |W|⌉`. -/
theorem dyadic (W : Finset ℝ²) (A' : Finset (AffineSubspace ℝ ℝ²)) (c₀ : ℝ) (K : ℕ)
    (hc₀ : 0 < c₀) (hK : 0 < K) (hc₀K : 1 < c₀ * 2 ^ K) (hWpos : (0 : ℝ) < W.card)
    (hmindeg : ∀ p ∈ W, c₀ * (W.card : ℝ) ≤ (A'.filter (fun L => p ∈ L)).card)
    (hdegW : ∀ p ∈ W, 3 * (A'.filter (fun L => p ∈ L)).card ≤ W.card - 1) :
    ∃ (B : Finset ℝ²) (D : ℕ), B ⊆ W ∧ (W.card : ℝ) / K ≤ B.card ∧ c₀ * W.card ≤ D ∧
      3 * D ≤ W.card ∧ ∀ p ∈ B, D ≤ (A'.filter (fun L => p ∈ L)).card ∧
        (A'.filter (fun L => p ∈ L)).card < 2 * D := by
  obtain ⟨D₀, hD₀ge, hD₀def⟩ : ∃ D₀ : ℕ, c₀ * W.card ≤ D₀ ∧ D₀ = ⌈c₀ * W.card⌉₊ :=
    ⟨_, Nat.le_ceil _, rfl⟩
  have hD₀pos : 0 < D₀ := by rw [hD₀def]; exact Nat.ceil_pos.mpr (by positivity)
  have hdegD₀ : ∀ p ∈ W, D₀ ≤ (A'.filter (fun L => p ∈ L)).card :=
    fun p hp => by rw [hD₀def]; exact Nat.ceil_le.mpr (hmindeg p hp)
  have hKreal : (0 : ℝ) < K := by exact_mod_cast hK
  have hmaps : ∀ p ∈ W,
      (fun q => Nat.log 2 ((A'.filter (fun L => q ∈ L)).card / D₀)) p ∈ Finset.range K := by
    intro p hp
    rw [Finset.mem_range]
    have hd := hdegD₀ p hp
    have hx : (A'.filter (fun L => p ∈ L)).card / D₀ ≠ 0 := (Nat.div_pos hd hD₀pos).ne'
    apply Nat.log_lt_of_lt_pow hx
    rw [Nat.div_lt_iff_lt_mul hD₀pos]
    have hdle : (A'.filter (fun L => p ∈ L)).card ≤ W.card := by
      have := hdegW p hp; omega
    have h2K : (0 : ℝ) < 2 ^ K := by positivity
    have hlt : (W.card : ℝ) < 2 ^ K * D₀ := by
      have h1 : (W.card : ℝ) < c₀ * 2 ^ K * W.card := by nlinarith
      have h2 : c₀ * 2 ^ K * (W.card : ℝ) ≤ 2 ^ K * D₀ := by nlinarith
      linarith
    have hlt' : W.card < 2 ^ K * D₀ := by exact_mod_cast hlt
    omega
  have hrange : (Finset.range K).Nonempty := Finset.nonempty_range_iff.mpr hK.ne'
  have hnsmul : (Finset.range K).card • ((W.card : ℝ) / K) ≤ W.card := by
    rw [Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hKreal.ne']
  obtain ⟨y, _, hBcard⟩ :=
    Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps hrange hnsmul
  have hBbucket : ∀ p ∈ W.filter
      (fun q => Nat.log 2 ((A'.filter (fun L => q ∈ L)).card / D₀) = y),
      D₀ * 2 ^ y ≤ (A'.filter (fun L => p ∈ L)).card ∧
      (A'.filter (fun L => p ∈ L)).card < 2 * (D₀ * 2 ^ y) := by
    intro p hp
    obtain ⟨hpW, hpy⟩ := Finset.mem_filter.mp hp
    rw [← hpy]
    exact bucket _ D₀ hD₀pos (hdegD₀ p hpW)
  have hBpos : (0 : ℝ) < (W.filter
      (fun q => Nat.log 2 ((A'.filter (fun L => q ∈ L)).card / D₀) = y)).card :=
    lt_of_lt_of_le (by positivity) hBcard
  refine ⟨_, D₀ * 2 ^ y, Finset.filter_subset _ _, hBcard, ?_, ?_, hBbucket⟩
  · have h1 : (D₀ : ℝ) ≤ (D₀ * 2 ^ y : ℕ) := by
      exact_mod_cast Nat.le_mul_of_pos_right D₀ (pow_pos (by norm_num) y)
    linarith
  · obtain ⟨p, hp⟩ := Finset.card_pos.mp (by exact_mod_cast hBpos)
    have hb := (hBbucket p hp).1
    have hd := hdegW p (Finset.mem_filter.mp hp).1
    omega

end D3R7H2R3H1

open EuclideanGeometry in
open scoped Classical Finset in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R3.H1 := by
  intro η hη
  obtain ⟨c₀, hc₀pos, hc₀η, hc₀1⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ η / 4 ∧ c₀ ≤ 1 :=
    ⟨min (η / 4) 1, lt_min (by linarith) one_pos, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨K, hKpos, hc₀K⟩ : ∃ K : ℕ, 0 < K ∧ 1 < c₀ * 2 ^ K := by
    refine ⟨⌈1 / c₀⌉₊, ?_, ?_⟩
    · exact Nat.ceil_pos.mpr (by positivity)
    · have hK1 : 1 / c₀ ≤ (⌈1 / c₀⌉₊ : ℝ) := Nat.le_ceil _
      have hK2 : ((⌈1 / c₀⌉₊ : ℕ) : ℝ) < 2 ^ (⌈1 / c₀⌉₊) := by
        exact_mod_cast (⌈1 / c₀⌉₊).lt_two_pow_self
      have h1 : 1 ≤ c₀ * (⌈1 / c₀⌉₊ : ℝ) := by
        have := mul_le_mul_of_nonneg_left hK1 hc₀pos.le
        rwa [mul_one_div_cancel hc₀pos.ne'] at this
      nlinarith
  have hKreal : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hKge1 : (1 : ℝ) ≤ K := by exact_mod_cast hKpos
  have hcle : c₀ / K ≤ c₀ := div_le_self hc₀pos.le hKge1
  refine ⟨c₀ / K, by positivity, ⌈4 / η⌉₊ + 1, ?_⟩
  intro U hUN _ m _ hlines
  have hnreal : 4 / η < U.card := by
    have h1 : 4 / η ≤ ⌈4 / η⌉₊ := Nat.le_ceil _
    have h2 : (⌈4 / η⌉₊ : ℝ) + 1 ≤ U.card := by exact_mod_cast hUN
    linarith
  have hηn : 4 < η * U.card := by
    have := (div_lt_iff₀ hη).mp hnreal
    linarith
  have hnpos : (0 : ℝ) < U.card := by
    have : (0 : ℝ) < 4 / η := by positivity
    linarith
  have hLVcard : ((linesWithPointsFor 4 (U : Set ℝ²)).ncard : ℝ) =
      (D3R7H2R3H1.four_lines_finite U).toFinset.card := by
    rw [Set.ncard_eq_toFinset_card _ (D3R7H2R3H1.four_lines_finite U)]
  have hobl := D3R7H2R3H1.oblique_count U m
  have hA₀good : ∀ L ∈ (D3R7H2R3H1.four_lines_finite U).toFinset.filter
      (fun L => ∀ k : Fin 4, ∀ c0 : ℝ, ¬ (∀ p ∈ L, p 1 = m k * p 0 + c0)),
      L ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
    fun L hL => (D3R7H2R3H1.four_lines_finite U).mem_toFinset.mp (Finset.mem_filter.mp hL).1
  obtain ⟨W, hWU, A', hA'A₀, hgood, hmindeg, hbound⟩ :=
    D3R7H2R3H1.core_extract c₀ hc₀pos.le U.card U _ rfl hA₀good
  have hobl' : ((D3R7H2R3H1.four_lines_finite U).toFinset.card : ℝ) ≤
      ((D3R7H2R3H1.four_lines_finite U).toFinset.filter
      (fun L => ∀ k : Fin 4, ∀ c0 : ℝ, ¬ (∀ p ∈ L, p 1 = m k * p 0 + c0))).card + U.card := by
    exact_mod_cast hobl
  have hA'big : η * (U.card : ℝ) ^ 2 / 2 ≤ A'.card := by
    have hc₀n : c₀ * (U.card : ℝ) ^ 2 ≤ η / 4 * (U.card : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hc₀η (sq_nonneg _)
    have hnn : (U.card : ℝ) * 4 ≤ η * U.card * U.card := by nlinarith
    nlinarith
  have hWnreal : (W.card : ℝ) ≤ U.card := by exact_mod_cast Finset.card_le_card hWU
  have hdegW : ∀ p ∈ W, 3 * (A'.filter (fun L => p ∈ L)).card ≤ W.card - 1 :=
    fun p hp => D3R7H2R3H1.deg_bound hgood hp
  have hA'le : A'.card ≤ W.card * W.card := by
    have hsub : A' ⊆ W.biUnion (fun p => A'.filter (fun L => p ∈ L)) := by
      intro L hL
      have h4 := D3R7H2R3H1.four_points (hgood L hL)
      have hpos : 0 < (W.filter (fun p => p ∈ L)).card := by omega
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
      obtain ⟨hpW, hpL⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_biUnion.mpr ⟨p, hpW, Finset.mem_filter.mpr ⟨hL, hpL⟩⟩
    calc A'.card ≤ (W.biUnion (fun p => A'.filter (fun L => p ∈ L))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ p ∈ W, (A'.filter (fun L => p ∈ L)).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ W, W.card := Finset.sum_le_sum (fun p hp => by have := hdegW p hp; omega)
      _ = W.card * W.card := by rw [Finset.sum_const, smul_eq_mul]
  have hA'lereal : (A'.card : ℝ) ≤ W.card * U.card := by
    have h1 : (A'.card : ℝ) ≤ W.card * W.card := by exact_mod_cast hA'le
    have h2 : (W.card : ℝ) * W.card ≤ W.card * U.card :=
      mul_le_mul_of_nonneg_left hWnreal (Nat.cast_nonneg _)
    linarith
  have hWbig : η * U.card / 2 ≤ W.card := by
    have h1 : η * U.card / 2 * U.card ≤ W.card * U.card := by nlinarith
    exact le_of_mul_le_mul_right h1 hnpos
  have hWpos : (0 : ℝ) < W.card := by
    have : 0 < η * U.card / 2 := by positivity
    linarith
  obtain ⟨B, D, hBW, hBcard, hDge, hDle, hBbucket⟩ :=
    D3R7H2R3H1.dyadic W A' c₀ K hc₀pos hKpos hc₀K hWpos hmindeg hdegW
  refine ⟨W, B, A', D, hWU, hBW, ?_, ?_, ?_, ?_, hDle, ?_, ?_, hBbucket⟩
  · have h1 : c₀ / K * U.card ≤ η / 4 * U.card :=
      mul_le_mul_of_nonneg_right (hcle.trans hc₀η) hnpos.le
    have h2 : 0 < η * U.card := mul_pos hη hnpos
    linarith
  · calc c₀ / K * W.card ≤ 1 / K * W.card := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact div_le_div_of_nonneg_right hc₀1 hKreal.le
      _ = W.card / K := by ring
      _ ≤ B.card := hBcard
  · have h1 : c₀ / K * (W.card : ℝ) ^ 2 ≤ η / 4 * (U.card : ℝ) ^ 2 := by
      apply mul_le_mul (hcle.trans hc₀η) _ (sq_nonneg _) (by positivity)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hWnreal 2
    have h2 : 0 ≤ η * (U.card : ℝ) ^ 2 := by positivity
    linarith
  · have h2 : c₀ / K * W.card ≤ c₀ * W.card :=
      mul_le_mul_of_nonneg_right hcle (Nat.cast_nonneg _)
    linarith
  · intro L hL
    exact ⟨hgood L hL, (Finset.mem_filter.mp (hA'A₀ hL)).2⟩
  · intro p hp
    exact le_trans (mul_le_mul_of_nonneg_right hcle (Nat.cast_nonneg _)) (hmindeg p hp)
