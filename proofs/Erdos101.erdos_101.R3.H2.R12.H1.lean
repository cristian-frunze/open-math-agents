import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12
import Mathlib

namespace D3R3H2R12H1

open EuclideanGeometry
open scoped Classical Finset

-- The next two lemmas are copied from reductions/Erdos101.erdos_101.R3.H2.R12.lean (mattdorman).
lemma four_points {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (T.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ T := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) :
    line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

/-- Through a point `p ∈ T`, the four-point lines of `T` in `A` are at most `(|T| - 1) / 3`:
their other three points are pairwise disjoint subsets of `T \ {p}`. -/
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

/-- Double counting of incidences: the degrees sum to `4 |A|`. -/
theorem deg_sum {T : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    ∑ p ∈ T, (A.filter (fun L => p ∈ L)).card = 4 * A.card := by
  calc ∑ p ∈ T, (A.filter (fun L => p ∈ L)).card
        = ∑ p ∈ T, ∑ L ∈ A, (if p ∈ L then 1 else 0) := by
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [Finset.card_filter]
    _ = ∑ L ∈ A, ∑ p ∈ T, (if p ∈ L then 1 else 0) := Finset.sum_comm
    _ = ∑ L ∈ A, (T.filter (fun p => p ∈ L)).card := by
          refine Finset.sum_congr rfl (fun L _ => ?_)
          rw [Finset.card_filter]
    _ = ∑ _L ∈ A, 4 := Finset.sum_congr rfl (fun L hL => four_points (hA L hL))
    _ = 4 * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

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

/-- Dyadic pigeonhole: values in `[D₀, 2^K D₀)` on `H` fall into one of `K` dyadic buckets,
one of which holds at least `|H| / K` points. -/
theorem dyadic (H : Finset ℝ²) (deg : ℝ² → ℕ) (D₀ K : ℕ) (hD₀ : 0 < D₀) (hK : 0 < K)
    (hmin : ∀ p ∈ H, D₀ ≤ deg p) (hmax : ∀ p ∈ H, deg p < 2 ^ K * D₀) :
    ∃ (B : Finset ℝ²) (D : ℕ), B ⊆ H ∧ (H.card : ℝ) / K ≤ B.card ∧ D₀ ≤ D ∧
      ∀ p ∈ B, D ≤ deg p ∧ deg p < 2 * D := by
  have hKreal : (0 : ℝ) < K := by exact_mod_cast hK
  have hmaps : ∀ p ∈ H, (fun q => Nat.log 2 (deg q / D₀)) p ∈ Finset.range K := by
    intro p hp
    rw [Finset.mem_range]
    have hx : deg p / D₀ ≠ 0 := (Nat.div_pos (hmin p hp) hD₀).ne'
    apply Nat.log_lt_of_lt_pow hx
    rw [Nat.div_lt_iff_lt_mul hD₀]
    exact hmax p hp
  have hrange : (Finset.range K).Nonempty := Finset.nonempty_range_iff.mpr hK.ne'
  have hnsmul : (Finset.range K).card • ((H.card : ℝ) / K) ≤ H.card := by
    rw [Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hKreal.ne']
  obtain ⟨y, _, hBcard⟩ :=
    Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps hrange hnsmul
  refine ⟨_, D₀ * 2 ^ y, Finset.filter_subset _ _, hBcard,
    Nat.le_mul_of_pos_right D₀ (pow_pos (by norm_num) y), ?_⟩
  intro p hp
  obtain ⟨hpH, hpy⟩ := Finset.mem_filter.mp hp
  rw [← hpy]
  exact bucket _ D₀ hD₀ (hmin p hpH)

/-- Points of degree at least `n / s` number at least `3 n / s`. -/
theorem heavy_count (T : Finset ℝ²) (deg : ℝ² → ℕ) (s a : ℕ)
    (hsum : ∑ p ∈ T, deg p = 4 * a) (hdense : T.card ^ 2 ≤ 2 * s * a)
    (hmax : ∀ p ∈ T, 3 * deg p ≤ T.card - 1) :
    3 * T.card ≤ s * (T.filter (fun p => T.card / s ≤ deg p)).card := by
  set n := T.card with hn
  set H := T.filter (fun p => n / s ≤ deg p) with hH
  have hsplit := Finset.sum_filter_add_sum_filter_not T (fun p => n / s ≤ deg p) deg
  have hlight : ∑ p ∈ T.filter (fun p => ¬ n / s ≤ deg p), deg p ≤ n * (n / s) := by
    calc ∑ p ∈ T.filter (fun p => ¬ n / s ≤ deg p), deg p
          ≤ ∑ _p ∈ T.filter (fun p => ¬ n / s ≤ deg p), n / s :=
            Finset.sum_le_sum (fun p hp => by
              have := (Finset.mem_filter.mp hp).2; omega)
      _ = (T.filter (fun p => ¬ n / s ≤ deg p)).card * (n / s) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ n * (n / s) := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
  have hheavy : 3 * ∑ p ∈ H, deg p ≤ H.card * n := by
    calc 3 * ∑ p ∈ H, deg p = ∑ p ∈ H, 3 * deg p := by rw [Finset.mul_sum]
      _ ≤ ∑ _p ∈ H, n := Finset.sum_le_sum (fun p hp => by
            have := hmax p (Finset.mem_filter.mp hp).1; omega)
      _ = H.card * n := by rw [Finset.sum_const, smul_eq_mul]
  have hsdiv : s * (n / s) ≤ n := Nat.mul_div_le n s
  -- s * Σ_H deg ≥ 2 n² - n² = n²
  have hkey : n * n ≤ s * ∑ p ∈ H, deg p := by
    have h1 : 2 * (n * n) ≤ s * (4 * a) := by nlinarith
    have h2 : s * (∑ p ∈ T.filter (fun p => ¬ n / s ≤ deg p), deg p) ≤ n * n := by
      calc s * (∑ p ∈ T.filter (fun p => ¬ n / s ≤ deg p), deg p) ≤ s * (n * (n / s)) :=
            Nat.mul_le_mul_left _ hlight
        _ = n * (s * (n / s)) := by ring
        _ ≤ n * n := Nat.mul_le_mul_left _ hsdiv
    have h3 : s * (4 * a) = s * ∑ p ∈ H, deg p +
        s * ∑ p ∈ T.filter (fun p => ¬ n / s ≤ deg p), deg p := by
      rw [← hsum, ← hsplit, mul_add]
    omega
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0]; simp
  · have h4 : 3 * (n * n) ≤ s * H.card * n := by
      calc 3 * (n * n) ≤ 3 * (s * ∑ p ∈ H, deg p) := Nat.mul_le_mul_left _ hkey
        _ = s * (3 * ∑ p ∈ H, deg p) := by ring
        _ ≤ s * (H.card * n) := Nat.mul_le_mul_left _ hheavy
        _ = s * H.card * n := by ring
    have h5 : 3 * n * n ≤ s * H.card * n := by rw [mul_assoc]; exact h4
    exact Nat.le_of_mul_le_mul_right h5 hpos

end D3R3H2R12H1

open EuclideanGeometry in
open scoped Classical Finset in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R12.H1 := by
  intro s hs
  have hsreal : (0 : ℝ) < s := by exact_mod_cast hs
  refine ⟨1 / (4 * (s : ℝ) ^ 3), by positivity, 2 * s, ?_⟩
  intro T hTN _ A hA hdense
  set n := T.card with hn
  set deg : ℝ² → ℕ := fun p => (A.filter (fun L => p ∈ L)).card with hdeg
  have hsum : ∑ p ∈ T, deg p = 4 * A.card := D3R3H2R12H1.deg_sum hA
  have hmax : ∀ p ∈ T, 3 * deg p ≤ n - 1 := fun p hp => D3R3H2R12H1.deg_bound hA hp
  have hheavy := D3R3H2R12H1.heavy_count T deg s A.card hsum hdense hmax
  set H := T.filter (fun p => n / s ≤ deg p) with hH
  have hD₀pos : 0 < n / s := Nat.div_pos (by omega) hs
  have h2sD₀ : n ≤ 2 * s * (n / s) := by
    have := Nat.lt_mul_div_succ n hs
    nlinarith
  have hK : 2 * s < 2 ^ (2 * s) := Nat.lt_two_pow_self
  have hmaxH : ∀ p ∈ H, deg p < 2 ^ (2 * s) * (n / s) := by
    intro p hp
    have h1 := hmax p (Finset.mem_filter.mp hp).1
    have h2 : 2 * s * (n / s) < 2 ^ (2 * s) * (n / s) := Nat.mul_lt_mul_of_pos_right hK hD₀pos
    omega
  obtain ⟨B, D, hBH, hBcard, hD₀D, hBb⟩ := D3R3H2R12H1.dyadic H deg (n / s) (2 * s) hD₀pos
    (by omega) (fun p hp => (Finset.mem_filter.mp hp).2) hmaxH
  have hBT : B ⊆ T := hBH.trans (Finset.filter_subset _ _)
  have hnreal : (2 * s : ℝ) ≤ n := by exact_mod_cast hTN
  have hnpos : (0 : ℝ) < n := by linarith
  -- real versions of the bounds
  have hHreal : 3 * (n : ℝ) ≤ s * H.card := by exact_mod_cast hheavy
  have hKreal : ((2 * s : ℕ) : ℝ) = 2 * s := by push_cast; ring
  rw [hKreal] at hBcard
  have hBge : 3 * (n : ℝ) / (2 * (s : ℝ) ^ 2) ≤ B.card := by
    refine le_trans ?_ hBcard
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hDge : (n : ℝ) / (2 * s) ≤ D := by
    have h1 : (n : ℝ) ≤ 2 * s * ((n / s : ℕ) : ℝ) := by exact_mod_cast h2sD₀
    have h2 : ((n / s : ℕ) : ℝ) ≤ D := by exact_mod_cast hD₀D
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hBnonneg : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  refine ⟨B, D, hBT, ?_, ?_, ?_, ?_, hBb⟩
  · refine le_trans ?_ hBge
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    have hs2 : 2 * (s : ℝ) ^ 2 ≤ 3 * (4 * (s : ℝ) ^ 3) := by
      have : (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 3 := pow_le_pow_right₀ hs1 (by norm_num)
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hs2 hnpos.le]
  · refine le_trans ?_ hDge
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    have hs2 : 2 * (s : ℝ) ≤ 4 * (s : ℝ) ^ 3 := by
      have : (s : ℝ) ≤ (s : ℝ) ^ 3 := by
        calc (s : ℝ) = (s : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (s : ℝ) ^ 3 := pow_le_pow_right₀ hs1 (by norm_num)
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hs2 hnpos.le]
  · have hBne : B.Nonempty := by
      rw [← Finset.card_pos]
      have : (0 : ℝ) < B.card := lt_of_lt_of_le (by positivity) hBge
      exact_mod_cast this
    obtain ⟨p, hp⟩ := hBne
    have h1 := (hBb p hp).1
    have h2 := hmax p (hBT hp)
    omega
  · have h1 : 3 * (n : ℝ) / (2 * (s : ℝ) ^ 2) * ((n : ℝ) / (2 * s)) ≤ B.card * D :=
      mul_le_mul hBge hDge (by positivity) hBnonneg
    refine le_trans ?_ h1
    have e : 3 * (n : ℝ) / (2 * (s : ℝ) ^ 2) * ((n : ℝ) / (2 * s)) =
        3 * (n : ℝ) ^ 2 / (4 * (s : ℝ) ^ 3) := by
      field_simp
      ring
    rw [e, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : (0 : ℝ) ≤ (n : ℝ) ^ 2 * (4 * (s : ℝ) ^ 3) := by positivity
    nlinarith
