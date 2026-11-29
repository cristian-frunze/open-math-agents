import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3
import Mathlib

/-! Step H1 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R3 (kaleidoKurt): simultaneous radial
thinning. For a root `v`, the points of `T \ R` on one line through `v` number at most three (no five points
of `T` are collinear), and the four points of a marked line avoiding `v` lie on four different lines through
`v`. Choosing one point on every line through `v` uniformly keeps a marked four-point set with probability at
least `(1/3)^4 = 1/81`. We derandomize with the potential
`Φ(Y) = Σ_{e marked, Q e ⊆ Y} Π_{x ∈ Q e} 1 / |fiber of x in Y|`: shrinking a fiber `C` to one of its points `c`
gives `Σ_c Φ(Y_c) ≥ |C| Φ(Y)`, so some choice keeps `Φ`; at the end every fiber is a point and `Φ` counts the
kept sets, while at the start `Φ ≥ |D| / 81`. Doing this root by root (each later set inside the earlier one
keeps the earlier injectivity) gives the factor `81 ^ |R|`. -/

open EuclideanGeometry Finset

namespace Desk5Thin

section Abstract

variable {α β ι : Type*} [DecidableEq α] [DecidableEq β]

/-- The number of points of `Y` with the same key as `x`. -/
def fib (key : α → β) (Y : Finset α) (x : α) : ℕ := (Y.filter (fun y => key y = key x)).card

/-- The potential: each marked set inside `Y` weighs the product of the reciprocal fiber sizes. -/
noncomputable def pot (key : α → β) (Q : ι → Finset α) (D : Finset ι) (Y : Finset α) : ℚ :=
  ∑ e ∈ D, if Q e ⊆ Y then ∏ x ∈ Q e, (1 / (fib key Y x : ℚ)) else 0

theorem wt_nonneg (key : α → β) (Y S : Finset α) : 0 ≤ ∏ x ∈ S, (1 / (fib key Y x : ℚ)) :=
  Finset.prod_nonneg (fun _ _ => by positivity)

theorem ite_nonneg' (key : α → β) (Y S : Finset α) (p : Prop) [Decidable p] :
    0 ≤ (if p then ∏ x ∈ S, (1 / (fib key Y x : ℚ)) else 0) := by
  split_ifs
  · exact wt_nonneg key Y S
  · exact le_refl 0

theorem fib_of_injOn (key : α → β) {Y : Finset α} (hY : Set.InjOn key (Y : Set α)) {x : α}
    (hx : x ∈ Y) : fib key Y x = 1 := by
  unfold fib
  rw [Finset.card_eq_one]
  refine ⟨x, ?_⟩
  ext y
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hy, hk⟩
    exact hY (Finset.mem_coe.mpr hy) (Finset.mem_coe.mpr hx) hk
  · rintro rfl
    exact ⟨hx, rfl⟩

theorem pot_of_injOn (key : α → β) (Q : ι → Finset α) (D : Finset ι) {Y : Finset α}
    (hY : Set.InjOn key (Y : Set α)) :
    pot key Q D Y = ((D.filter (fun e => Q e ⊆ Y)).card : ℚ) := by
  unfold pot
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : Q e ⊆ Y
  · rw [if_pos h, if_pos h, Nat.cast_one]
    apply Finset.prod_eq_one
    intro x hx
    rw [fib_of_injOn key hY (h hx)]
    norm_num
  · rw [if_neg h, if_neg h, Nat.cast_zero]

/-- Splitting one fiber `C` into its points does not lower the best potential. -/
theorem split_step (key : α → β) (Q : ι → Finset α) (D : Finset ι) (Y : Finset α) (a : α)
    (hinj : ∀ e ∈ D, Set.InjOn key (Q e : Set α)) :
    ((Y.filter (fun y => key y = key a)).card : ℚ) * pot key Q D Y ≤
      ∑ c ∈ Y.filter (fun y => key y = key a),
        pot key Q D (Y \ (Y.filter (fun y => key y = key a)).erase c) := by
  set C := Y.filter (fun y => key y = key a) with hC
  have hother : ∀ c x, key x ≠ key a → fib key (Y \ C.erase c) x = fib key Y x := by
    intro c x hx
    unfold fib
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase, hC]
    constructor
    · rintro ⟨⟨hz, _⟩, hk⟩
      exact ⟨hz, hk⟩
    · rintro ⟨hz, hk⟩
      refine ⟨⟨hz, ?_⟩, hk⟩
      rintro ⟨_, _, hza⟩
      exact hx (hk ▸ hza)
  unfold pot
  rw [Finset.mul_sum, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro e he
  by_cases hQ : Q e ⊆ Y
  swap
  · rw [if_neg hQ, mul_zero]
    exact Finset.sum_nonneg (fun c _ => ite_nonneg' key _ _ _)
  rw [if_pos hQ]
  by_cases hmeet : ∃ y ∈ Q e, key y = key a
  · obtain ⟨y, hyQ, hyk⟩ := hmeet
    have hyC : y ∈ C := Finset.mem_filter.mpr ⟨hQ hyQ, hyk⟩
    have hsub : Q e ⊆ Y \ C.erase y := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨hQ hx, ?_⟩
      intro hxC
      obtain ⟨hxy, hxC'⟩ := Finset.mem_erase.mp hxC
      have hk : key x = key y := ((Finset.mem_filter.mp hxC').2).trans hyk.symm
      exact hxy (hinj e he (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hyQ) hk)
    have hfy : fib key (Y \ C.erase y) y = 1 := by
      unfold fib
      rw [Finset.card_eq_one]
      refine ⟨y, ?_⟩
      ext z
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton, hC]
      constructor
      · rintro ⟨⟨hz, hzn⟩, hk⟩
        by_contra hzy
        exact hzn ⟨hzy, hz, hk.trans hyk⟩
      · rintro rfl
        exact ⟨⟨hQ hyQ, fun h => h.1 rfl⟩, rfl⟩
    have hfY : fib key Y y = C.card := by
      unfold fib
      rw [hC, hyk]
    have hCpos : (0 : ℚ) < C.card := by
      exact_mod_cast Finset.card_pos.mpr ⟨y, hyC⟩
    have hrest : ∀ x ∈ (Q e).erase y, key x ≠ key a := by
      intro x hx hk
      obtain ⟨hxy, hxQ⟩ := Finset.mem_erase.mp hx
      exact hxy (hinj e he (Finset.mem_coe.mpr hxQ) (Finset.mem_coe.mpr hyQ) (hk.trans hyk.symm))
    have heq : (C.card : ℚ) * ∏ x ∈ Q e, (1 / (fib key Y x : ℚ)) =
        ∏ x ∈ Q e, (1 / (fib key (Y \ C.erase y) x : ℚ)) := by
      rw [← Finset.mul_prod_erase (Q e) _ hyQ, ← Finset.mul_prod_erase (Q e) _ hyQ, hfy, hfY]
      have hp : ∏ x ∈ (Q e).erase y, (1 / (fib key Y x : ℚ)) =
          ∏ x ∈ (Q e).erase y, (1 / (fib key (Y \ C.erase y) x : ℚ)) := by
        apply Finset.prod_congr rfl
        intro x hx
        rw [hother y x (hrest x hx)]
      have hCne : (C.card : ℚ) ≠ 0 := ne_of_gt hCpos
      rw [hp, Nat.cast_one, one_div_one, one_mul, ← mul_assoc, mul_one_div_cancel hCne, one_mul]
    rw [heq]
    have hle := Finset.single_le_sum (f := fun c =>
      if Q e ⊆ Y \ C.erase c then ∏ x ∈ Q e, (1 / (fib key (Y \ C.erase c) x : ℚ)) else 0)
      (fun c _ => ite_nonneg' key _ _ _) hyC
    simp only [if_pos hsub] at hle
    exact hle
  · push_neg at hmeet
    have hsub : ∀ c, Q e ⊆ Y \ C.erase c := by
      intro c x hx
      refine Finset.mem_sdiff.mpr ⟨hQ hx, ?_⟩
      intro hxC
      exact hmeet x hx (Finset.mem_filter.mp (Finset.mem_erase.mp hxC).2).2
    have hw : ∀ c, ∏ x ∈ Q e, (1 / (fib key (Y \ C.erase c) x : ℚ)) =
        ∏ x ∈ Q e, (1 / (fib key Y x : ℚ)) := by
      intro c
      apply Finset.prod_congr rfl
      intro x hx
      rw [hother c x (hmeet x hx)]
    simp only [if_pos (hsub _), hw]
    rw [Finset.sum_const, nsmul_eq_mul]

theorem pot_induction (key : α → β) (Q : ι → Finset α) (D : Finset ι)
    (hinj : ∀ e ∈ D, Set.InjOn key (Q e : Set α)) :
    ∀ n : ℕ, ∀ Y : Finset α, Y.card ≤ n →
      ∃ X ⊆ Y, Set.InjOn key (X : Set α) ∧
        pot key Q D Y ≤ ((D.filter (fun e => Q e ⊆ X)).card : ℚ) := by
  intro n
  induction n with
  | zero =>
    intro Y hY
    have hY0 : Y = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hY)
    subst hY0
    refine ⟨∅, subset_rfl, by simp, ?_⟩
    rw [pot_of_injOn key Q D (by simp)]
  | succ n ih =>
    intro Y hY
    by_cases hI : Set.InjOn key (Y : Set α)
    · exact ⟨Y, subset_rfl, hI, le_of_eq (pot_of_injOn key Q D hI)⟩
    · simp only [Set.InjOn, not_forall] at hI
      obtain ⟨a, ha, b, hb, hab, hne⟩ := hI
      have ha' : a ∈ Y := Finset.mem_coe.mp ha
      have hb' : b ∈ Y := Finset.mem_coe.mp hb
      set C := Y.filter (fun y => key y = key a) with hC
      have haC : a ∈ C := Finset.mem_filter.mpr ⟨ha', rfl⟩
      have hbC : b ∈ C := Finset.mem_filter.mpr ⟨hb', hab.symm⟩
      have hsmall : ∀ c ∈ C, (Y \ C.erase c).card ≤ n := by
        intro c _
        have hne' : (C.erase c).Nonempty := by
          by_cases hca : c = a
          · exact ⟨b, Finset.mem_erase.mpr ⟨fun h => hne (h.trans hca).symm, hbC⟩⟩
          · exact ⟨a, Finset.mem_erase.mpr ⟨fun h => hca h.symm, haC⟩⟩
        have hss : Y \ C.erase c ⊂ Y :=
          Finset.sdiff_ssubset ((Finset.erase_subset c C).trans (Finset.filter_subset _ Y)) hne'
        have := Finset.card_lt_card hss
        omega
      have hstep := split_step key Q D Y a hinj
      rw [← hC] at hstep
      obtain ⟨c, hcC, hc⟩ : ∃ c ∈ C, pot key Q D Y ≤ pot key Q D (Y \ C.erase c) := by
        by_contra hcon
        push_neg at hcon
        have hlt : ∑ c ∈ C, pot key Q D (Y \ C.erase c) < ∑ _c ∈ C, pot key Q D Y :=
          Finset.sum_lt_sum_of_nonempty ⟨a, haC⟩ hcon
        rw [Finset.sum_const, nsmul_eq_mul] at hlt
        linarith
      obtain ⟨X, hXY, hXinj, hXpot⟩ := ih (Y \ C.erase c) (hsmall c hcC)
      exact ⟨X, hXY.trans Finset.sdiff_subset, hXinj, hc.trans hXpot⟩

/-- Thinning with one key: keep at most one point per fiber and a `1/81` share of the marked
four-point sets, when every fiber has at most three points. -/
theorem thin (key : α → β) (Q : ι → Finset α) (D : Finset ι) (Y : Finset α)
    (hfib : ∀ x ∈ Y, fib key Y x ≤ 3)
    (hQ : ∀ e ∈ D, Q e ⊆ Y ∧ (Q e).card = 4 ∧ Set.InjOn key (Q e : Set α)) :
    ∃ X ⊆ Y, Set.InjOn key (X : Set α) ∧ D.card ≤ 81 * (D.filter (fun e => Q e ⊆ X)).card := by
  obtain ⟨X, hXY, hXinj, hXpot⟩ :=
    pot_induction key Q D (fun e he => (hQ e he).2.2) Y.card Y le_rfl
  refine ⟨X, hXY, hXinj, ?_⟩
  have hlow : (D.card : ℚ) / 81 ≤ pot key Q D Y := by
    unfold pot
    have h1 : (D.card : ℚ) / 81 = ∑ _e ∈ D, (1 / 81 : ℚ) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [h1]
    apply Finset.sum_le_sum
    intro e he
    obtain ⟨hsub, hcard, _⟩ := hQ e he
    rw [if_pos hsub]
    have h3 : ∀ x ∈ Q e, (1 / 3 : ℚ) ≤ 1 / (fib key Y x : ℚ) := by
      intro x hx
      have hpos : 0 < fib key Y x :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hsub hx, rfl⟩⟩
      have hle : (fib key Y x : ℚ) ≤ 3 := by exact_mod_cast hfib x (hsub hx)
      have hpos' : (0 : ℚ) < fib key Y x := by exact_mod_cast hpos
      exact one_div_le_one_div_of_le hpos' hle
    calc (1 / 81 : ℚ) = ∏ _x ∈ Q e, (1 / 3 : ℚ) := by
          rw [Finset.prod_const, hcard]; norm_num
      _ ≤ ∏ x ∈ Q e, (1 / (fib key Y x : ℚ)) :=
          Finset.prod_le_prod (fun _ _ => by norm_num) h3
  have h2 : (D.card : ℚ) ≤ 81 * ((D.filter (fun e => Q e ⊆ X)).card : ℚ) := by
    linarith
  exact_mod_cast h2

end Abstract

section Geometry

open scoped Classical

theorem card_le_four {T : Finset ℝ²} (hT : NonCollinearFor 5 (T : Set ℝ²)) {A : Finset ℝ²}
    (hA : A ⊆ T) (hcol : Collinear ℝ (A : Set ℝ²)) : A.card ≤ 4 := by
  by_contra h
  push_neg at h
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (show 5 ≤ A.card by omega)
  exact hT (B : Set ℝ²) (fun z hz => Finset.mem_coe.mpr (hA (hBA (Finset.mem_coe.mp hz))))
    B.finite_toSet (by rw [Set.ncard_coe_finset, hB])
    (hcol.subset (fun z hz => Finset.mem_coe.mpr (hBA (Finset.mem_coe.mp hz))))

theorem sub_line_collinear {v x : ℝ²} {s : Set ℝ²} (h : s ⊆ line[ℝ, v, x]) : Collinear ℝ s := by
  have h' : Collinear ℝ (insert v s) := by
    rw [collinear_iff_of_mem (Set.mem_insert v s)]
    refine ⟨x -ᵥ v, ?_⟩
    intro p hp
    rcases hp with rfl | hp
    · exact ⟨0, by simp⟩
    · obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (h hp)
      exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩
  exact h'.subset (Set.subset_insert _ _)

theorem key_injOn {v : ℝ²} {L : AffineSubspace ℝ ℝ²} (hv : v ∉ L) :
    Set.InjOn (fun x : ℝ² => line[ℝ, v, x]) (L : Set ℝ²) := by
  intro x hx y hy hxy
  by_contra hne
  apply hv
  have hx' : x ∈ line[ℝ, v, y] := by
    have h0 : x ∈ line[ℝ, v, x] := right_mem_affineSpan_pair ℝ v x
    have hxy' : line[ℝ, v, x] = line[ℝ, v, y] := hxy
    rw [hxy'] at h0
    exact h0
  have hcol : Collinear ℝ ({x, v, y} : Set ℝ²) := collinear_insert_of_mem_affineSpan_pair hx'
  have hvxy : v ∈ line[ℝ, x, y] :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne
  exact affineSpan_pair_le_of_mem_of_mem hx hy hvxy

theorem fib_le_three {T R Y : Finset ℝ²} (hT : NonCollinearFor 5 (T : Set ℝ²)) (hRT : R ⊆ T)
    (hY : Y ⊆ T \ R) {v : ℝ²} (hv : v ∈ R) (x : ℝ²) :
    fib (fun z : ℝ² => line[ℝ, v, z]) Y x ≤ 3 := by
  unfold fib
  set F := Y.filter (fun y => line[ℝ, v, y] = line[ℝ, v, x])
  have hvF : v ∉ F := by
    intro h
    have := hY (Finset.mem_filter.mp h).1
    exact (Finset.mem_sdiff.mp this).2 hv
  have hsubT : insert v F ⊆ T := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hRT hv
    · exact (Finset.mem_sdiff.mp (hY (Finset.mem_filter.mp hz).1)).1
  have hcol : Collinear ℝ ((insert v F : Finset ℝ²) : Set ℝ²) := by
    apply sub_line_collinear (v := v) (x := x)
    intro z hz
    rw [Finset.coe_insert] at hz
    rcases hz with rfl | hz
    · exact left_mem_affineSpan_pair ℝ _ _
    · have hz' := (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
      have h0 : z ∈ line[ℝ, v, z] := right_mem_affineSpan_pair ℝ v z
      rw [hz'] at h0
      exact h0
  have h4 := card_le_four hT hsubT hcol
  rw [Finset.card_insert_of_notMem hvF] at h4
  omega

theorem solution_core : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3.H1 := by
  intro T R hT hRT D hD
  set Q : Finset ℝ² → Finset ℝ² := fun e => T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))
    with hQdef
  have hQsub : ∀ e ∈ D, Q e ⊆ T \ R := by
    intro e he z hz
    obtain ⟨hzT, hzL⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_sdiff.mpr ⟨hzT, fun hzR => (hD e he).2.2 z hzR hzL⟩
  suffices hmain : ∀ R' ⊆ R, ∃ X ⊆ T \ R,
      (∀ v ∈ R', Set.InjOn (fun x : ℝ² => line[ℝ, v, x]) (X : Set ℝ²)) ∧
      D.card ≤ 81 ^ R'.card * (D.filter (fun e => Q e ⊆ X)).card from hmain R subset_rfl
  intro R' hR'
  induction R' using Finset.induction_on with
  | empty =>
    refine ⟨T \ R, subset_rfl, by simp, ?_⟩
    rw [Finset.card_empty, pow_zero, one_mul, Finset.filter_true_of_mem (fun e he => hQsub e he)]
  | insert v R' hv ih =>
    obtain ⟨X₀, hX₀, hinj₀, hcard₀⟩ := ih ((Finset.subset_insert v R').trans hR')
    have hvR : v ∈ R := hR' (Finset.mem_insert_self v R')
    obtain ⟨X, hXX₀, hinjX, hcardX⟩ := thin (fun z : ℝ² => line[ℝ, v, z]) Q
      (D.filter (fun e => Q e ⊆ X₀)) X₀
      (fun x _ => fib_le_three hT hRT hX₀ hvR x)
      (fun e he => by
        obtain ⟨heD, heX⟩ := Finset.mem_filter.mp he
        refine ⟨heX, (hD e heD).2.1, ?_⟩
        exact (key_injOn ((hD e heD).2.2 v hvR)).mono
          (fun z hz => (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2))
    refine ⟨X, hXX₀.trans hX₀, ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hinjX
      · exact (hinj₀ w hw).mono (Finset.coe_subset.mpr hXX₀)
    · have hff : (D.filter (fun e => Q e ⊆ X₀)).filter (fun e => Q e ⊆ X) =
          D.filter (fun e => Q e ⊆ X) := by
        rw [Finset.filter_filter]
        apply Finset.filter_congr
        intro e _
        exact ⟨fun h => h.2, fun h => ⟨h.trans hXX₀, h⟩⟩
      rw [hff] at hcardX
      rw [Finset.card_insert_of_notMem hv, pow_succ]
      calc D.card ≤ 81 ^ R'.card * (D.filter (fun e => Q e ⊆ X₀)).card := hcard₀
        _ ≤ 81 ^ R'.card * (81 * (D.filter (fun e => Q e ⊆ X)).card) :=
            Nat.mul_le_mul_left _ hcardX
        _ = 81 ^ R'.card * 81 * (D.filter (fun e => Q e ⊆ X)).card := by ring

end Geometry

end Desk5Thin

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3.H1 :=
  Desk5Thin.solution_core
