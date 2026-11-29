import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2_H1_R1
import Mathlib

/-!
# Simultaneous Dirichlet approximation with a common cyclic step (step `H2`)

Put `X = exp (log p / D)`, `L = ⌈X⌉`, `K = ⌈X / u⌉`. The hypothesis `2 max(1,|F|) log (8/u) ≤ D ≤ log p`
gives `K ^ |F| < p`, so by pigeonhole (`dirichlet`) there is `q ≠ 0` with `s q = ± r`, `r K < p` for
every `s ∈ F`. For `j < L` we get `s (j q) = ± j r` with `j r ≤ X r ≤ K u r < u p`, and the circle norm
of `n / p` is at most `n / p`.
-/

namespace E142DirStep

variable {p : ℕ} [Fact p.Prime]

lemma box_close (a b L n : ℕ) (hn : 0 < n) (_hab : b ≤ a) (h : a * L / n = b * L / n) :
    (a - b) * L < n := by
  have h1 : a * L < n * (a * L / n) + n := by
    have h0 := Nat.lt_mul_div_succ (a * L) hn
    rwa [mul_add, mul_one] at h0
  have h2 : n * (b * L / n) ≤ b * L := Nat.mul_div_le _ _
  rw [h] at h1
  rw [Nat.sub_mul]
  omega

/-- Simultaneous approximation by pigeonhole. -/
lemma dirichlet (m L : ℕ) (ξ : Fin m → ZMod p) (hL : 0 < L) (hp : L ^ m < p) :
    ∃ d : ZMod p, d ≠ 0 ∧ ∀ i, ∃ r : ℕ, r * L < p ∧
      (ξ i * d = (r : ZMod p) ∨ ξ i * d = -(r : ZMod p)) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hlt : ∀ (d : ZMod p) (i : Fin m), (ξ i * d).val * L / p < L := by
    intro d i
    rw [Nat.div_lt_iff_lt_mul hp0]
    have hv := ZMod.val_lt (ξ i * d)
    nlinarith
  obtain ⟨φ, hφ⟩ : ∃ φ : ZMod p → (Fin m → Fin L),
      ∀ d i, ((φ d i : Fin L) : ℕ) = (ξ i * d).val * L / p :=
    ⟨fun d i => ⟨(ξ i * d).val * L / p, hlt d i⟩, fun _ _ => rfl⟩
  have hcard : Fintype.card (Fin m → Fin L) < Fintype.card (ZMod p) := by
    simpa [ZMod.card] using hp
  obtain ⟨d₁, d₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard
  have hcoord : ∀ i, (ξ i * d₁).val * L / p = (ξ i * d₂).val * L / p := by
    intro i
    rw [← hφ d₁ i, ← hφ d₂ i, heq]
  have key : ∀ (u v : ZMod p), u.val * L / p = v.val * L / p → v.val ≤ u.val →
      ∃ r : ℕ, r * L < p ∧ u - v = (r : ZMod p) := by
    intro u v h hle
    refine ⟨u.val - v.val, box_close _ _ L p hp0 hle h, ?_⟩
    rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  refine ⟨d₁ - d₂, sub_ne_zero.mpr hne, fun i => ?_⟩
  rw [mul_sub]
  rcases le_total (ξ i * d₂).val (ξ i * d₁).val with hle | hle
  · obtain ⟨r, hr, he⟩ := key _ _ (hcoord i) hle
    exact ⟨r, hr, Or.inl he⟩
  · obtain ⟨r, hr, he⟩ := key _ _ (hcoord i).symm hle
    refine ⟨r, hr, Or.inr ?_⟩
    rw [← he, neg_sub]


lemma norm_toAddCircle_natCast_le (n : ℕ) :
    ‖ZMod.toAddCircle ((n : ℕ) : ZMod p)‖ ≤ (n : ℝ) / (p : ℝ) := by
  rw [ZMod.toAddCircle_natCast, UnitAddCircle.norm_eq]
  have h0 : (0 : ℝ) ≤ (n : ℝ) / (p : ℝ) := by positivity
  calc |(n : ℝ) / (p : ℝ) - round ((n : ℝ) / (p : ℝ))|
      ≤ |(n : ℝ) / (p : ℝ) - ((0 : ℤ) : ℝ)| := round_le _ 0
    _ = (n : ℝ) / (p : ℝ) := by rw [Int.cast_zero, sub_zero, abs_of_nonneg h0]

theorem h2_main : ∀ (p : ℕ) [Fact p.Prime] (F : Finset (ZMod p)) (u D : ℝ),
    0 < u → u ≤ 1/8 → 2*(max 1 F.card:ℕ)*Real.log (8/u) ≤ D →
    D ≤ Real.log (p:ℝ) →
    ∃ (L : ℕ) (q : ZMod p), q ≠ 0 ∧ 3 ≤ L ∧
      Real.exp (Real.log (p:ℝ)/D) ≤ (L:ℝ) ∧ L ≤ p ∧
      ∀ j ∈ Finset.range L, ∀ s ∈ F, ‖ZMod.toAddCircle (s*(j • q))‖ < u := by
  intro p _ F u D hu0 hu8 hD hDp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = max 1 F.card := ⟨_, rfl⟩
  rw [← hm] at hD
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
    have h1 : 1 ≤ m := hm ▸ le_max_left 1 F.card
    exact_mod_cast h1
  have hFm : F.card ≤ m := hm ▸ le_max_right 1 F.card
  have h8u : (64 : ℝ) ≤ 8 / u := by
    rw [le_div_iff₀ hu0]
    linarith
  have hl1 : (1 : ℝ) ≤ Real.log (8 / u) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have he := Real.exp_one_lt_d9
    linarith
  have hl2 : Real.log (2 / u) ≤ Real.log (8 / u) := by
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_right (by norm_num) hu0.le
  have hml : (m : ℝ) * Real.log (8 / u) ≤ D / 2 := by linarith
  have hmD : (m : ℝ) ≤ D / 2 := by nlinarith
  have hD2 : (2 : ℝ) ≤ D := by linarith
  have hD0 : (0 : ℝ) < D := by linarith
  have hP0 : (0 : ℝ) ≤ Real.log (p : ℝ) := by linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (Real.log (p : ℝ) / D) := ⟨_, rfl⟩
  have hXpos : 0 < X := hX ▸ Real.exp_pos _
  have hXe : Real.exp 1 ≤ X := by
    rw [hX]
    exact Real.exp_le_exp.mpr ((one_le_div hD0).mpr hDp)
  have hX2 : (2 : ℝ) < X := by
    have he := Real.exp_one_gt_d9
    linarith
  have hXp : X ≤ (p : ℝ) := by
    rw [hX]
    calc Real.exp (Real.log (p : ℝ) / D) ≤ Real.exp (Real.log (p : ℝ)) :=
          Real.exp_le_exp.mpr (div_le_self hP0 (by linarith))
      _ = p := Real.exp_log hp0
  have hlogX : Real.log X = Real.log (p : ℝ) / D := by rw [hX, Real.log_exp]
  have hXu0 : 0 < X / u := div_pos hXpos hu0
  have hXu1 : 1 ≤ X / u := by
    rw [le_div_iff₀ hu0]
    linarith
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈X / u⌉₊ := ⟨_, rfl⟩
  have hK1 : X / u ≤ (K : ℝ) := hK ▸ Nat.le_ceil _
  have hK2 : (K : ℝ) < X / u + 1 := hK ▸ Nat.ceil_lt_add_one hXu0.le
  have hK0r : (0 : ℝ) < K := by linarith
  have hK0 : 0 < K := by exact_mod_cast hK0r
  have hlogK : Real.log (K : ℝ) < Real.log (p : ℝ) / D + Real.log (8 / u) := by
    have h1 : (K : ℝ) < X * (2 / u) := by
      have h0 : X * (2 / u) = X / u + X / u := by ring
      linarith
    have h2 : Real.log (K : ℝ) < Real.log (X * (2 / u)) := Real.log_lt_log hK0r h1
    rw [Real.log_mul hXpos.ne' (by positivity), hlogX] at h2
    linarith
  have hKm : (K : ℝ) ^ m < (p : ℝ) := by
    rw [← Real.log_lt_log_iff (pow_pos hK0r m) hp0, Real.log_pow]
    have h3 : (m : ℝ) * (Real.log (p : ℝ) / D) ≤ Real.log (p : ℝ) / 2 := by
      have h4 : (m : ℝ) / D ≤ 1 / 2 := by
        rw [div_le_iff₀ hD0]
        linarith
      calc (m : ℝ) * (Real.log (p : ℝ) / D) = (m : ℝ) / D * Real.log (p : ℝ) := by ring
        _ ≤ 1 / 2 * Real.log (p : ℝ) := mul_le_mul_of_nonneg_right h4 hP0
        _ = Real.log (p : ℝ) / 2 := by ring
    have hm0 : (0 : ℝ) < m := by linarith
    calc (m : ℝ) * Real.log (K : ℝ)
        < (m : ℝ) * (Real.log (p : ℝ) / D + Real.log (8 / u)) := mul_lt_mul_of_pos_left hlogK hm0
      _ = (m : ℝ) * (Real.log (p : ℝ) / D) + (m : ℝ) * Real.log (8 / u) := by ring
      _ ≤ Real.log (p : ℝ) := by linarith
  have hKF : K ^ F.card < p := by
    have h1 : K ^ m < p := by exact_mod_cast hKm
    exact lt_of_le_of_lt (Nat.pow_le_pow_right hK0 hFm) h1
  obtain ⟨d, hd, hall⟩ := dirichlet F.card K
    (fun i => ((F.equivFin.symm i : F) : ZMod p)) hK0 hKF
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ⌈X⌉₊ := ⟨_, rfl⟩
  have hL1 : X ≤ (L : ℝ) := hL ▸ Nat.le_ceil _
  have hL2 : (L : ℝ) < X + 1 := hL ▸ Nat.ceil_lt_add_one hXpos.le
  have hL3 : 3 ≤ L := by
    have h1 : (2 : ℝ) < (L : ℝ) := by linarith
    have h2 : 2 < L := by exact_mod_cast h1
    omega
  have hLp : L ≤ p := by
    rw [hL]
    exact Nat.ceil_le.mpr hXp
  have hXL : Real.exp (Real.log (p : ℝ) / D) ≤ (L : ℝ) := by
    rw [← hX]
    exact hL1
  refine ⟨L, d, hd, hL3, hXL, hLp, fun j hj s hs => ?_⟩
  have hjL : j < L := Finset.mem_range.mp hj
  have hjX : (j : ℝ) ≤ X := by
    have h1 : (j : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hjL
    linarith
  obtain ⟨r, hr, hrd⟩ := hall (F.equivFin ⟨s, hs⟩)
  simp only [Equiv.symm_apply_apply] at hrd
  have hsmall : ((j * r : ℕ) : ℝ) / (p : ℝ) < u := by
    rw [div_lt_iff₀ hp0]
    have hrK : (r : ℝ) * (K : ℝ) < (p : ℝ) := by exact_mod_cast hr
    have hXKu : X ≤ (K : ℝ) * u := by
      rwa [div_le_iff₀ hu0] at hK1
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    push_cast
    calc (j : ℝ) * (r : ℝ) ≤ X * (r : ℝ) := mul_le_mul_of_nonneg_right hjX hr0
      _ ≤ ((K : ℝ) * u) * (r : ℝ) := mul_le_mul_of_nonneg_right hXKu hr0
      _ = u * ((r : ℝ) * (K : ℝ)) := by ring
      _ < u * (p : ℝ) := mul_lt_mul_of_pos_left hrK hu0
  have hre : s * (j • d) = (j : ZMod p) * (s * d) := by
    rw [nsmul_eq_mul]
    ring
  rcases hrd with h | h
  · have he : s * (j • d) = ((j * r : ℕ) : ZMod p) := by
      rw [hre, h]
      push_cast
      ring
    rw [he]
    exact lt_of_le_of_lt (norm_toAddCircle_natCast_le _) hsmall
  · have he : s * (j • d) = -((j * r : ℕ) : ZMod p) := by
      rw [hre, h]
      push_cast
      ring
    rw [he, map_neg, norm_neg]
    exact lt_of_le_of_lt (norm_toAddCircle_natCast_le _) hsmall

end E142DirStep

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2_H1_R1.H2 :=
  E142DirStep.h2_main
