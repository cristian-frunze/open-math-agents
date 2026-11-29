import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R4
import Mathlib

/-!
# Affine normalization of a subset of `ZMod p` (step `H1`)

A subset `A` of `ZMod p`, `p` prime, with two distinct elements `a`, `b` is mapped by the affine bijection
`x ↦ (x - a) / (b - a)` onto a set `A'` of the same size containing `0` and `1`. The map
`(u, d) ↦ ((u - a) / (b - a), d / (b - a))` is a bijection between the ordered `k`-term progressions in `A` and
those in `A'`, so both sets have the same number of them.
-/

namespace E142Affine

open Finset Real

theorem h1_main : ∀ (k p : ℕ) (hp : p.Prime), letI : NeZero p := ⟨hp.ne_zero⟩
    ∀ A : Finset (ZMod p), 2 ≤ A.card →
      ∃ A' : Finset (ZMod p), A'.card = A.card ∧ (0 : ZMod p) ∈ A' ∧ (1 : ZMod p) ∈ A' ∧
        (univ.filter fun u : ZMod p × ZMod p =>
          ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A').card =
        (univ.filter fun u : ZMod p × ZMod p =>
          ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A).card := by
  intro k p hp
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact p.Prime := ⟨hp⟩
  intro A hA
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  have hne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  obtain ⟨c, hc⟩ : ∃ c : ZMod p, (b - a) * c = 1 := ⟨(b - a)⁻¹, mul_inv_cancel₀ hne⟩
  have hc' : c * (b - a) = 1 := by
    rw [mul_comm]
    exact hc
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, mul_zero] at hc
    exact zero_ne_one hc
  have hback : ∀ z : ZMod p, (z - a) * c * (b - a) + a = z := by
    intro z
    rw [mul_assoc, hc', mul_one, sub_add_cancel]
  have hinj : Function.Injective (fun x : ZMod p => (x - a) * c) := by
    intro x y hxy
    have h1 : (x - a) * c = (y - a) * c := hxy
    calc x = (x - a) * c * (b - a) + a := (hback x).symm
      _ = (y - a) * c * (b - a) + a := by rw [h1]
      _ = y := hback y
  refine ⟨A.image (fun x => (x - a) * c), Finset.card_image_of_injective _ hinj, ?_, ?_, ?_⟩
  · refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
    show (a - a) * c = 0
    rw [sub_self, zero_mul]
  · exact Finset.mem_image.mpr ⟨b, hb, hc⟩
  · symm
    refine Finset.card_bij (fun u _ => ((u.1 - a) * c, u.2 * c)) ?_ ?_ ?_
    · intro u hu
      have hu' := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
      refine Finset.mem_image.mpr ⟨u.1 + (i.val : ZMod p) * u.2, hu' i, ?_⟩
      show (u.1 + (i.val : ZMod p) * u.2 - a) * c = (u.1 - a) * c + (i.val : ZMod p) * (u.2 * c)
      ring
    · intro u _ v _ h
      have h1 : (u.1 - a) * c = (v.1 - a) * c := congrArg Prod.fst h
      have h2 : u.2 * c = v.2 * c := congrArg Prod.snd h
      exact Prod.ext (hinj h1) (mul_right_cancel₀ hc0 h2)
    · intro v hv
      have hv' := (Finset.mem_filter.mp hv).2
      refine ⟨(v.1 * (b - a) + a, v.2 * (b - a)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩, ?_⟩
      · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (hv' i)
        have hxe' : (x - a) * c = v.1 + (i.val : ZMod p) * v.2 := hxe
        have e : v.1 * (b - a) + a + (i.val : ZMod p) * (v.2 * (b - a)) = x := by
          have e1 : v.1 * (b - a) + a + (i.val : ZMod p) * (v.2 * (b - a)) =
              (v.1 + (i.val : ZMod p) * v.2) * (b - a) + a := by ring
          rw [e1, ← hxe']
          exact hback x
        show v.1 * (b - a) + a + (i.val : ZMod p) * (v.2 * (b - a)) ∈ A
        rw [e]
        exact hx
      · have e1 : (v.1 * (b - a) + a - a) * c = v.1 := by
          rw [add_sub_cancel_right, mul_assoc, hc, mul_one]
        have e2 : v.2 * (b - a) * c = v.2 := by
          rw [mul_assoc, hc, mul_one]
        exact Prod.ext e1 e2

end E142Affine

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R4.H1 :=
  E142Affine.h1_main
