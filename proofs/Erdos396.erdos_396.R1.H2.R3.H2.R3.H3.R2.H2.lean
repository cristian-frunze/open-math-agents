import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2
import Mathlib

namespace D3R10

open Finset

/-- One telescoping step: `X/(R+1)² + X/(R+1) ≤ X/R` in floor division. -/
lemma tele_step (X R : ℕ) (hR : 0 < R) :
    X / ((R + 1) * (R + 1)) + X / (R + 1) ≤ X / R := by
  have h1 : X / ((R + 1) * (R + 1)) ≤ X / (R + 1) / R := by
    rw [Nat.div_div_eq_div_mul]
    apply Nat.div_le_div_left _ (by positivity)
    nlinarith
  have h2 : X / (R + 1) / R + X / (R + 1) = (X / (R + 1) + R * (X / (R + 1))) / R := by
    rw [Nat.add_mul_div_left _ _ hR]
  have h3 : X / (R + 1) + R * (X / (R + 1)) ≤ X := by
    have e : X / (R + 1) + R * (X / (R + 1)) = (R + 1) * (X / (R + 1)) := by ring
    rw [e]
    exact Nat.mul_div_le X (R + 1)
  calc X / ((R + 1) * (R + 1)) + X / (R + 1) ≤ X / (R + 1) / R + X / (R + 1) := by omega
    _ = (X / (R + 1) + R * (X / (R + 1))) / R := h2
    _ ≤ X / R := Nat.div_le_div_right h3

/-- Telescoping: `∑_{y < m ≤ R} X/m² + X/R ≤ X/y`. -/
lemma tele_sum (X y : ℕ) (hy : 0 < y) (R : ℕ) (hR : y ≤ R) :
    (∑ m ∈ Ioc y R, X / (m * m)) + X / R ≤ X / y := by
  induction R, hR using Nat.le_induction with
  | base => simp
  | succ R hyR ih =>
    rw [Finset.sum_Ioc_succ_top hyR]
    have := tele_step X R (by omega)
    omega

/-- At most `X/p² + 1` indices `t < X` have `p² ∣ M(t+1) - c` when `p` is coprime to `M`. -/
lemma card_T (M X p c : ℕ) (hcop : Nat.Coprime p M) (hc : c ≤ M) :
    ((range X).filter (fun t => p ^ 2 ∣ M * (t + 1) - c)).card ≤ X / (p * p) + 1 := by
  have hcop2 : Nat.Coprime (p ^ 2) M := Nat.Coprime.pow_left 2 hcop
  calc ((range X).filter (fun t => p ^ 2 ∣ M * (t + 1) - c)).card
      ≤ (range (X / (p * p) + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun t => t / p ^ 2)
        · intro t ht
          simp only [Finset.coe_filter, Finset.mem_range, Finset.coe_range, Set.mem_Iio] at ht ⊢
          rw [← sq]
          have := Nat.div_le_div_right (c := p ^ 2) ht.1.le
          omega
        · intro t ht t' ht' he
          simp only [Finset.coe_filter, Finset.mem_range] at ht ht' he
          have hle : c ≤ M * (t + 1) := le_trans hc (Nat.le_mul_of_pos_right M (Nat.succ_pos t))
          have hle' : c ≤ M * (t' + 1) := le_trans hc (Nat.le_mul_of_pos_right M (Nat.succ_pos t'))
          have h1 : c ≡ M * (t + 1) [MOD p ^ 2] := (Nat.modEq_iff_dvd' hle).2 ht.2
          have h2 : c ≡ M * (t' + 1) [MOD p ^ 2] := (Nat.modEq_iff_dvd' hle').2 ht'.2
          have h3 : t + 1 ≡ t' + 1 [MOD p ^ 2] :=
            Nat.ModEq.cancel_left_of_coprime hcop2 (h1.symm.trans h2)
          have h4 : t ≡ t' [MOD p ^ 2] := Nat.ModEq.add_right_cancel' 1 h3
          have e1 := Nat.div_add_mod t (p ^ 2)
          have e2 := Nat.div_add_mod t' (p ^ 2)
          unfold Nat.ModEq at h4
          rw [← e1, ← e2, he, h4]
    _ = X / (p * p) + 1 := Finset.card_range _

end D3R10

open Finset D3R10 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2.H2 := by
  intro k y hk hy
  have hfac : y ≤ y.factorial := Nat.self_le_factorial y
  have hMy : y * y ≤ y.factorial ^ 2 := by rw [sq]; exact Nat.mul_le_mul hfac hfac
  have hM2 : k + 2 ≤ y.factorial ^ 2 := by nlinarith
  refine ⟨y.factorial ^ 2 * y * y, fun X hX => ?_⟩
  refine ⟨(range (k + 1)).biUnion (fun i => ((Ioc y (Nat.sqrt (y.factorial ^ 2 * X))).filter Nat.Prime).biUnion
    (fun p => (range X).filter (fun t => p ^ 2 ∣ y.factorial ^ 2 * (t + 1) - (1 + i)))), ?_, ?_⟩
  · have hyX : y * y ≤ X := by nlinarith
    have hR2 := Nat.sqrt_le (y.factorial ^ 2 * X)
    have hyR : y * Nat.sqrt (y.factorial ^ 2 * X) ≤ X := by
      apply Nat.mul_self_le_mul_self_iff.1
      calc y * Nat.sqrt (y.factorial ^ 2 * X) * (y * Nat.sqrt (y.factorial ^ 2 * X))
          = (y * y) * (Nat.sqrt (y.factorial ^ 2 * X) * Nat.sqrt (y.factorial ^ 2 * X)) := by ring
        _ ≤ (y * y) * (y.factorial ^ 2 * X) := Nat.mul_le_mul_left _ hR2
        _ = (y.factorial ^ 2 * y * y) * X := by ring
        _ ≤ X * X := Nat.mul_le_mul_right _ hX
    have hyleR : y ≤ Nat.sqrt (y.factorial ^ 2 * X) := by
      apply Nat.le_sqrt.2
      nlinarith
    have hS : y * (∑ m ∈ Ioc y (Nat.sqrt (y.factorial ^ 2 * X)), X / (m * m)) ≤ X := by
      have h1 := tele_sum X y (by omega) _ hyleR
      calc y * (∑ m ∈ Ioc y (Nat.sqrt (y.factorial ^ 2 * X)), X / (m * m))
          ≤ y * (X / y) := Nat.mul_le_mul_left _ (le_trans (Nat.le_add_right _ _) h1)
        _ ≤ X := Nat.mul_div_le X y
    have hTp : ∀ i ∈ range (k + 1), ∀ p ∈ (Ioc y (Nat.sqrt (y.factorial ^ 2 * X))).filter Nat.Prime,
        ((range X).filter (fun t => p ^ 2 ∣ y.factorial ^ 2 * (t + 1) - (1 + i))).card
          ≤ X / (p * p) + 1 := by
      intro i hi p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hp hi
      apply card_T
      · apply Nat.Coprime.pow_right 2
        apply (Nat.Prime.coprime_iff_not_dvd hp.2).2
        intro h
        have := (Nat.Prime.dvd_factorial hp.2).1 h
        omega
      · omega
    have hinner : ∀ i ∈ range (k + 1),
        ∑ p ∈ (Ioc y (Nat.sqrt (y.factorial ^ 2 * X))).filter Nat.Prime,
          ((range X).filter (fun t => p ^ 2 ∣ y.factorial ^ 2 * (t + 1) - (1 + i))).card
          ≤ (∑ m ∈ Ioc y (Nat.sqrt (y.factorial ^ 2 * X)), X / (m * m))
            + Nat.sqrt (y.factorial ^ 2 * X) := by
      intro i hi
      calc ∑ p ∈ (Ioc y (Nat.sqrt (y.factorial ^ 2 * X))).filter Nat.Prime,
            ((range X).filter (fun t => p ^ 2 ∣ y.factorial ^ 2 * (t + 1) - (1 + i))).card
          ≤ ∑ p ∈ (Ioc y (Nat.sqrt (y.factorial ^ 2 * X))).filter Nat.Prime, (X / (p * p) + 1) :=
            Finset.sum_le_sum (hTp i hi)
        _ ≤ ∑ m ∈ Ioc y (Nat.sqrt (y.factorial ^ 2 * X)), (X / (m * m) + 1) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = (∑ m ∈ Ioc y (Nat.sqrt (y.factorial ^ 2 * X)), X / (m * m))
              + (Nat.sqrt (y.factorial ^ 2 * X) - y) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc, smul_eq_mul, mul_one]
        _ ≤ _ := by omega
    have htot := (Finset.card_biUnion_le).trans
      (Finset.sum_le_sum fun i hi => (Finset.card_biUnion_le).trans (hinner i hi))
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at htot
    calc y * _ ≤ y * ((k + 1) * ((∑ m ∈ Ioc y (Nat.sqrt (y.factorial ^ 2 * X)), X / (m * m))
            + Nat.sqrt (y.factorial ^ 2 * X))) := Nat.mul_le_mul_left _ htot
      _ = (k + 1) * (y * (∑ m ∈ Ioc y (Nat.sqrt (y.factorial ^ 2 * X)), X / (m * m))
            + y * Nat.sqrt (y.factorial ^ 2 * X)) := by ring
      _ ≤ (k + 1) * (X + X) := Nat.mul_le_mul_left _ (Nat.add_le_add hS hyR)
      _ = 2 * (k + 1) * X := by ring
  · intro t ht
    dsimp only
    intro p hp hyp i hi hd
    rw [Nat.sub_sub] at hd
    have hpos : 0 < y.factorial ^ 2 * (t + 1) - (1 + i) := by
      have : y.factorial ^ 2 ≤ y.factorial ^ 2 * (t + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hp2 : p * p ≤ y.factorial ^ 2 * X := by
      have h1 := Nat.le_of_dvd hpos hd
      have h2 : y.factorial ^ 2 * (t + 1) ≤ y.factorial ^ 2 * X := Nat.mul_le_mul_left _ ht
      rw [sq] at h1
      omega
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (by omega), Finset.mem_biUnion.2
      ⟨p, Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hyp, Nat.le_sqrt.2 hp2⟩, hp⟩,
        Finset.mem_filter.2 ⟨Finset.mem_range.2 ht, hd⟩⟩⟩
