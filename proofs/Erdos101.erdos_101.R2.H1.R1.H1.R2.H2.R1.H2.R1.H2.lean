import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R1.H2 := by
  classical
  intro E S T i j G δ hS hsum
  have hne : (S ×ˢ S).Nonempty := by
    have h0 : S.Nonempty := Finset.card_pos.mp hS
    exact h0.product h0
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le hne
    (f := fun _ => δ * (S.card : ℝ) ^ 2)
    (g := fun a => ((T.filter fun e => G a.1 a.2 ≠ 0 ∧ G (i e) a.2 ≠ 0 ∧ G a.1 (j e) ≠ 0 ∧
        G (i e) (j e) * G a.1 a.2 = G (i e) a.2 * G a.1 (j e)).card : ℝ)) (by
      rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]
      calc ((S.card * S.card : ℕ) : ℝ) * (δ * (S.card : ℝ) ^ 2) = δ * (S.card : ℝ) ^ 4 := by
            push_cast; ring
        _ ≤ _ := hsum)
  refine ⟨T.filter fun e => G a.1 a.2 ≠ 0 ∧ G (i e) a.2 ≠ 0 ∧ G a.1 (j e) ≠ 0 ∧
        G (i e) (j e) * G a.1 a.2 = G (i e) a.2 * G a.1 (j e),
    Finset.filter_subset _ _, ?_, ?_⟩
  · exact hle
  · refine ⟨fun p => if h : G p a.2 ≠ 0 then Units.mk0 _ h else 1,
      fun q => if h : G a.1 q ≠ 0 then
        (if h' : G a.1 a.2 ≠ 0 then Units.mk0 _ h' else 1) / Units.mk0 _ h else 1, ?_⟩
    intro e he
    obtain ⟨-, h1, h2, h3, h4⟩ := Finset.mem_filter.mp he
    simp only [dif_pos h1, dif_pos h2, dif_pos h3, Units.val_div_eq_div_val, Units.val_mk0]
    field_simp
    linarith [h4]
