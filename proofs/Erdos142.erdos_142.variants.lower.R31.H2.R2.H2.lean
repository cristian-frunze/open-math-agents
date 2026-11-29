import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H2_R2
import Mathlib

/-!
# Step: weighted translate averaging inside `[1, N)`

For `A ⊆ [1, N]` and any weight `w` there are `B ⊆ [1, N)` and `s, t` with `B + s ⊆ A + t` and
`|A| ∑_{n < N} w n ≤ 2 N ∑_{b ∈ B} w b` (`wavg_Ico`).

Proof. For `τ < 2 N` let `W_τ = {x ∈ W : x + N = s + τ for some s ∈ S}`. Every `x ∈ W ⊆ [1, N]` lies in exactly
`|S|` of the sets `W_τ` (`fiber_card`), so their weights add up to `|S|` times the weight of `W = [1, N)` (`wa_sum`), and one
of the `2 N` translates carries at least the average (`wa`).
-/

namespace E142WAvg

open Finset

/-- For `x ∈ [1, N]` the translates `τ < 2 N` with `x + N = s + τ` for some `s ∈ S` correspond to `S`. -/
lemma fiber_card (N x : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) (hx : x ∈ Finset.Icc 1 N) :
    ((Finset.range (2 * N)).filter (fun τ => ∃ s ∈ S, x + N = s + τ)).card = S.card := by
  have hx' := Finset.mem_Icc.1 hx
  have e : (Finset.range (2 * N)).filter (fun τ => ∃ s ∈ S, x + N = s + τ)
      = S.image (fun s => x + N - s) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨-, s, hs, h⟩
      exact ⟨s, hs, by omega⟩
    · rintro ⟨s, hs, rfl⟩
      have := Finset.mem_Icc.1 (hS hs)
      exact ⟨by omega, s, hs, by omega⟩
  rw [e]
  refine Finset.card_image_of_injOn (fun s hs s' hs' h => ?_)
  have h1 := Finset.mem_Icc.1 (hS (Finset.mem_coe.1 hs))
  have h2 := Finset.mem_Icc.1 (hS (Finset.mem_coe.1 hs'))
  have h' : x + N - s = x + N - s' := h
  omega

/-- Double counting over the `2 N` translates: the weights of the sets
`W_τ = {x ∈ W : x + N = s + τ for some s ∈ S}` add up to `|S|` times the weight of `W`. -/
lemma wa_sum (N : ℕ) (S W : Finset ℕ) (w : ℕ → ℝ) (hS : S ⊆ Finset.Icc 1 N)
    (hW : W ⊆ Finset.Icc 1 N) :
    ∑ τ ∈ Finset.range (2 * N), ∑ x ∈ W.filter (fun x => ∃ s ∈ S, x + N = s + τ), w x
      = (S.card : ℝ) * ∑ x ∈ W, w x := by
  calc ∑ τ ∈ Finset.range (2 * N), ∑ x ∈ W.filter (fun x => ∃ s ∈ S, x + N = s + τ), w x
      = ∑ τ ∈ Finset.range (2 * N), ∑ x ∈ W,
          (if ∃ s ∈ S, x + N = s + τ then w x else 0) :=
        Finset.sum_congr rfl (fun τ _ => Finset.sum_filter _ _)
    _ = ∑ x ∈ W, ∑ τ ∈ Finset.range (2 * N),
          (if ∃ s ∈ S, x + N = s + τ then w x else 0) := Finset.sum_comm
    _ = ∑ x ∈ W, (S.card : ℝ) * w x := by
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, fiber_card N x S hS (hW hx), nsmul_eq_mul]
    _ = (S.card : ℝ) * ∑ x ∈ W, w x := by rw [Finset.mul_sum]

/-- Some translate carries at least the average weight. -/
lemma wa (N : ℕ) (S W : Finset ℕ) (w : ℕ → ℝ) (hN : 0 < N) (hS : S ⊆ Finset.Icc 1 N)
    (hW : W ⊆ Finset.Icc 1 N) :
    ∃ τ : ℕ, (S.card : ℝ) * ∑ x ∈ W, w x ≤
      2 * (N : ℝ) * ∑ x ∈ W.filter (fun x => ∃ s ∈ S, x + N = s + τ), w x := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := hNr.ne'
  obtain ⟨τ, -, hle⟩ : ∃ τ ∈ Finset.range (2 * N),
      (S.card : ℝ) * (∑ x ∈ W, w x) / (2 * N) ≤
        ∑ x ∈ W.filter (fun x => ∃ s ∈ S, x + N = s + τ), w x := by
    refine Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 (by omega)) ?_
    rw [wa_sum N S W w hS hW, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    apply le_of_eq
    field_simp
  rw [div_le_iff₀ (by positivity)] at hle
  exact ⟨τ, le_of_le_of_eq hle (by ring)⟩

/-- Weighted translate averaging inside a set `W ⊆ [1, N]`. -/
theorem wavg_W : ∀ (N : ℕ) (S W : Finset ℕ) (w : ℕ → ℝ), 0 < N →
    S ⊆ Finset.Icc 1 N → W ⊆ Finset.Icc 1 N → (∀ m ∈ W, 0 ≤ w m) →
    ∃ (T : Finset ℕ) (b c : ℕ), T ⊆ W ∧
      (∀ m ∈ T, ∃ x ∈ S, m + b = x + c) ∧
      S.card * (∑ m ∈ W, w m) ≤ 2 * (N : ℝ) * (∑ m ∈ T, w m) := by
  intro N S W w hN hS hW _
  obtain ⟨τ, hτ⟩ := wa N S W w hN hS hW
  exact ⟨W.filter (fun x => ∃ s ∈ S, x + N = s + τ), N, τ, Finset.filter_subset _ _,
    fun m hm => (Finset.mem_filter.1 hm).2, hτ⟩

/-- Weighted translate averaging inside `[1, N)`. -/
theorem wavg_Ico : ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N →
    ∀ w : ℕ → ℝ, (∀ n, 0 ≤ w n) →
    ∃ (B : Finset ℕ) (s t : ℕ), B ⊆ Finset.Ico 1 N ∧
      (∀ b ∈ B, ∃ a ∈ A, b + s = a + t) ∧
      (A.card : ℝ) * (∑ n ∈ Finset.Ico 1 N, w n) ≤ 2 * (N : ℝ) * ∑ b ∈ B, w b := by
  intro N A hA w _
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    have e : Finset.Ico 1 0 = (∅ : Finset ℕ) := Finset.Ico_eq_empty (by omega)
    refine ⟨∅, 0, 0, Finset.empty_subset _, fun b hb => absurd hb (Finset.notMem_empty b), ?_⟩
    rw [e]
    simp
  · have hW : Finset.Ico 1 N ⊆ Finset.Icc 1 N := fun x hx => by
      have := Finset.mem_Ico.1 hx
      exact Finset.mem_Icc.2 ⟨this.1, this.2.le⟩
    obtain ⟨τ, hτ⟩ := wa N A (Finset.Ico 1 N) w hN hA hW
    exact ⟨(Finset.Ico 1 N).filter (fun x => ∃ s ∈ A, x + N = s + τ), N, τ,
      Finset.filter_subset _ _, fun m hm => (Finset.mem_filter.1 hm).2, hτ⟩

end E142WAvg

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R2.H2 :=
  E142WAvg.wavg_Ico
