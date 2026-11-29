import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R3
import Mathlib

/-!
# Step H1: a set without a `k`-term progression has at most `(k - 1)(N + k - 1) / k` elements in `{1, …, N}`

Each block `{j k + 1, …, j k + k}` of `k` consecutive integers misses a point of `S` (else it is a progression with
difference 1), and `{1, …, N}` meets at most `(N - 1) / k + 1` blocks (`E142Block.block`).
-/

namespace E142Block

/-- A set without `k` consecutive elements has at most `k - 1` elements in each of the blocks
`{j k + 1, …, j k + k}`; `{1, …, N}` meets at most `(N - 1) / k + 1` of them. -/
theorem block : ∀ (k N : ℕ) (S : Finset ℕ), 2 ≤ k → S ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) → k * S.card ≤ (k - 1) * (N + k - 1) := by
  intro k N S hk hS hno
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have h := Finset.card_le_card hS
    rw [Nat.card_Icc] at h
    have h0 : S.card = 0 := by omega
    rw [h0, Nat.mul_zero]
    exact Nat.zero_le _
  have hfib : ∀ j, (S.filter (fun x => (x - 1) / k = j)).card ≤ k - 1 := by
    intro j
    by_contra h
    have hsub : S.filter (fun x => (x - 1) / k = j) ⊆ Finset.Icc (j * k + 1) (j * k + k) := by
      intro x hx
      obtain ⟨hxS, hxj⟩ := Finset.mem_filter.1 hx
      have h1 := Finset.mem_Icc.1 (hS hxS)
      have h2 := Nat.div_add_mod (x - 1) k
      have h3 := Nat.mod_lt (x - 1) (by omega : 0 < k)
      rw [hxj, Nat.mul_comm k j] at h2
      rw [Finset.mem_Icc]
      constructor <;> omega
    have hcardI : (Finset.Icc (j * k + 1) (j * k + k)).card = k := by
      rw [Nat.card_Icc]
      omega
    have heq : S.filter (fun x => (x - 1) / k = j) = Finset.Icc (j * k + 1) (j * k + k) := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [hcardI]
      omega
    apply hno
    refine ⟨j * k + 1, 1, one_pos, fun i hi => ?_⟩
    have hmem : j * k + 1 + i * 1 ∈ Finset.Icc (j * k + 1) (j * k + k) :=
      Finset.mem_Icc.2 ⟨by omega, by omega⟩
    rw [← heq] at hmem
    exact (Finset.mem_filter.1 hmem).1
  have h1 : S.card = ∑ j ∈ Finset.range ((N - 1) / k + 1), (S.filter (fun x => (x - 1) / k = j)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro x hx
    have := Finset.mem_Icc.1 (hS hx)
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  have h2 : S.card ≤ ((N - 1) / k + 1) * (k - 1) := by
    rw [h1]
    calc ∑ j ∈ Finset.range ((N - 1) / k + 1), (S.filter (fun x => (x - 1) / k = j)).card
        ≤ ∑ j ∈ Finset.range ((N - 1) / k + 1), (k - 1) := Finset.sum_le_sum (fun j _ => hfib j)
      _ = ((N - 1) / k + 1) * (k - 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h3 : k * ((N - 1) / k) ≤ N - 1 := Nat.mul_div_le (N - 1) k
  calc k * S.card ≤ k * (((N - 1) / k + 1) * (k - 1)) := Nat.mul_le_mul_left _ h2
    _ = (k * ((N - 1) / k) + k) * (k - 1) := by ring
    _ ≤ (N - 1 + k) * (k - 1) := Nat.mul_le_mul_right _ (by omega)
    _ = (k - 1) * (N + k - 1) := by
        have e : N - 1 + k = N + k - 1 := by omega
        rw [e, Nat.mul_comm]

end E142Block

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R3.H1 :=
  E142Block.block
