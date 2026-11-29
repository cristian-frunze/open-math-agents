import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H3_R2
import Mathlib
-- This file is this fleet's own proof of step Erdos142.erdos_142.variants.lower.R40.H4.R1.H2, with the import and the name of
-- the hypothesis changed: step Erdos142.erdos_142.variants.lower.R13.H3.R2.H2 has the same statement.

/-!
# Step H2: Olivier's theorem

A nonnegative antitone summable sequence `f` satisfies `n f n → 0`.

Proof. The tails `∑' k, f (k + m)` tend to `0`. For `n ≥ 2 N₀` put `m = n / 2`: the `n - m ≥ n / 2` terms
`f m, ..., f (n - 1)` are each at least `f n`, so `(n / 2) f n` is at most the tail at `m`, which is below `ε / 2`.

This proof was written by this fleet (lane e142-fresh-c) from the statement.
-/

namespace E142Olivier

open Filter
open scoped Topology

theorem olivier : ∀ f : ℕ → ℝ, (∀ n, 0 ≤ f n) → Antitone f → Summable f →
    Tendsto (fun n : ℕ => (n : ℝ) * f n) atTop (𝓝 0) := by
  intro f hf0 hanti hsum
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail := tendsto_sum_nat_add f
  rw [Metric.tendsto_atTop] at htail
  obtain ⟨N₀, hN₀⟩ := htail (ε / 2) (by linarith)
  refine ⟨2 * N₀, fun n hn => ?_⟩
  have hm : N₀ ≤ n / 2 := by omega
  have h1 := hN₀ (n / 2) hm
  have hs : Summable (fun k => f (k + n / 2)) := (summable_nat_add_iff (n / 2)).mpr hsum
  have h5 : |∑' k, f (k + n / 2)| = ∑' k, f (k + n / 2) := abs_of_nonneg (tsum_nonneg (fun k => hf0 _))
  rw [Real.dist_eq, sub_zero, h5] at h1
  have h2 : ∑ k ∈ Finset.range (n - n / 2), f (k + n / 2) ≤ ∑' k, f (k + n / 2) :=
    hs.sum_le_tsum _ (fun k _ => hf0 _)
  have h3 : ((n - n / 2 : ℕ) : ℝ) * f n ≤ ∑ k ∈ Finset.range (n - n / 2), f (k + n / 2) := by
    calc ((n - n / 2 : ℕ) : ℝ) * f n = ∑ _k ∈ Finset.range (n - n / 2), f n := by simp
      _ ≤ ∑ k ∈ Finset.range (n - n / 2), f (k + n / 2) :=
          Finset.sum_le_sum (fun k hk => hanti (by have := Finset.mem_range.mp hk; omega))
  have h4 : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by
    have : n ≤ 2 * (n - n / 2) := by omega
    exact_mod_cast this
  have h6 := mul_le_mul_of_nonneg_right h4 (hf0 n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (hf0 n))]
  linarith

end E142Olivier

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R2.H2 :=
  E142Olivier.olivier
