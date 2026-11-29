import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R2
import Mathlib

/-!
# Step H1: a dense subset of `{1, …, N}` contains a `k × k` sumset with distinct sums

For `k ≥ 11` (any `k` works), `p > 0` and all large `N`, every `A ⊆ {1, …, N}` with more than `N / (log N)^p`
elements contains `B + C` with `|B| = |C| = k` and `|B + C| = k²` (`E142Grid.grid`).

Proof: a double pigeonhole over windows of length `M = ⌈2 k (log N)^p⌉ + 1` (`grid_core`), and
`(4 k (log N)^p)^(k + 2) < N` for large `N` (`ev`).
-/

namespace E142Grid

open scoped Pointwise

/-- The combinatorial core. Cut `{1, …, N}` into windows of length `M` (`x ↦ x / M`); the pattern of a window
is the set of offsets `x % M` of the points of `A` in it. If `A` has more than
`(M choose k) (k - 1) M + (N / M + 1) k` points, then more than `(M choose k) (k - 1)` windows contain at
least `k` points of `A`; choose `k` offsets in each of them; by the pigeonhole principle `k` windows get the
same set `B` of offsets. With `C` the left ends `j M` of those windows, `B + C ⊆ A` and all the `k²` sums are
distinct because `B ⊆ {0, …, M - 1}` and `C ⊆ M ℕ`. -/
theorem grid_core (k N M : ℕ) (A : Finset ℕ) (hM : 0 < M) (hA : A ⊆ Finset.Icc 1 N)
    (hbig : M.choose k * (k - 1) * M + (N / M + 1) * k < A.card) :
    ∃ B C : Finset ℕ, B.card = k ∧ C.card = k ∧ (B + C).card = k * k ∧ B + C ⊆ A := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : ℕ → Finset ℕ,
      ∀ j, f j = (A.filter (fun x => x / M = j)).image (fun x => x % M) := ⟨_, fun _ => rfl⟩
  have hfcard : ∀ j, (f j).card = (A.filter (fun x => x / M = j)).card := by
    intro j
    rw [hf j]
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
    have hy' := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
    have hxy' : x % M = y % M := hxy
    calc x = M * (x / M) + x % M := (Nat.div_add_mod x M).symm
      _ = M * (y / M) + y % M := by rw [hx', hy', hxy']
      _ = y := Nat.div_add_mod y M
  have hfsub : ∀ j, f j ⊆ Finset.range M := by
    intro j b hb
    rw [hf j] at hb
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hb
    exact Finset.mem_range.2 (Nat.mod_lt _ hM)
  have hfA : ∀ j, ∀ b ∈ f j, b + j * M ∈ A := by
    intro j b hb
    rw [hf j] at hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨hxA, hxj⟩ := Finset.mem_filter.1 hx
    show x % M + j * M ∈ A
    rw [← hxj, Nat.mod_add_div']
    exact hxA
  obtain ⟨G, hG⟩ : ∃ G : Finset ℕ,
      G = (Finset.range (N / M + 1)).filter (fun j => k ≤ (f j).card) := ⟨_, rfl⟩
  have hcount : A.card ≤ G.card * M + (N / M + 1) * k := by
    have h1 : A.card = ∑ j ∈ Finset.range (N / M + 1), (A.filter (fun x => x / M = j)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro x hx
      have := Finset.mem_Icc.1 (hA hx)
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right this.2))
    rw [h1]
    have h2 : ∀ j ∈ Finset.range (N / M + 1),
        (A.filter (fun x => x / M = j)).card ≤ (if k ≤ (f j).card then M else 0) + k := by
      intro j _
      rw [← hfcard]
      have := Finset.card_le_card (hfsub j)
      rw [Finset.card_range] at this
      split_ifs with h
      · omega
      · omega
    calc ∑ j ∈ Finset.range (N / M + 1), (A.filter (fun x => x / M = j)).card
        ≤ ∑ j ∈ Finset.range (N / M + 1), ((if k ≤ (f j).card then M else 0) + k) :=
          Finset.sum_le_sum h2
      _ = G.card * M + (N / M + 1) * k := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← hG, Finset.sum_const, Finset.sum_const,
            smul_eq_mul, smul_eq_mul, Finset.card_range]
  have hGbig : M.choose k * (k - 1) < G.card := by
    by_contra h
    have h' : G.card ≤ M.choose k * (k - 1) := not_lt.1 h
    have := Nat.mul_le_mul_right M h'
    omega
  have hg : ∀ j, ∃ t : Finset ℕ, t ⊆ f j ∧ (j ∈ G → t.card = k) := by
    intro j
    by_cases hj : j ∈ G
    · have hj' := hj
      rw [hG] at hj'
      obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.1 hj').2
      exact ⟨t, ht, fun _ => htc⟩
    · exact ⟨∅, Finset.empty_subset _, fun h => absurd h hj⟩
  choose g hg using hg
  have hmaps : ∀ j ∈ G, g j ∈ (Finset.range M).powersetCard k := by
    intro j hj
    exact Finset.mem_powersetCard.2 ⟨(hg j).1.trans (hfsub j), (hg j).2 hj⟩
  have hcardP : ((Finset.range M).powersetCard k).card * (k - 1) < G.card := by
    rw [Finset.card_powersetCard, Finset.card_range]
    exact hGbig
  obtain ⟨B, hB, hBfib⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcardP
  obtain ⟨J, hJsub, hJcard⟩ :=
    Finset.exists_subset_card_eq (show k ≤ (G.filter (fun j => g j = B)).card by omega)
  have hBc : B.card = k := (Finset.mem_powersetCard.1 hB).2
  have hBM : ∀ b ∈ B, b < M := fun b hb => Finset.mem_range.1 ((Finset.mem_powersetCard.1 hB).1 hb)
  have hJ : ∀ j ∈ J, j ∈ G ∧ g j = B := fun j hj => Finset.mem_filter.1 (hJsub hj)
  obtain ⟨C, hC⟩ : ∃ C : Finset ℕ, C = J.image (fun j => j * M) := ⟨_, rfl⟩
  have hCc : C.card = k := by
    rw [hC, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_right hM h), hJcard]
  have hCmem : ∀ c ∈ C, ∃ j ∈ J, j * M = c := by
    intro c hc
    rw [hC] at hc
    exact Finset.mem_image.1 hc
  refine ⟨B, C, hBc, hCc, ?_, ?_⟩
  · rw [Finset.card_add_iff.2, hBc, hCc]
    rintro ⟨b, c⟩ hbc ⟨b', c'⟩ hbc' h
    have h1 : b ∈ B ∧ c ∈ C := by simpa using hbc
    have h2 : b' ∈ B ∧ c' ∈ C := by simpa using hbc'
    obtain ⟨j, _, hj⟩ := hCmem c h1.2
    obtain ⟨j', _, hj'⟩ := hCmem c' h2.2
    have hb := hBM b h1.1
    have hb' := hBM b' h2.1
    have h' : b + c = b' + c' := h
    have e1 : (b + j * M) % M = b := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
    have e2 : (b' + j' * M) % M = b' := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb']
    have hbb : b = b' := by rw [← e1, ← e2, hj, hj', h']
    have hcc : c = c' := by omega
    rw [hbb, hcc]
  · intro x hx
    obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 hx
    obtain ⟨j, hj, rfl⟩ := hCmem c hc
    have hjG := hJ j hj
    have hbf : b ∈ f j := (hg j).1 (by rw [hjG.2]; exact hb)
    exact hfA j b hbf

/-- A power of `log N` is eventually below `N`. -/
lemma ev (k : ℕ) (p : ℝ) : ∀ᶠ N : ℕ in Filter.atTop,
    (4 * (k : ℝ) * Real.log (N : ℝ) ^ p) ^ (k + 2) < N ∧ 1 ≤ Real.log (N : ℝ) ∧ 0 < N := by
  have hc : (0 : ℝ) < 1 / (2 * (4 * (k : ℝ) + 1) ^ (k + 2)) := by positivity
  have h1 := (isLittleO_log_rpow_rpow_atTop (p * ((k + 2 : ℕ) : ℝ)) one_pos).def hc
  have h2 := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [h2.eventually h1, h2.eventually (Filter.eventually_ge_atTop (Real.exp 1)),
    Filter.eventually_gt_atTop 0] with N hN hNe hN0
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hlog : 1 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNr]
    exact hNe
  refine ⟨?_, hlog, hN0⟩
  have hlog0 : 0 ≤ Real.log (N : ℝ) := by linarith
  have e1 : Real.log (N : ℝ) ^ (p * ((k + 2 : ℕ) : ℝ)) = (Real.log (N : ℝ) ^ p) ^ (k + 2) := by
    rw [Real.rpow_mul hlog0, Real.rpow_natCast]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0 _), Real.norm_of_nonneg (Real.rpow_nonneg hNr.le _),
    Real.rpow_one, e1] at hN
  rw [mul_pow]
  have h4 : (4 * (k : ℝ)) ^ (k + 2) ≤ (4 * (k : ℝ) + 1) ^ (k + 2) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h5 : (0 : ℝ) < (4 * (k : ℝ) + 1) ^ (k + 2) := by positivity
  have h6 : (0 : ℝ) ≤ (Real.log (N : ℝ) ^ p) ^ (k + 2) := pow_nonneg (Real.rpow_nonneg hlog0 _) _
  calc (4 * (k : ℝ)) ^ (k + 2) * (Real.log (N : ℝ) ^ p) ^ (k + 2)
      ≤ (4 * (k : ℝ) + 1) ^ (k + 2) * (1 / (2 * (4 * (k : ℝ) + 1) ^ (k + 2)) * N) :=
        mul_le_mul h4 hN h6 h5.le
    _ = N / 2 := by field_simp
    _ < N := by linarith

/-- The step: a subset of `{1, …, N}` of density above `1 / (log N)^p` contains a sumset `B + C` with
`|B| = |C| = k` and `k²` distinct sums, once `N` is large. Windows of length `M = ⌈2 k (log N)^p⌉ + 1`. -/
theorem grid : ∀ k : ℕ, 11 ≤ k → ∀ p : ℝ, 0 < p → ∀ᶠ N : ℕ in Filter.atTop, ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N → (N : ℝ) / Real.log (N : ℝ) ^ p < A.card →
    ∃ B C : Finset ℕ, B.card = k ∧ C.card = k ∧ (B + C).card = k * k ∧ B + C ⊆ A := by
  intro k hk p hp
  filter_upwards [ev k p] with N hev A hA hcard
  obtain ⟨hN1, hN2, hN0⟩ := hev
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (N : ℝ) ^ p := ⟨_, rfl⟩
  rw [← hL] at hN1 hcard
  have hL1 : 1 ≤ L := by
    rw [hL]
    exact Real.one_le_rpow hN2 hp.le
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈2 * (k : ℝ) * L⌉₊ + 1 := ⟨_, rfl⟩
  have hkr : (11 : ℝ) ≤ k := by exact_mod_cast hk
  have hkL : (11 : ℝ) ≤ k * L := by nlinarith
  have hM1 : 2 * (k : ℝ) * L ≤ M := by
    rw [hM]
    push_cast
    have := Nat.le_ceil (2 * (k : ℝ) * L)
    linarith
  have hM2 : (M : ℝ) ≤ 4 * k * L := by
    rw [hM]
    push_cast
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * (k : ℝ) * L by positivity)
    linarith
  have hMpos : 0 < M := by
    rw [hM]
    omega
  apply grid_core k N M A hMpos hA
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hL0 : (0 : ℝ) < L := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hch : ((M.choose k : ℕ) : ℝ) ≤ (M : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow M k
  have hk1 : (((k - 1 : ℕ)) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
  have hdiv : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / M := Nat.cast_div_le
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (4 * (k : ℝ) * L) ^ (k + 1) := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by
    rw [hX]
    exact one_le_pow₀ (by linarith)
  have hA1 : ((M.choose k : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * M ≤ k * X := by
    have h : ((M.choose k : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * M ≤ (M : ℝ) ^ k * k * M := by gcongr
    have e : (M : ℝ) ^ k * k * M = k * (M : ℝ) ^ (k + 1) := by ring
    have h3 : (M : ℝ) ^ (k + 1) ≤ X := by
      rw [hX]
      exact pow_le_pow_left₀ hMr.le hM2 _
    rw [e] at h
    exact h.trans (mul_le_mul_of_nonneg_left h3 hk0.le)
  have hA4 : ((N / M : ℕ) : ℝ) * k ≤ N / (2 * L) := by
    have h : ((N / M : ℕ) : ℝ) * k ≤ (N : ℝ) / M * k := by gcongr
    refine h.trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hMr (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hM1 hNr.le]
  have hA5 : (4 * (k : ℝ) * L) * X < N := by
    rw [hX, ← pow_succ']
    exact hN1
  have hA6 : 2 * (k : ℝ) * X ≤ N / (2 * L) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hA7 : (N : ℝ) / L = N / (2 * L) + N / (2 * L) := by
    field_simp
    ring
  have hA8 : (k : ℝ) ≤ k * X := le_mul_of_one_le_right hk0.le hX1
  have h2 : ((M.choose k * (k - 1) * M + (N / M + 1) * k : ℕ) : ℝ) < (A.card : ℝ) := by
    push_cast
    have e : (((N / M : ℕ) : ℝ) + 1) * k = ((N / M : ℕ) : ℝ) * k + k := by ring
    rw [e]
    linarith
  exact_mod_cast h2

end E142Grid

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R2.H1 :=
  E142Grid.grid
