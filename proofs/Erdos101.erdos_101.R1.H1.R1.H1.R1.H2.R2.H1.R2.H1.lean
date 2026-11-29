import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R2
import Mathlib

namespace D3R16

open scoped Classical

variable {α β ι : Type} (key : α → β) (w : ι → Fin 4 → α)

/-- Weight of a request: two to the number of its positions whose key fiber in `T`
has at most one element. It is 16 when every fiber is a singleton and at least 1. -/
noncomputable def wt (T : Finset α) (e : ι) : ℕ :=
  2 ^ (Finset.univ.filter
    (fun j : Fin 4 => (T.filter (fun t => key t = key (w e j))).card ≤ 1)).card

lemma wt_pos (T : Finset α) (e : ι) : 1 ≤ wt key w T e := Nat.one_le_two_pow

lemma fiber_eq {T : Finset α} {a b t : α}
    (hfib : (T.filter (fun s => key s = key a)).card ≤ 2)
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) (hkb : key b = key a)
    (ht : t ∈ T) (hkt : key t = key a) : t = a ∨ t = b := by
  by_contra h
  push Not at h
  have hsub : ({a, b, t} : Finset α) ⊆ T.filter (fun s => key s = key a) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨ha, rfl⟩
    · exact Finset.mem_filter.mpr ⟨hb, hkb⟩
    · exact Finset.mem_filter.mpr ⟨ht, hkt⟩
  have h3 : ({a, b, t} : Finset α).card = 3 :=
    Finset.card_eq_three.mpr ⟨a, b, t, hab, fun h' => h.1 h'.symm, fun h' => h.2 h'.symm, rfl⟩
  have := Finset.card_le_card hsub
  omega

lemma filter_erase_eq {T : Finset α} {b : α} {c : β} (h : key b ≠ c) :
    (T.erase b).filter (fun t => key t = c) = T.filter (fun t => key t = c) := by
  rw [Finset.filter_erase]
  exact Finset.erase_eq_of_notMem (fun hm => h (Finset.mem_filter.mp hm).2)

lemma same {T : Finset α} {b : α} {e : ι} (h : ∀ j, key (w e j) ≠ key b) :
    wt key w (T.erase b) e = wt key w T e := by
  have hj : ∀ j, (T.erase b).filter (fun t => key t = key (w e j)) =
      T.filter (fun t => key t = key (w e j)) :=
    fun j => filter_erase_eq key (fun h' => h j h'.symm)
  simp only [wt, hj]

lemma double {T : Finset α} {a b : α} (hfib : ∀ k, (T.filter (fun t => key t = k)).card ≤ 2)
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) (hkab : key a = key b) {e : ι}
    (hinj : Function.Injective (fun j => key (w e j))) {j0 : Fin 4} (hj0 : w e j0 = a) :
    wt key w (T.erase b) e = 2 * wt key w T e := by
  have hnot : j0 ∉ Finset.univ.filter
      (fun j : Fin 4 => (T.filter (fun t => key t = key (w e j))).card ≤ 1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, hj0]
    exact Finset.one_lt_card.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩, b,
      Finset.mem_filter.mpr ⟨hb, hkab.symm⟩, hab⟩
  have hins : Finset.univ.filter
      (fun j : Fin 4 => ((T.erase b).filter (fun t => key t = key (w e j))).card ≤ 1) =
      insert j0 (Finset.univ.filter
        (fun j : Fin 4 => (T.filter (fun t => key t = key (w e j))).card ≤ 1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hj : j = j0
    · subst hj
      simp only [true_or, iff_true, hj0]
      apply Finset.card_le_one.mpr
      intro x hx y hy
      rw [Finset.mem_filter, Finset.mem_erase] at hx hy
      have hx' := (fiber_eq key (hfib (key a)) ha hb hab hkab.symm hx.1.2 hx.2).resolve_right hx.1.1
      have hy' := (fiber_eq key (hfib (key a)) ha hb hab hkab.symm hy.1.2 hy.2).resolve_right hy.1.1
      rw [hx', hy']
    · simp only [hj, false_or]
      rw [filter_erase_eq key]
      intro h
      apply hj
      apply hinj
      show key (w e j) = key (w e j0)
      rw [hj0, hkab]
      exact h.symm
  unfold wt
  rw [hins, Finset.card_insert_of_notMem hnot, pow_succ, mul_comm]

lemma pointwise {T : Finset α} {a b : α} (hfib : ∀ k, (T.filter (fun t => key t = k)).card ≤ 2)
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) (hkab : key a = key b) {e : ι}
    (he : ∀ j, w e j ∈ T) (hinj : Function.Injective (fun j => key (w e j))) :
    (if (∀ j, w e j ≠ b) then wt key w (T.erase b) e else 0) +
    (if (∀ j, w e j ≠ a) then wt key w (T.erase a) e else 0) = 2 * wt key w T e := by
  by_cases hA : ∃ j0, w e j0 = a
  · obtain ⟨j0, hj0⟩ := hA
    have hnb : ∀ j, w e j ≠ b := by
      intro j hj
      have hjj : j = j0 := hinj (show key (w e j) = key (w e j0) by rw [hj, hj0]; exact hkab.symm)
      subst hjj
      exact hab (hj0.symm.trans hj)
    have hna : ¬ ∀ j, w e j ≠ a := fun h => h j0 hj0
    rw [if_pos hnb, if_neg hna, add_zero]
    exact double key w hfib ha hb hab hkab hinj hj0
  by_cases hB : ∃ j0, w e j0 = b
  · obtain ⟨j0, hj0⟩ := hB
    have hna : ∀ j, w e j ≠ a := by
      intro j hj
      have hjj : j = j0 := hinj (show key (w e j) = key (w e j0) by rw [hj, hj0]; exact hkab)
      subst hjj
      exact hab (hj.symm.trans hj0)
    have hnb : ¬ ∀ j, w e j ≠ b := fun h => h j0 hj0
    rw [if_pos hna, if_neg hnb, zero_add]
    exact double key w hfib hb ha (Ne.symm hab) hkab.symm hinj hj0
  push Not at hA hB
  have hno : ∀ j, key (w e j) ≠ key a := by
    intro j hj
    rcases fiber_eq key (hfib (key a)) ha hb hab hkab.symm (he j) hj with h | h
    · exact hA j h
    · exact hB j h
  rw [if_pos hB, if_pos hA, same key w (fun j => hkab ▸ hno j), same key w hno]
  ring

theorem core (hinj : ∀ e, Function.Injective (fun j => key (w e j))) :
    ∀ n : ℕ, ∀ (T : Finset α) (F : Finset ι), T.card = n →
    (∀ k, (T.filter (fun t => key t = k)).card ≤ 2) → (∀ e ∈ F, ∀ j, w e j ∈ T) →
    ∃ M ⊆ T, Set.InjOn key (M : Set α) ∧ ∃ D ⊆ F,
      (∑ e ∈ F, wt key w T e) ≤ 16 * D.card ∧ ∀ e ∈ D, ∀ j, w e j ∈ M := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T F hn hfib hmem
  by_cases hall : ∀ k, (T.filter (fun t => key t = k)).card ≤ 1
  · refine ⟨T, Finset.Subset.refl _, ?_, F, Finset.Subset.refl _, ?_, hmem⟩
    · intro x hx y hy hxy
      exact Finset.card_le_one.mp (hall (key x)) x (Finset.mem_filter.mpr ⟨hx, rfl⟩) y
        (Finset.mem_filter.mpr ⟨hy, hxy.symm⟩)
    · have h16 : ∀ e ∈ F, wt key w T e = 16 := by
        intro e _
        unfold wt
        rw [Finset.filter_true_of_mem (fun j _ => hall _)]
        rfl
      rw [Finset.sum_congr rfl h16, Finset.sum_const, smul_eq_mul, mul_comm]
  · push Not at hall
    obtain ⟨k, hk⟩ := hall
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hk
    rw [Finset.mem_filter] at ha hb
    have hkab : key a = key b := ha.2.trans hb.2.symm
    have hcase : ∀ a b : α, a ∈ T → b ∈ T →
        (∑ e ∈ F, wt key w T e) ≤
          ∑ e ∈ F.filter (fun e => ∀ j, w e j ≠ b), wt key w (T.erase b) e →
        ∃ M ⊆ T, Set.InjOn key (M : Set α) ∧ ∃ D ⊆ F,
          (∑ e ∈ F, wt key w T e) ≤ 16 * D.card ∧ ∀ e ∈ D, ∀ j, w e j ∈ M := by
      intro a b _ hb hle
      obtain ⟨M, hM, hinjM, D, hD, hsumD, hkeep⟩ :=
        ih (T.erase b).card (hn ▸ Finset.card_erase_lt_of_mem hb) (T.erase b)
          (F.filter (fun e => ∀ j, w e j ≠ b)) rfl
          (fun k => (Finset.card_le_card
            (Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans (hfib k))
          (fun e he j => Finset.mem_erase.mpr
            ⟨(Finset.mem_filter.mp he).2 j, hmem e (Finset.mem_filter.mp he).1 j⟩)
      exact ⟨M, hM.trans (Finset.erase_subset _ _), hinjM, D,
        hD.trans (Finset.filter_subset _ _), hle.trans hsumD, hkeep⟩
    have hsum : (∑ e ∈ F.filter (fun e => ∀ j, w e j ≠ b), wt key w (T.erase b) e) +
        (∑ e ∈ F.filter (fun e => ∀ j, w e j ≠ a), wt key w (T.erase a) e) =
        2 * ∑ e ∈ F, wt key w T e := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      convert pointwise key w hfib ha.1 hb.1 hab hkab (hmem e he) (hinj e) using 2
    by_cases h : (∑ e ∈ F, wt key w T e) ≤
        ∑ e ∈ F.filter (fun e => ∀ j, w e j ≠ b), wt key w (T.erase b) e
    · exact hcase a b ha.1 hb.1 h
    · exact hcase b a hb.1 ha.1 (by omega)

end D3R16

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R2.H1 := by
  intro α β ι T key C w hfib hmem hinj
  obtain ⟨M, hM, hinjM, D, -, hsum, hkeep⟩ :=
    D3R16.core key w hinj T.card T Finset.univ rfl hfib (fun e _ j => hmem e j)
  refine ⟨M, hM, hinjM, D.map (Function.Embedding.subtype _), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx
    exact y.property
  · rw [Finset.card_map]
    calc C.card = (Finset.univ : Finset C).card := by simp
      _ ≤ ∑ e ∈ (Finset.univ : Finset C), D3R16.wt key w T e := by
          rw [Finset.card_eq_sum_ones]
          exact Finset.sum_le_sum (fun e _ => D3R16.wt_pos key w T e)
      _ ≤ 16 * D.card := hsum
  · intro e he j
    have heD : e ∈ D := by
      obtain ⟨y, hy, hye⟩ := Finset.mem_map.mp he
      have hyy : y = e := Subtype.ext hye
      exact hyy ▸ hy
    exact hkeep e heD j
