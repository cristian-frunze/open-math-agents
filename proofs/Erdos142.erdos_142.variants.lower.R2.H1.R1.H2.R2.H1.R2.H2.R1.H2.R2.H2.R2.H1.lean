import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R2
import Mathlib

/-
Rotating arcs: for each shift s of ZMod p keep the points x of A with
(u*x + s).val < w x. Every x is kept by w x shifts, so some shift keeps at
least (sum of w)/p points, and the endpoint bounds rule out every triple.
-/

namespace Desk5Arc

open Finset

open Finset
lemma val_add_cases {p : ℕ} [NeZero p] (a b : ZMod p) :
    (a + b).val = a.val + b.val ∨ (a + b).val + p = a.val + b.val := by
  rw [ZMod.val_add]
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  by_cases h : a.val + b.val < p
  · left; exact Nat.mod_eq_of_lt h
  · right
    have : (a.val + b.val) % p = a.val + b.val - p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

lemma no_triple {p : ℕ} [NeZero p] (y v : ZMod p) (wa wb wc : ℕ)
    (ha : 2*wa ≤ p+1) (hb : 2*wb ≤ p+1) (hc : 2*wc ≤ p+1)
    (hea : wa ≤ 2*(-v).val) (hec : wc ≤ 2*v.val)
    (hY : y.val < wa) (hX : (y+v).val < wb) (hZ : (y+v+v).val < wc) : False := by
  have h1 := val_add_cases y v
  have h2 := val_add_cases (y+v) v
  have hv := ZMod.val_lt v
  have hy := ZMod.val_lt y
  rw [ZMod.neg_val] at hea
  split_ifs at hea with h0
  · omega
  · omega

theorem arc_cut :
    ∀ (p m : ℕ), 0 < p → ∀ (u : ZMod p) (A : Finset ℕ) (w : ℕ → ℕ),
      (∀ x ∈ A, 2*w x ≤ p+1) →
      (∀ a t : ℕ, 0 < t → m ∣ t → a∈A → a+t∈A → a+2*t∈A →
        w a ≤ 2*(-(u*(t:ZMod p))).val ∧ w (a+2*t) ≤ 2*(u*(t:ZMod p)).val) →
      ∃ C ⊆ A, (∀ a t : ℕ, 0 < t → m ∣ t → a∈C → a+t∈C → a+2*t∉C) ∧
        (∑ x ∈ A, w x) ≤ p*C.card := by
  intro p m hp u A w hw he
  have : NeZero p := ⟨hp.ne'⟩
  classical
  let C : ZMod p → Finset ℕ := fun s => A.filter (fun x => (u * (x : ZMod p) + s).val < w x)
  have free : ∀ s, ∀ a t : ℕ, 0 < t → m ∣ t → a ∈ C s → a+t ∈ C s → a+2*t ∉ C s := by
    intro s a t ht hmt ha hb hc
    simp only [C, mem_filter] at ha hb hc
    obtain ⟨hea, hec⟩ := he a t ht hmt ha.1 hb.1 hc.1
    apply no_triple (u * (a : ZMod p) + s) (u * (t : ZMod p)) (w a) (w (a+t)) (w (a+2*t))
      (hw a ha.1) (hw _ hb.1) (hw _ hc.1) hea hec ha.2
    · have e : u * ((a + t : ℕ) : ZMod p) + s = u * (a : ZMod p) + s + u * (t : ZMod p) := by
        push_cast; ring
      rw [← e]; exact hb.2
    · have e : u * ((a + 2*t : ℕ) : ZMod p) + s
          = u * (a : ZMod p) + s + u * (t : ZMod p) + u * (t : ZMod p) := by
        push_cast; ring
      rw [← e]; exact hc.2
  have count : ∀ x ∈ A, w x ≤
      (univ.filter (fun s : ZMod p => (u * (x : ZMod p) + s).val < w x)).card := by
    intro x hx
    have hwp : w x ≤ p := by have := hw x hx; omega
    calc w x = (range (w x)).card := (card_range _).symm
      _ ≤ _ := by
        apply card_le_card_of_injOn (fun k : ℕ => (k : ZMod p) - u * (x : ZMod p))
        · intro k hk
          have hk' : k < w x := by simpa using hk
          simp only [coe_filter, mem_univ, true_and]
          show (u * (x : ZMod p) + ((k : ZMod p) - u * (x : ZMod p))).val < w x
          rw [add_sub_cancel, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          exact hk'
        · intro k1 hk1 k2 hk2 h
          have hk1' : k1 < w x := by simpa using hk1
          have hk2' : k2 < w x := by simpa using hk2
          have h' : (k1 : ZMod p) = k2 := by simpa using h
          have := congrArg ZMod.val h'
          rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at this
  have total : (∑ x ∈ A, w x) ≤ ∑ s : ZMod p, (C s).card := by
    calc (∑ x ∈ A, w x)
        ≤ ∑ x ∈ A, (univ.filter (fun s : ZMod p => (u * (x : ZMod p) + s).val < w x)).card :=
          sum_le_sum count
      _ = ∑ s : ZMod p, (C s).card := by
        simp only [C, card_filter]
        rw [sum_comm]
  obtain ⟨s, -, hs⟩ : ∃ s ∈ (univ : Finset (ZMod p)), (∑ x ∈ A, w x) ≤ p * (C s).card := by
    apply exists_le_of_sum_le univ_nonempty
    rw [sum_const, card_univ, ZMod.card, smul_eq_mul, ← mul_sum]
    exact Nat.mul_le_mul_left _ total
  exact ⟨C s, filter_subset _ _, free s, hs⟩

end Desk5Arc

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R2.H1 :=
  Desk5Arc.arc_cut
