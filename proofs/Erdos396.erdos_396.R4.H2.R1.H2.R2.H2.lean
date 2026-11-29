import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R2
import Mathlib

/-!
Square-divisor sieve on the progression D * t with D = B! ^ (k + 1). Every prime dividing D is at most B, so
square_sieve (copied below) covers the bad indices s = t - 1 < X by at most (k + 1) (X / B + sqrt (D X) + 1) indices.
With X at least 4 B^2 D we get 2 B sqrt (D X) <= X and 2 B <= X, hence B |E| <= 2 (k + 1) X.
-/

-- The three lemmas below are copied from reductions/Erdos396.erdos_396.R2.lean (merged upstream), written by ChristFollower873461.
namespace SquareSieve396

open Finset

theorem congruence_count (M T q i : ℕ) (hq : q.Coprime M) :
    ((range T).filter (fun t => M*(t+1) ≡ i [MOD q])).card ≤ T/q + 1 := by
  classical
  rw [← card_range (T/q + 1)]
  apply card_le_card_of_injOn (fun t => t/q)
  · intro t ht
    have ht' := mem_range.mp (mem_filter.mp ht).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro t ht u hu heq
    have he := ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm).cancel_left_of_coprime hq
    have hmod : t % q = u % q := Nat.ModEq.add_right_cancel' 1 he
    have ht' := Nat.mod_add_div t q
    have hu' := Nat.mod_add_div u q
    change t/q = u/q at heq
    rw [heq, hmod] at ht'
    omega

theorem telescoping_count (T B L : ℕ) (hB : 0 < B) :
    (∑ j ∈ range L, (T / (B+j+1)^2 + 1)) + T/(B+L) ≤ T/B + L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ]
    let d := B+L+1
    have hd : 0 < d := by dsimp [d]; omega
    have hc : T/d^2*d ≤ T/d := (Nat.le_div_iff_mul_le hd).2 (by
      rw [Nat.mul_assoc, ← sq]; exact Nat.div_mul_le_self _ _)
    have hp : 0 < B+L := by omega
    have ht : T/d^2 + T/d ≤ T/(B+L) := (Nat.le_div_iff_mul_le hp).2 (by
      have hdiv := Nat.div_mul_le_self T d
      change T / d * d ≤ T at hdiv
      calc
        _ = T/d^2*(B+L) + T/d*(B+L) := Nat.add_mul _ _ _
        _ ≤ T/d + T/d*(B+L) := Nat.add_le_add_right
          ((Nat.mul_le_mul_left _ (by dsimp [d]; omega : B+L ≤ d)).trans hc) _
        _ = T/d*d := by change _ = T/d*(B+L+1); ring
        _ ≤ T := hdiv)
    change (∑ j ∈ range L, (T / (B+j+1)^2 + 1)) + (T/d^2 + 1) + T/d ≤ T/B + (L+1)
    omega

/-- Finite union bound over the large prime square divisors of the window. -/
theorem square_sieve {M T B k : ℕ} (hk : k < B) (hM : k + 1 < M)
    (hsm : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) :
    ∃ bad : Finset ℕ, bad.card ≤ (k+1)*(T/B + Nat.sqrt (M*T) + 1) ∧
      ∀ t < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
        p^2 ∣ M*(t+1)-1-i → t ∈ bad := by
  classical
  let L := Nat.sqrt (M*T) + 1
  let hit (i j : ℕ) : Finset ℕ :=
    if (B+j+1).Prime then
      (range T).filter (fun t => M*(t+1) ≡ i+1 [MOD (B+j+1)^2])
    else ∅
  let bad := (range (k+1)).biUnion (fun i => (range L).biUnion (hit i))
  refine ⟨bad, ?_, ?_⟩
  · have bound (i j : ℕ) : (hit i j).card ≤ T/(B+j+1)^2 + 1 := by
      dsimp [hit]; split
      · rename_i hp
        apply congruence_count
        apply Nat.Coprime.pow_left
        apply (Nat.Prime.coprime_iff_not_dvd hp).mpr
        intro hd
        have := hsm _ hp hd
        omega
      · simp
    have bnd (i : ℕ) : ((range L).biUnion (hit i)).card ≤ T/B + L := by
      apply card_biUnion_le.trans
      apply (sum_le_sum (fun j _ => bound i j)).trans
      exact (Nat.le_add_right _ _).trans (telescoping_count T B L (by omega))
    apply card_biUnion_le.trans
    exact (sum_le_sum (fun i _ => bnd i)).trans (by simp [L, Nat.add_assoc])
  · intro t ht i hi p hp hpB hsq
    have hm : M ≤ M*(t+1) := Nat.le_mul_of_pos_right M (by omega)
    have htM : M*(t+1) ≤ M*T := Nat.mul_le_mul_left M ht
    have hterm : 0 < M*(t+1)-1-i := by omega
    have hcut : p ≤ Nat.sqrt (M*T) := Nat.le_sqrt'.mpr ((Nat.le_of_dvd hterm hsq).trans (by omega))
    let j := p-(B+1)
    have hj : B+j+1 = p := by dsimp [j]; omega
    have hjL : j < L := by dsimp [j,L]; omega
    apply mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), ?_⟩
    apply mem_biUnion.mpr ⟨j, mem_range.mpr hjL, ?_⟩
    dsimp [hit]; rw [hj, if_pos hp]
    apply mem_filter.mpr ⟨mem_range.mpr ht, ?_⟩
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (by omega)).mpr
    convert hsq using 1; omega

end SquareSieve396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R2.H2 := by
  intro k B hk hB D
  have hBpos : 0 < B := by omega
  have hDge : B ≤ D :=
    (Nat.self_le_factorial B).trans (Nat.le_self_pow (by omega) _)
  have hDpos : 0 < D := by omega
  have hsm : ∀ p : ℕ, p.Prime → p ∣ D → p ≤ B := fun p hp hd =>
    hp.dvd_factorial.mp (hp.dvd_of_dvd_pow hd)
  refine ⟨4 * B * B * D, fun X hX => ?_⟩
  obtain ⟨bad, hcard, hcov⟩ := SquareSieve396.square_sieve (M := D) (T := X) (B := B) (k := k)
    (by omega) (by omega) hsm
  refine ⟨bad.image (· + 1), ?_, ?_⟩
  · have him : (bad.image (· + 1)).card ≤ bad.card := Finset.card_image_le
    have hss : Nat.sqrt (D * X) * Nat.sqrt (D * X) ≤ D * X := Nat.sqrt_le (D * X)
    have h2B : 2 * B ≤ X := by
      have h1 : 1 ≤ B * D := Nat.mul_pos hBpos hDpos
      have h2 : 4 * B * B * D = 4 * B * (B * D) := by ring
      have h3 : 4 * B * 1 ≤ 4 * B * (B * D) := Nat.mul_le_mul_left _ h1
      omega
    have hBs : 2 * (B * Nat.sqrt (D * X)) ≤ X := by
      have hsq : (2 * (B * Nat.sqrt (D * X))) * (2 * (B * Nat.sqrt (D * X))) ≤ X * X :=
        calc (2 * (B * Nat.sqrt (D * X))) * (2 * (B * Nat.sqrt (D * X)))
            = 4 * B * B * (Nat.sqrt (D * X) * Nat.sqrt (D * X)) := by ring
          _ ≤ 4 * B * B * (D * X) := Nat.mul_le_mul_left _ hss
          _ = (4 * B * B * D) * X := by ring
          _ ≤ X * X := Nat.mul_le_mul_right _ hX
      exact Nat.mul_self_le_mul_self_iff.mp hsq
    have hdiv : B * (X / B) ≤ X := Nat.mul_div_le X B
    calc B * (bad.image (· + 1)).card
        ≤ B * ((k + 1) * (X / B + Nat.sqrt (D * X) + 1)) :=
          Nat.mul_le_mul_left _ (him.trans hcard)
      _ = (k + 1) * (B * (X / B) + B * Nat.sqrt (D * X) + B) := by ring
      _ ≤ (k + 1) * (2 * X) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (k + 1) * X := by ring
  · intro t ht i hi p hp hpB hsq
    have ht1 := Finset.mem_Icc.mp ht
    have heq : D * (t - 1 + 1) - 1 - i = D * t - (i + 1) := by
      rw [Nat.sub_add_cancel ht1.1]; omega
    exact Finset.mem_image.mpr
      ⟨t - 1, hcov (t - 1) (by omega) i hi p hp hpB (heq ▸ hsq), by omega⟩
