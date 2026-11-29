import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R1.H1.R1.H1: hypothesis H1 of reduction
-- Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R1.H1.R1. Credit for the reduction: tsik2011-dev
-- Generalized von Neumann inequality for 4-term progressions in ZMod p, p prime, p at least 5.
-- Write ind = alpha + f. Then the 4-AP count of ind equals
--   L(ind, ind, ind, f) + L(f, ind, ind, alpha) + alpha^2 (sum ind)^2,
-- and alpha^2 |E|^2 = alpha^4 p^2. The middle term is reflected, (x, d) to (x + 3d, -d), into
-- L(alpha, ind, ind, f). Main lemma vn_bound: if |g0|, |g1|, |g2| are at most 1, then
-- L(g0, g1, g2, f)^8 is at most p^12 U3(f), by three Cauchy-Schwarz steps (cs_step) and the
-- substitution u1 = 3h, u2 = 2h (2 and 3 are units mod p). Finally
-- (T1 + T2)^8 is at most 128 (T1^8 + T2^8), at most 256 p^12 U3(f), at most 15^8 p^12 U3(f).

open Finset
open scoped BigOperators

namespace GowersVN4

lemma cs_step {p : ℕ} [NeZero p] (a : ZMod p → ℝ) (ha : ∀ x, |a x| ≤ 1)
    (T : ZMod p → ZMod p → ℝ) :
    (∑ x, a x * ∑ d, T x d) ^ 2 ≤ (p : ℝ) * ∑ h, ∑ x, ∑ d, T x d * T x (d + h) := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p)) a
    (fun x => ∑ d, T x d)
  have h2 : ∑ x, a x ^ 2 ≤ (p : ℝ) := by
    calc ∑ x, a x ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro x _
          have h := ha x
          have h' : a x ^ 2 = |a x| ^ 2 := (sq_abs _).symm
          nlinarith [abs_nonneg (a x)]
      _ = p := by simp [ZMod.card]
  have h3 : 0 ≤ ∑ x, (∑ d, T x d) ^ 2 := Finset.sum_nonneg (fun x _ => sq_nonneg _)
  have e : ∀ x, (∑ d, T x d) ^ 2 = ∑ d, ∑ h, T x d * T x (d + h) := by
    intro x
    rw [sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro d _
    exact (Equiv.sum_comp (Equiv.addLeft d) (fun e => T x d * T x e)).symm
  have h4 : ∑ x, (∑ d, T x d) ^ 2 = ∑ h, ∑ x, ∑ d, T x d * T x (d + h) := by
    calc ∑ x, (∑ d, T x d) ^ 2 = ∑ x, ∑ h, ∑ d, T x d * T x (d + h) := by
          apply Finset.sum_congr rfl; intro x _; rw [e x, Finset.sum_comm]
      _ = ∑ h, ∑ x, ∑ d, T x d * T x (d + h) := Finset.sum_comm
  calc (∑ x, a x * ∑ d, T x d) ^ 2 ≤ (∑ x, a x ^ 2) * ∑ x, (∑ d, T x d) ^ 2 := h1
    _ ≤ (p : ℝ) * ∑ x, (∑ d, T x d) ^ 2 := mul_le_mul_of_nonneg_right h2 h3
    _ = _ := by rw [h4]

lemma shift_sum {p : ℕ} [NeZero p] (F : ZMod p → ZMod p → ℝ) :
    ∑ x, ∑ d, F x d = ∑ u, ∑ d, F (u - d) d := by
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro d _
  exact (Equiv.sum_comp (Equiv.subRight d) (fun x => F x d)).symm


lemma abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]

lemma sq_sum_le_p {p : ℕ} [NeZero p] (Q : ZMod p → ℝ) :
    (∑ h, Q h) ^ 2 ≤ (p : ℝ) * ∑ h, Q h ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod p))) (f := Q)
  simpa [ZMod.card] using this

lemma vn_bound {p : ℕ} [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0)
    (g0 g1 g2 f : ZMod p → ℝ) (hg0 : ∀ x, |g0 x| ≤ 1) (hg1 : ∀ x, |g1 x| ≤ 1)
    (hg2 : ∀ x, |g2 x| ≤ 1) :
    (∑ x : ZMod p, ∑ d : ZMod p, g0 x * g1 (x + d) * g2 (x + 2 * d) * f (x + 3 * d)) ^ 8 ≤
      (p : ℝ) ^ 12 * (∑ x : ZMod p, ∑ u1 : ZMod p, ∑ u2 : ZMod p, ∑ u3 : ZMod p,
          f x * f (x + u1) * f (x + u2) * f (x + u3) *
            f (x + u1 + u2) * f (x + u1 + u3) * f (x + u2 + u3) * f (x + u1 + u2 + u3)) := by
  set Λ := ∑ x : ZMod p, ∑ d : ZMod p, g0 x * g1 (x + d) * g2 (x + 2 * d) * f (x + 3 * d)
    with hΛ
  let G1 : ZMod p → ZMod p → ℝ := fun h u => g1 u * g1 (u + h)
  let G2 : ZMod p → ZMod p → ℝ := fun h v => g2 v * g2 (v + 2 * h)
  let F : ZMod p → ZMod p → ℝ := fun h w => f w * f (w + 3 * h)
  let T : ZMod p → ZMod p → ℝ := fun x d => g1 (x + d) * g2 (x + 2 * d) * f (x + 3 * d)
  let Q1 : ZMod p → ℝ := fun h => ∑ x, ∑ d, T x d * T x (d + h)
  let T2 : ZMod p → ZMod p → ZMod p → ℝ := fun h u d => G2 h (u + d) * F h (u + 2 * d)
  let Q2 : ZMod p → ZMod p → ℝ := fun h h' => ∑ u, ∑ d, T2 h u d * T2 h u (d + h')
  let B : ZMod p → ZMod p → ZMod p → ℝ := fun h h' v => G2 h v * G2 h (v + h')
  let C : ZMod p → ZMod p → ZMod p → ℝ := fun h h' w => F h w * F h (w + 2 * h')
  have hP : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have stepA : Λ ^ 2 ≤ (p : ℝ) * ∑ h, Q1 h := by
    have e : Λ = ∑ x, g0 x * ∑ d, T x d := by
      rw [hΛ]; apply Finset.sum_congr rfl; intro x _; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro d _; simp only [T]; ring
    rw [e]; exact cs_step g0 hg0 T
  have eQ1 : ∀ h, Q1 h = ∑ u, G1 h u * ∑ d, T2 h u d := by
    intro h
    simp only [Q1]
    rw [shift_sum]
    apply Finset.sum_congr rfl; intro u _; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _
    simp only [T, T2, G1, G2, F]; ring_nf
  have stepB : ∀ h, Q1 h ^ 2 ≤ (p : ℝ) * ∑ h', Q2 h h' := by
    intro h; rw [eQ1 h]
    exact cs_step (G1 h) (fun u => abs_mul_le_one (hg1 _) (hg1 _)) (T2 h)
  have eQ2 : ∀ h h', Q2 h h' = ∑ u, B h h' u * ∑ d, C h h' (u + d) := by
    intro h h'
    simp only [Q2]
    rw [shift_sum]
    apply Finset.sum_congr rfl; intro u _; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _
    simp only [T2, B, C, G2, F]; ring_nf
  have stepC : ∀ h h', Q2 h h' ^ 2 ≤
      (p : ℝ) ^ 2 * ∑ h'', ∑ w, C h h' w * C h h' (w + h'') := by
    intro h h'
    rw [eQ2 h h']
    have hB : ∀ v, |B h h' v| ≤ 1 := fun v =>
      abs_mul_le_one (abs_mul_le_one (hg2 _) (hg2 _)) (abs_mul_le_one (hg2 _) (hg2 _))
    have hc := cs_step (B h h') hB (fun u d => C h h' (u + d))
    refine hc.trans (le_of_eq ?_)
    have hin : ∀ h'' u, ∑ d, C h h' (u + d) * C h h' (u + (d + h'')) =
        ∑ w, C h h' w * C h h' (w + h'') := by
      intro h'' u
      have := Equiv.sum_comp (Equiv.addLeft u) (fun w => C h h' w * C h h' (w + h''))
      simpa [add_assoc] using this
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro h'' _
    rw [Finset.sum_congr rfl (fun u _ => hin h'' u), Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    ring
  have step4 : Λ ^ 4 ≤ (p : ℝ) ^ 4 * ∑ h, ∑ h', Q2 h h' := by
    have a1 : Λ ^ 4 ≤ ((p : ℝ) * ∑ h, Q1 h) ^ 2 := by
      rw [show Λ ^ 4 = (Λ ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg _) stepA 2
    have a2 : ∑ h, Q1 h ^ 2 ≤ ∑ h, (p : ℝ) * ∑ h', Q2 h h' :=
      Finset.sum_le_sum (fun h _ => stepB h)
    calc Λ ^ 4 ≤ ((p : ℝ) * ∑ h, Q1 h) ^ 2 := a1
      _ = (p : ℝ) ^ 2 * (∑ h, Q1 h) ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 2 * ((p : ℝ) * ∑ h, Q1 h ^ 2) :=
          mul_le_mul_of_nonneg_left (sq_sum_le_p Q1) (by positivity)
      _ ≤ (p : ℝ) ^ 2 * ((p : ℝ) * ∑ h, (p : ℝ) * ∑ h', Q2 h h') := by gcongr
      _ = (p : ℝ) ^ 4 * ∑ h, ∑ h', Q2 h h' := by rw [← Finset.mul_sum]; ring
  set R := ∑ h, ∑ h', Q2 h h' with hR
  have stepR : R ^ 2 ≤ (p : ℝ) ^ 4 * ∑ h, ∑ h', ∑ h'', ∑ w, C h h' w * C h h' (w + h'') := by
    have b1 : R ^ 2 ≤ (p : ℝ) * ∑ h, (∑ h', Q2 h h') ^ 2 := sq_sum_le_p _
    have b2 : ∀ h, (∑ h', Q2 h h') ^ 2 ≤ (p : ℝ) * ∑ h', Q2 h h' ^ 2 :=
      fun h => sq_sum_le_p _
    have b3 : ∀ h, ∑ h', Q2 h h' ^ 2 ≤
        ∑ h', (p : ℝ) ^ 2 * ∑ h'', ∑ w, C h h' w * C h h' (w + h'') :=
      fun h => Finset.sum_le_sum (fun h' _ => stepC h h')
    calc R ^ 2 ≤ (p : ℝ) * ∑ h, (∑ h', Q2 h h') ^ 2 := b1
      _ ≤ (p : ℝ) * ∑ h, (p : ℝ) * ∑ h', Q2 h h' ^ 2 := by
          gcongr with h; exact b2 h
      _ ≤ (p : ℝ) * ∑ h, (p : ℝ) * ∑ h', (p : ℝ) ^ 2 * ∑ h'', ∑ w, C h h' w * C h h' (w + h'') := by
          gcongr with h h'; exact stepC h h'
      _ = _ := by simp only [← Finset.mul_sum]; ring
  have step8 : Λ ^ 8 ≤ (p : ℝ) ^ 12 * ∑ h, ∑ h', ∑ h'', ∑ w, C h h' w * C h h' (w + h'') := by
    calc Λ ^ 8 = (Λ ^ 4) ^ 2 := by ring
      _ ≤ ((p : ℝ) ^ 4 * R) ^ 2 := pow_le_pow_left₀ (by positivity) step4 2
      _ = (p : ℝ) ^ 8 * R ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 8 * ((p : ℝ) ^ 4 *
            ∑ h, ∑ h', ∑ h'', ∑ w, C h h' w * C h h' (w + h'')) :=
          mul_le_mul_of_nonneg_left stepR (by positivity)
      _ = _ := by ring
  refine step8.trans (le_of_eq ?_)
  congr 1
  have comm : ∀ Φ : ZMod p → ZMod p → ZMod p → ZMod p → ℝ,
      ∑ h, ∑ h', ∑ h'', ∑ w, Φ w h h' h'' = ∑ w, ∑ h, ∑ h', ∑ h'', Φ w h h' h'' := by
    intro Φ
    calc ∑ h, ∑ h', ∑ h'', ∑ w, Φ w h h' h'' = ∑ h, ∑ h', ∑ w, ∑ h'', Φ w h h' h'' := by
          apply Finset.sum_congr rfl; intro h _; apply Finset.sum_congr rfl; intro h' _
          exact Finset.sum_comm
      _ = ∑ h, ∑ w, ∑ h', ∑ h'', Φ w h h' h'' := by
          apply Finset.sum_congr rfl; intro h _; exact Finset.sum_comm
      _ = ∑ w, ∑ h, ∑ h', ∑ h'', Φ w h h' h'' := Finset.sum_comm
  have reidx : ∀ Ψ : ZMod p → ZMod p → ZMod p → ℝ,
      ∑ h, ∑ h', ∑ h'', Ψ (3 * h) (2 * h') h'' = ∑ u1, ∑ u2, ∑ u3, Ψ u1 u2 u3 := by
    intro Ψ
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ (3 : ZMod p) h3) (fun u1 => ∑ u2, ∑ u3, Ψ u1 u2 u3)]
    apply Finset.sum_congr rfl; intro h _
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ (2 : ZMod p) h2)
      (fun u2 => ∑ u3, Ψ (Equiv.mulLeft₀ (3 : ZMod p) h3 h) u2 u3)]
    rfl
  rw [comm]
  apply Finset.sum_congr rfl; intro w _
  conv_rhs => rw [← reidx]
  apply Finset.sum_congr rfl; intro h _
  apply Finset.sum_congr rfl; intro h' _
  apply Finset.sum_congr rfl; intro h'' _
  simp only [C, F]
  ring_nf


end GowersVN4

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R1.H1 := by
  intro p _ hp5 E α ind f
  have hpR : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hne : ∀ m : ℕ, 0 < m → m < p → ((m : ℕ) : ZMod p) ≠ 0 := by
    intro m hm hmp h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hm h) (by omega)
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast hne 2 (by norm_num) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast hne 3 (by norm_num) (by omega)
  have hind : ∀ x, |ind x| ≤ 1 := by
    intro x; simp only [ind]; split_ifs <;> simp
  have hEp : (E.card : ℝ) ≤ p := by
    have := Finset.card_le_univ E
    rw [ZMod.card] at this
    exact_mod_cast this
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hpR.le
  have hα1 : α ≤ 1 := (div_le_one hpR).mpr hEp
  have hα : |α| ≤ 1 := by rw [abs_of_nonneg hα0]; exact hα1
  have hEα : (E.card : ℝ) = α * p := by simp only [α]; field_simp
  have hsum_ind : ∑ x, ind x = (E.card : ℝ) := by
    simp only [ind]
    rw [Finset.sum_boole]
    simp
  set T1 := ∑ x : ZMod p, ∑ d : ZMod p, ind x * ind (x + d) * ind (x + 2 * d) * f (x + 3 * d)
    with hT1
  set T2 := ∑ x : ZMod p, ∑ d : ZMod p,
    (fun _ : ZMod p => α) x * ind (x + d) * ind (x + 2 * d) * f (x + 3 * d) with hT2
  have hrefl : ∑ x : ZMod p, ∑ d : ZMod p, f x * ind (x + d) * ind (x + 2 * d) * α = T2 := by
    rw [hT2, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    rw [← Equiv.sum_comp (Equiv.neg (ZMod p))
      (fun d => ∑ x, f x * ind (x + d) * ind (x + 2 * d) * α)]
    apply Finset.sum_congr rfl; intro d _
    rw [← Equiv.sum_comp (Equiv.subRight (3 * d))
      (fun x => (fun _ : ZMod p => α) x * ind (x + d) * ind (x + 2 * d) * f (x + 3 * d))]
    apply Finset.sum_congr rfl; intro x _
    simp only [Equiv.neg_apply, Equiv.subRight_apply]
    ring_nf
  have hthird : ∑ x : ZMod p, ∑ d : ZMod p, α * α * ind (x + d) * ind (x + 2 * d) =
      α ^ 4 * (p : ℝ) ^ 2 := by
    rw [GowersVN4.shift_sum]
    have e1 : ∀ u : ZMod p, ∑ d : ZMod p, α * α * ind (u - d + d) * ind (u - d + 2 * d) =
        α * α * ind u * (E.card : ℝ) := by
      intro u
      rw [← hsum_ind, Finset.mul_sum]
      rw [← Equiv.sum_comp (Equiv.addLeft u) (fun y => α * α * ind u * ind y)]
      apply Finset.sum_congr rfl; intro d _
      simp only [Equiv.coe_addLeft]
      ring_nf
    rw [Finset.sum_congr rfl (fun u _ => e1 u), ← Finset.sum_mul, ← Finset.mul_sum, hsum_ind,
      hEα]
    ring
  have hdecomp : (∑ x : ZMod p, ∑ d : ZMod p, ind x * ind (x + d) * ind (x + 2 * d) *
      ind (x + 3 * d)) - α ^ 4 * (p : ℝ) ^ 2 = T1 + T2 := by
    have pw : ∀ x d : ZMod p, ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d) =
        ind x * ind (x + d) * ind (x + 2 * d) * f (x + 3 * d) +
        (f x * ind (x + d) * ind (x + 2 * d) * α + α * α * ind (x + d) * ind (x + 2 * d)) := by
      intro x d; simp only [f, ind]; ring
    rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun d _ => pw x d))]
    simp only [Finset.sum_add_distrib]
    rw [hrefl, hthird, hT1]
    ring
  rw [hdecomp]
  set U := ∑ x : ZMod p, ∑ u1 : ZMod p, ∑ u2 : ZMod p, ∑ u3 : ZMod p,
    f x * f (x + u1) * f (x + u2) * f (x + u3) *
      f (x + u1 + u2) * f (x + u1 + u3) * f (x + u2 + u3) * f (x + u1 + u2 + u3) with hU
  have b1 : T1 ^ 8 ≤ (p : ℝ) ^ 12 * U := GowersVN4.vn_bound h2 h3 ind ind ind f hind hind hind
  have b2 : T2 ^ 8 ≤ (p : ℝ) ^ 12 * U :=
    GowersVN4.vn_bound h2 h3 (fun _ => α) ind ind f (fun _ => hα) hind hind
  clear_value T1 T2 U
  have hT1nn : 0 ≤ T1 ^ 8 := by positivity
  have hU0 : 0 ≤ (p : ℝ) ^ 12 * U := hT1nn.trans b1
  have q1 : (T1 + T2) ^ 2 ≤ 2 * (T1 ^ 2 + T2 ^ 2) := by nlinarith [sq_nonneg (T1 - T2)]
  have q2 : (T1 ^ 2 + T2 ^ 2) ^ 2 ≤ 2 * (T1 ^ 4 + T2 ^ 4) := by
    nlinarith [sq_nonneg (T1 ^ 2 - T2 ^ 2)]
  have q3 : (T1 ^ 4 + T2 ^ 4) ^ 2 ≤ 2 * (T1 ^ 8 + T2 ^ 8) := by
    nlinarith [sq_nonneg (T1 ^ 4 - T2 ^ 4)]
  have key : (T1 + T2) ^ 8 ≤ 128 * (T1 ^ 8 + T2 ^ 8) := by
    calc (T1 + T2) ^ 8 = ((T1 + T2) ^ 2) ^ 4 := by ring
      _ ≤ (2 * (T1 ^ 2 + T2 ^ 2)) ^ 4 := pow_le_pow_left₀ (sq_nonneg _) q1 4
      _ = 16 * ((T1 ^ 2 + T2 ^ 2) ^ 2) ^ 2 := by ring
      _ ≤ 16 * (2 * (T1 ^ 4 + T2 ^ 4)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) q2 2) (by norm_num)
      _ = 64 * (T1 ^ 4 + T2 ^ 4) ^ 2 := by ring
      _ ≤ 64 * (2 * (T1 ^ 8 + T2 ^ 8)) := mul_le_mul_of_nonneg_left q3 (by norm_num)
      _ = 128 * (T1 ^ 8 + T2 ^ 8) := by ring
  nlinarith [key, b1, b2, hU0]
