import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R3
import Mathlib

-- Proof of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R2.H3.R3.H1.
-- A finite check, run by the kernel with its built-in big-number arithmetic (gcd, pow, mod):
-- 1. every z in [41249, 63472] with z % 3 = 1, z prime and 2z - 1 prime is in the list L
--    (each other z, or its 2z - 1, is composite: as it is below 357^2 it shares a factor with 357!);
-- 2. for all z != t in L, t ^ (z - 1) % z^2 != 1 (238 * 237 pairs).

namespace OMA.D1R14

/-- The z in the window with z % 3 = 1, z prime and 2z - 1 prime (238 values; a superset would do). -/
def L : List ℕ :=
[
    41281, 41491, 41539, 41611, 41617, 41719, 41809, 41851, 41887, 42061, 42157, 42337, 42349,
    42397, 42457, 42649, 42667, 42727, 42859, 42967, 43177, 43207, 43591, 43627, 43669, 43711,
    43717, 43759, 43777, 43987, 44059, 44089, 44119, 44131, 44257, 44371, 44449, 44497, 44647,
    44917, 44959, 45061, 45541, 45691, 45697, 45757, 45979, 46021, 46279, 46381, 46411, 46447,
    46471, 46549, 46567, 46747, 46819, 46957, 47017, 47059, 47137, 47161, 47221, 47287, 47389,
    47419, 47497, 47629, 47659, 47701, 47791, 47809, 47857, 47869, 48049, 48079, 48091, 48247,
    48259, 48487, 48541, 48589, 48751, 48781, 48889, 48907, 49009, 49369, 49477, 49639, 49789,
    49831, 49939, 50077, 50119, 50311, 50581, 50587, 50599, 50647, 50671, 50767, 50821, 50989,
    51001, 51031, 51061, 51109, 51151, 51169, 51199, 51217, 51241, 51421, 51439, 51679, 51787,
    51829, 51907, 51991, 52027, 52057, 52081, 52237, 52387, 52627, 52639, 52807, 52837, 52957,
    52999, 53017, 53149, 53161, 53269, 53377, 53401, 53479, 53527, 53551, 53569, 53791, 53857,
    53881, 53887, 54151, 54277, 54319, 54601, 54679, 54721, 54727, 54799, 54949, 55009, 55117,
    55219, 55291, 55411, 55441, 55609, 55819, 55849, 55987, 56131, 56149, 56311, 56509, 56671,
    56779, 57037, 57097, 57139, 57301, 57331, 57457, 57487, 57529, 57559, 57601, 57781, 57829,
    57847, 57991, 58057, 58129, 58147, 58171, 58231, 58417, 58441, 58477, 58567, 58687, 58771,
    58789, 58921, 59029, 59107, 59149, 59341, 59359, 59617, 59779, 59809, 59887, 60091, 60139,
    60289, 60331, 60661, 60679, 60727, 60811, 60961, 61027, 61381, 61417, 61561, 61609, 61687,
    61717, 61729, 61819, 61879, 61909, 61927, 61987, 62011, 62347, 62869, 62971, 63199, 63211,
    63241, 63247, 63367, 63391]

/-- A composite witness: n > 357 shares a factor with 357!. Every composite n < 357^2 has one. -/
def hasFac (n : ℕ) : Bool := 357 < n && Nat.gcd n (Nat.factorial 357) != 1

theorem hasFac_sound {n : ℕ} (h : hasFac n = true) : ¬ n.Prime := by
  simp only [hasFac, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨hlt, hg⟩ := h
  intro hp
  have hd : Nat.gcd n (Nat.factorial 357) ∣ n := Nat.gcd_dvd_left _ _
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1
  · exact hg h1
  · have hdvd : n ∣ Nat.factorial 357 := by
      rw [← h1]; exact Nat.gcd_dvd_right _ _
    have := (Nat.Prime.dvd_factorial hp).mp hdvd
    omega

def memOK (z : ℕ) : Bool := z % 3 != 1 || hasFac z || hasFac (2 * z - 1) || L.contains z

theorem memLow : (List.range' 41249 11112).all memOK = true := by decide +kernel

theorem memHigh : (List.range' 52361 11112).all memOK = true := by decide +kernel

theorem mem_L {z : ℕ} (h1 : 41249 ≤ z) (h2 : z ≤ 63472) (h3 : z % 3 = 1) (hp : z.Prime)
    (hq : (2 * z - 1).Prime) : z ∈ L := by
  have hm : memOK z = true := by
    by_cases hc : z < 52361
    · exact List.all_eq_true.mp memLow z (by rw [List.mem_range'_1]; omega)
    · exact List.all_eq_true.mp memHigh z (by rw [List.mem_range'_1]; omega)
  simp only [memOK, Bool.or_eq_true, bne_iff_ne, ne_eq] at hm
  rcases hm with ((h | h) | h) | h
  · exact absurd h3 h
  · exact absurd hp (hasFac_sound h)
  · exact absurd hq (hasFac_sound h)
  · exact List.elem_iff.mp h

/-- t ^ e % m through two small powers, so the kernel only multiplies numbers of a few thousand bits. -/
def pmod (t e m : ℕ) : ℕ := (t ^ 256 % m) ^ (e / 256) % m * t ^ (e % 256) % m

theorem pmod_eq (t e m : ℕ) : pmod t e m = t ^ e % m := by
  have hsplit : t ^ e = (t ^ 256) ^ (e / 256) * t ^ (e % 256) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [hsplit, pmod, ← Nat.pow_mod, Nat.mod_mul_mod]

def pairOK (z t : ℕ) : Bool := z == t || pmod t (z - 1) (z * z) != 1

def rowOK (z : ℕ) : Bool := L.all (fun t => pairOK z t)

theorem all_of_chunks {l : List ℕ} {p : ℕ → Bool} (n : ℕ) (h1 : (l.take n).all p = true)
    (h2 : (l.drop n).all p = true) : l.all p = true := by
  rw [← List.take_append_drop n l, List.all_append, h1, h2]
  rfl

theorem rows1 : (L.take 60).all rowOK = true := by decide +kernel

theorem rows2 : ((L.drop 60).take 60).all rowOK = true := by decide +kernel

theorem rows3 : (((L.drop 60).drop 60).take 60).all rowOK = true := by decide +kernel

theorem rows4 : (((L.drop 60).drop 60).drop 60).all rowOK = true := by decide +kernel

theorem rowsAll : L.all rowOK = true :=
  all_of_chunks 60 rows1 (all_of_chunks 60 rows2 (all_of_chunks 60 rows3 rows4))

end OMA.D1R14

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R3.H1 := by
  intro z t hz1 hz2 hz3 hzp hz2p ht1 ht2 ht3 htp ht2p hne hdvd
  have hzL := OMA.D1R14.mem_L hz1 hz2 hz3 hzp hz2p
  have htL := OMA.D1R14.mem_L ht1 ht2 ht3 htp ht2p
  have hrow : OMA.D1R14.rowOK z = true := List.all_eq_true.mp OMA.D1R14.rowsAll z hzL
  have hp : OMA.D1R14.pairOK z t = true := List.all_eq_true.mp hrow t htL
  simp only [OMA.D1R14.pairOK, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    OMA.D1R14.pmod_eq] at hp
  rcases hp with h | h
  · exact hne h
  · apply h
    have h1 : 1 ≤ t ^ (z - 1) := Nat.one_le_pow _ _ htp.pos
    have hmod := (Nat.modEq_iff_dvd' h1).mpr hdvd
    have hzz : 1 < z * z := by nlinarith [hzp.two_le]
    unfold Nat.ModEq at hmod
    rw [sq, Nat.mod_eq_of_lt hzz] at hmod
    exact hmod.symm
