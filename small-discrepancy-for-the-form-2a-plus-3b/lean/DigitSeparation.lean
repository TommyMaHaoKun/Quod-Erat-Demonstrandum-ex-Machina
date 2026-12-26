import Mathlib

/-!
# Separation of the digit frequencies for a pair of coprime coefficients

Author: GPT 6.3 Astra

The digit weight may depend on all the odd positions. Summing the even
positions annihilates every frequency whose order of divisibility by q
is odd. The base q need not be prime.

A weight of mean zero when the harmonic is a multiple of the period
corresponds to the uniform average of the reflected slots in the paper.
-/

open Finset

namespace DigitSeparation

/-- Exact level of divisibility by the base q. -/
def level (q m t : ℕ) : Prop := q^t ∣ m ∧ ¬ q^(t+1) ∣ m

/-- The finite Fourier sum, with arbitrary weights on the odd digits. -/
noncomputable def wordSum (q k m : ℕ) (z : ℂ) (w : (Fin k → Fin q) → ℂ) : ℂ :=
  ∑ o : Fin k → Fin q, ∑ e : Fin k → Fin q,
    (w o * ∏ i : Fin k, (z ^ (q^(2*i.val+1)*m)) ^ (o i).val) *
    ∏ i : Fin k, (z ^ (q^(2*i.val)*m)) ^ (e i).val

lemma exact_level {q m k : ℕ} (h : ¬ q^k ∣ m) : ∃ t < k, level q m t := by
  classical
  have ex : ∃ n : ℕ, ¬ q^n ∣ m := ⟨k,h⟩
  have hn := Nat.find_spec ex
  have hle := Nat.find_min' ex h
  have hpos : Nat.find ex ≠ 0 := by
    intro hz
    rw [hz] at hn
    simp at hn
  let t := Nat.find ex - 1
  have he : t+1 = Nat.find ex := by dsimp [t]; omega
  have ht := Nat.find_min ex (show t < Nat.find ex by omega)
  exact ⟨t,by omega,not_not.mp ht,by rwa [he]⟩

lemma lattice_factor {q k m i t : ℕ} {z : ℂ}
    (hq : 0 < q) (hz : IsPrimitiveRoot z (q^(2*k)))
    (he : 2*i + (t+1) = 2*k) (hl : level q m t) :
    ∑ a : Fin q, (z ^ (q^(2*i)*m)) ^ a.val = 0 := by
  let x := z ^ (q^(2*i)*m)
  have hx : x ≠ 1 := by
    intro h
    have hd := (hz.pow_eq_one_iff_dvd _).mp h
    rw [← he,pow_add] at hd
    exact hl.2 (Nat.dvd_of_mul_dvd_mul_left (pow_pos hq _) hd)
  have hp : x^q = 1 := by
    dsimp [x]
    rw [← pow_mul, hz.pow_eq_one_iff_dvd]
    rw [← he,pow_add,mul_assoc]
    exact Nat.mul_dvd_mul_left _ (by rw [pow_succ]; exact Nat.mul_dvd_mul_right hl.1 q)
  have hzero := geom_sum_mul x q
  rw [hp,sub_self] at hzero
  have hs := (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hx)
  simpa only [Fin.sum_univ_eq_sum_range] using hs

lemma odd_level_vanishes {q k m t : ℕ} {z : ℂ}
    (w : (Fin k → Fin q) → ℂ) (hq : 0 < q)
    (hz : IsPrimitiveRoot z (q^(2*k))) (ht : 2*t+1 < 2*k)
    (hl : level q m (2*t+1)) : wordSum q k m z w = 0 := by
  let i : Fin k := ⟨k-t-1,by omega⟩
  let F : Fin k → Fin q → ℂ := fun u a => (z^(q^(2*u.val)*m))^a.val
  have hi : ∑ a : Fin q, F i a = 0 := by
    exact lattice_factor hq hz (by dsimp [i]; omega) hl
  have hsum : (∑ e : Fin k → Fin q, ∏ j : Fin k, F j (e j)) = 0 := by
    rw [← Fintype.prod_sum (κ := fun _ => Fin q) F]
    exact prod_eq_zero (mem_univ i) hi
  unfold wordSum
  apply sum_eq_zero
  intro o _
  rw [← mul_sum]
  exact mul_eq_zero_of_right _ hsum

lemma period_vanishes {q k m : ℕ} {z : ℂ} {w : (Fin k → Fin q) → ℂ}
    (hz : IsPrimitiveRoot z (q^(2*k))) (hm : q^(2*k) ∣ m)
    (hw : ∑ o, w o = 0) : wordSum q k m z w = 0 := by
  have hu (n : ℕ) : z ^ (q^n*m) = 1 :=
    (hz.pow_eq_one_iff_dvd _).mpr (dvd_mul_of_dvd_right hm _)
  simp only [wordSum, hu, one_pow, prod_const_one, mul_one, sum_const, nsmul_eq_mul]
  rw [← mul_sum,hw,mul_zero]

theorem nonzero_even_level {q k m : ℕ} {z : ℂ} {w : (Fin k → Fin q) → ℂ}
    (hq : 0 < q) (hz : IsPrimitiveRoot z (q^(2*k)))
    (hw : q^(2*k) ∣ m → ∑ o, w o = 0) (hne : wordSum q k m z w ≠ 0) :
    ∃ j < k, level q m (2*j) := by
  obtain ⟨t,ht,hl⟩ := exact_level (q := q) (m := m) (k := 2*k)
    (fun hm => hne (period_vanishes hz hm (hw hm)))
  by_cases he : t = 2*(t/2)
  · exact ⟨t/2,by omega,he ▸ hl⟩
  · have ho : t = 2*(t/2)+1 := by omega
    exact False.elim (hne (odd_level_vanishes (t := t/2) w hq hz (by omega) (by rwa [← ho])))

lemma level_separation {p q m n i j : ℕ} (hq : 0 < q) (hc : p.Coprime q)
    (hm : level q m (2*i)) (hn : level q n (2*j)) : q*m ≠ p*n := by
  intro he
  by_cases hij : j ≤ i
  · have hd : q^(2*j+1) ∣ p*n := by
      rw [← he,pow_succ']
      exact Nat.mul_dvd_mul_left q ((pow_dvd_pow q (by omega : 2*j ≤ 2*i)).trans hm.1)
    exact hn.2 ((hc.symm.pow_left _).dvd_of_dvd_mul_left hd)
  · have hd : q^(2*i+2) ∣ q*m := by
      rw [he]
      exact dvd_mul_of_dvd_right ((pow_dvd_pow q (by omega : 2*i+2 ≤ 2*j)).trans hn.1) _
    rw [show 2*i+2 = (2*i+1)+1 by omega, pow_succ'] at hd
    exact hm.2 (Nat.dvd_of_mul_dvd_mul_left hq hd)

/-- The two nonzero weighted Fourier sums cannot have frequencies in ratio p:q. -/
theorem no_resonance {p q k m n : ℕ} {z : ℂ} {w v : (Fin k → Fin q) → ℂ}
    (hq : 0 < q) (hc : p.Coprime q) (hz : IsPrimitiveRoot z (q^(2*k)))
    (hw : q^(2*k) ∣ m → ∑ o, w o = 0)
    (hv : q^(2*k) ∣ n → ∑ o, v o = 0)
    (hm : wordSum q k m z w ≠ 0) (hn : wordSum q k n z v ≠ 0) :
    q*m ≠ p*n := by
  obtain ⟨i,_,hi⟩ := nonzero_even_level hq hz hw hm
  obtain ⟨j,_,hj⟩ := nonzero_even_level hq hz hv hn
  exact level_separation hq hc hi hj

/-- Two reflected slots, measured in units of one slot.
The coefficient omits a common factor from the integral of an exponential. -/
noncomputable def reflectedSlot (q k : ℕ) (x : ℂ) (o : Fin k → Fin q) : ℂ :=
  let s := finFunctionFinEquiv o
  (x ^ s.val + x ^ (q^k) * x ^ s.rev.val) * (x - 1)

lemma reflected_sum (q k : ℕ) (x : ℂ) :
    ∑ o, reflectedSlot q k x o = x^(2*(q^k)) - 1 := by
  let f : Fin (q^k) → ℂ := fun i => x ^ i.val
  have h₁ : (∑ o : Fin k → Fin q, x ^ (finFunctionFinEquiv o).val) =
      ∑ i : Fin (q^k), x ^ i.val := Equiv.sum_comp finFunctionFinEquiv f
  have h₂ : (∑ o : Fin k → Fin q, x ^ (finFunctionFinEquiv o).rev.val) =
      ∑ i : Fin (q^k), x ^ i.val :=
    Equiv.sum_comp (finFunctionFinEquiv.trans Fin.revPerm) f
  have h₃ : (∑ i : Fin (q^k), x ^ i.val) * (x-1) = x^(q^k)-1 := by
    rw [Fin.sum_univ_eq_sum_range]
    exact geom_sum_mul x _
  simp only [reflectedSlot, ← sum_mul, sum_add_distrib, ← mul_sum, h₁, h₂]
  rw [add_mul,mul_assoc,h₃, Nat.mul_comm 2, pow_mul]
  ring

/-- Exact separation for the reflected slots. The number y is the phase for
one slot, so one pair of unit intervals contributes y^(2*q^k) = z. -/
theorem reflected_no_resonance {p q k m n : ℕ} {z y : ℂ}
    (hq : 0 < q) (hc : p.Coprime q) (hz : IsPrimitiveRoot z (q^(2*k)))
    (hy : y^(2*(q^k)) = z)
    (hm : wordSum q k m z (reflectedSlot q k (y^m)) ≠ 0)
    (hn : wordSum q k n z (reflectedSlot q k (y^n)) ≠ 0) :
    q*m ≠ p*n := by
  have hw (r : ℕ) (hr : q^(2*k) ∣ r) : ∑ o, reflectedSlot q k (y^r) o = 0 := by
    rw [reflected_sum, ← pow_mul, Nat.mul_comm r, pow_mul, hy,
        (hz.pow_eq_one_iff_dvd _).mpr hr, sub_self]
  exact no_resonance hq hc hz (hw m) (hw n) hm hn

end DigitSeparation
