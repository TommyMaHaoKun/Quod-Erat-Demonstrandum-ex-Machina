-- GPT 6.3 Astra
-- SPDX-License-Identifier: Apache-2.0

import OMAReductions.R_oeis_a343087_R1_H2_R1
import Mathlib.Algebra.BigOperators.Associated

/-!
# Equivalent forms of the sharp threshold in OEIS A343087

For any finite selection of costs r^(2^i), the product admits a divisor
with exactly 2^(number of selected costs) divisors. Compress the indices
for each prime into an initial segment. Together with cost extraction
this identifies three thresholds, stated below without assuming minima.
-/

namespace A343Equality

open ArithmeticFunction OMA.R_oeis_a343087_R1_H2_R1
open scoped ArithmeticFunction.Omega

lemma compress_one_prime {p : ℕ} (hp : p.Prime) (A : Finset ℕ)
    (ha : ∀ a ∈ A, ∃ i : ℕ, a = p ^ (2 ^ i)) :
    p ^ (2 ^ A.card - 1) ∣ ∏ a ∈ A, a := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert a S hlt ih =>
    have hnot : a ∉ S := fun ha => (lt_irrefl a) (hlt a ha)
    obtain ⟨i, hi⟩ := ha a (Finset.mem_insert_self _ _)
    have hS : ∀ b ∈ S, ∃ j : ℕ, b = p ^ (2 ^ j) :=
      fun b hb => ha b (Finset.mem_insert_of_mem hb)
    have hsub : S ⊆ (Finset.range i).image (fun j : ℕ => p ^ (2 ^ j)) := by
      intro b hb
      obtain ⟨j, hj⟩ := hS b hb
      refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_, hj.symm⟩
      by_contra! hij
      have hba : a ≤ b := by
        rw [hi, hj]
        exact Nat.pow_le_pow_right hp.pos (Nat.pow_le_pow_right (by decide) hij)
      exact (not_lt_of_ge hba) (hlt b hb)
    have hsize : S.card ≤ i := by
      have h := (Finset.card_le_card hsub).trans Finset.card_image_le
      rwa [Finset.card_range] at h
    have hd : p ^ (2 ^ S.card) ∣ a := by
      rw [hi]
      exact pow_dvd_pow _ (Nat.pow_le_pow_right (by decide) hsize)
    have hexp : (2 : ℕ) ^ (S.card + 1) - 1 = 2 ^ S.card + (2 ^ S.card - 1) := by
      have hpos : 0 < 2 ^ S.card := by positivity
      rw [pow_succ]
      omega
    rw [Finset.card_insert_of_notMem hnot, Finset.prod_insert hnot, hexp, pow_add]
    exact Nat.mul_dvd_mul hd (ih hS)

lemma compress_costs (S : Finset ℕ)
    (hS : ∀ a ∈ S, ∃ p i : ℕ, p.Prime ∧ a = p ^ (2 ^ i)) :
    ∃ y : ℕ, y ∣ (∏ a ∈ S, a) ∧ y.divisors.card = 2 ^ S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨1, by simp, by simp⟩
    obtain ⟨p, i, hp, hi⟩ := hS a ha
    let A := S.filter (fun b => p ∣ b)
    let T := S.filter (fun b => ¬p ∣ b)
    have hpart : (∏ b ∈ A, b) * (∏ b ∈ T, b) = ∏ b ∈ S, b :=
      Finset.prod_filter_mul_prod_filter_not S (fun b => p ∣ b) (fun b => b)
    have hcard : A.card + T.card = S.card :=
      Finset.card_filter_add_card_filter_not (s := S) (fun b => p ∣ b)
    have hsub : T ⊂ S := by
      refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
      have hpa : p ∣ a := by rw [hi]; exact dvd_pow_self _ (by positivity)
      exact (Finset.mem_filter.mp (h ha)).2 hpa
    obtain ⟨y, hd, hτ⟩ := ih T hsub (fun b hb => hS b (Finset.mem_filter.mp hb).1)
    have hpy : ¬p ∣ y := by
      intro h
      obtain ⟨b, hb, hdvd⟩ := (hp.prime.dvd_finsetProd_iff (fun b : ℕ => b)).mp (h.trans hd)
      exact (Finset.mem_filter.mp hb).2 hdvd
    have hA : ∀ b ∈ A, ∃ j : ℕ, b = p ^ (2 ^ j) := by
      intro b hb
      obtain ⟨hbS, hpb⟩ := Finset.mem_filter.mp hb
      obtain ⟨q, j, hq, hj⟩ := hS b hbS
      rw [hj] at hpb
      rcases (Nat.dvd_prime hq).mp (hp.dvd_of_dvd_pow hpb) with h | h
      · exact (hp.ne_one h).elim
      · exact ⟨j, h.symm ▸ hj⟩
    refine ⟨p ^ (2 ^ A.card - 1) * y, ?_, ?_⟩
    · rw [← hpart]
      exact Nat.mul_dvd_mul (compress_one_prime hp A hA) hd
    · have hpow : 0 < 2 ^ A.card := by positivity
      rw [OMA.R_oeis_a343087_R1.card_divisors_mul_of_coprime
          ((hp.coprime_iff_not_dvd.mpr hpy).pow_left _),
        OMA.R_oeis_a343087_R1.card_divisors_prime_pow hp, hτ, Nat.sub_add_cancel hpow,
        ← pow_add, hcard]

private lemma positive_of_tau_power {x j : ℕ} (hx : x.divisors.card = 2 ^ j) :
    0 < x := by
  by_contra! hz
  have h0 : x = 0 := by omega
  subst x
  simp at hx
  exact (show 0 < (2 : ℕ) ^ j by positivity).ne hx

theorem sharp_bound_iff (j b : ℕ) :
    (∀ S : Finset ℕ, S.card = j →
      (∀ a ∈ S, ∃ r i : ℕ, r.Prime ∧ a = r ^ (2 ^ i)) → b < ∏ a ∈ S, a) ↔
    (∀ x : ℕ, x.divisors.card = 2 ^ j → b < x) := by
  constructor
  · intro h x hx
    have hpos := positive_of_tau_power hx
    obtain ⟨S, hcard, hcost, hd⟩ := (costs_and_square hpos).1
    rw [hx, cardFactors_apply_prime_pow Nat.prime_two] at hcard
    exact (h S hcard hcost).trans_le (Nat.le_of_dvd hpos hd)
  · intro h S hcard hcost
    obtain ⟨y, hd, hy⟩ := compress_costs S hcost
    rw [hcard] at hy
    have hpos : 0 < ∏ a ∈ S, a := by
      apply Finset.prod_pos
      intro a ha
      obtain ⟨r, i, hr, rfl⟩ := hcost a ha
      exact Nat.pow_pos hr.pos
    exact (h y hy).trans_le (Nat.le_of_dvd hpos hd)

theorem omega_bound_iff (j b : ℕ) :
    (∀ x : ℕ, x.divisors.card = 2 ^ j → b < x) ↔
    (∀ x : ℕ, 0 < x → j ≤ Ω x.divisors.card → b < x) := by
  constructor
  · intro h x hpos hx
    obtain ⟨T, hT, hcost, hd⟩ := (costs_and_square hpos).1
    obtain ⟨S, hsub, hsize⟩ := Finset.exists_subset_card_eq (show j ≤ T.card by rwa [hT])
    have hdiv := (Finset.prod_dvd_prod_of_subset S T (fun a : ℕ => a) hsub).trans hd
    exact ((sharp_bound_iff j b).mpr h S hsize (fun a ha => hcost a (hsub ha))).trans_le
      (Nat.le_of_dvd hpos hdiv)
  · intro h x hx
    have hpos := positive_of_tau_power hx
    exact h x hpos (by rw [hx, cardFactors_apply_prime_pow Nat.prime_two])

theorem divisor_of_large_omega {x j : ℕ} (hpos : 0 < x)
    (hx : j ≤ Ω x.divisors.card) :
    ∃ y : ℕ, y ∣ x ∧ y.divisors.card = 2 ^ j := by
  obtain ⟨T, hT, hcost, hd⟩ := (costs_and_square hpos).1
  obtain ⟨S, hsub, hsize⟩ := Finset.exists_subset_card_eq (show j ≤ T.card by rwa [hT])
  obtain ⟨y, hdiv, hy⟩ := compress_costs S (fun a ha => hcost a (hsub ha))
  refine ⟨y, (hdiv.trans (Finset.prod_dvd_prod_of_subset S T (fun a : ℕ => a) hsub)).trans hd, ?_⟩
  rwa [hsize] at hy

theorem composite_has_power_divisor {n m : ℕ} (hm : 2 ≤ m) (hnp : ¬m.Prime)
    (heq : (m - 1).divisors.card = m.divisors.card ^ n) :
    ∃ y : ℕ, y ∣ m - 1 ∧ y.divisors.card = 2 ^ (2 * n) :=
  divisor_of_large_omega (by omega) (composite_omega_lower_bound hm hnp heq)

theorem common_minimum (j : ℕ) :
    ∃ D : ℕ,
      IsLeast {x : ℕ | x.divisors.card = 2 ^ j} D ∧
      IsLeast {x : ℕ | 0 < x ∧ j ≤ Ω x.divisors.card} D ∧
      IsLeast {x : ℕ | ∃ S : Finset ℕ, S.card = j ∧
        (∀ a ∈ S, ∃ r i : ℕ, r.Prime ∧ a = r ^ (2 ^ i)) ∧
        x = ∏ a ∈ S, a} D := by
  classical
  have ht : ∃ x : ℕ, x.divisors.card = 2 ^ j := by
    refine ⟨2 ^ (2 ^ j - 1), ?_⟩
    rw [OMA.R_oeis_a343087_R1.card_divisors_prime_pow Nat.prime_two,
      Nat.sub_add_cancel (show 0 < 2 ^ j by positivity)]
  let D := Nat.find ht
  have hD : D.divisors.card = 2 ^ j := Nat.find_spec ht
  have hpos := positive_of_tau_power hD
  have hmin : ∀ x : ℕ, x.divisors.card = 2 ^ j → D ≤ x :=
    fun _ hx => Nat.find_min' ht hx
  have hlt : ∀ x : ℕ, x.divisors.card = 2 ^ j → D - 1 < x :=
    fun x hx => lt_of_lt_of_le (by omega) (hmin x hx)
  have hcost := (sharp_bound_iff j (D - 1)).mpr hlt
  have hω := (omega_bound_iff j (D - 1)).mp hlt
  have hDω : Ω D.divisors.card = j := by
    rw [hD, cardFactors_apply_prime_pow Nat.prime_two]
  refine ⟨D, ⟨hD, fun x hx => hmin x hx⟩, ⟨⟨hpos, hDω.ge⟩, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x hx
    have h := hω x hx.1 hx.2
    omega
  · obtain ⟨S, hS, hs, hd⟩ := (costs_and_square hpos).1
    rw [hDω] at hS
    have hl := hcost S hS hs
    have hu := Nat.le_of_dvd hpos hd
    exact ⟨S, hS, hs, by omega⟩
  · rintro x ⟨S, hS, hs, rfl⟩
    have hl := hcost S hS hs
    omega

theorem tail_iff : H2 ↔
    ∀ n p : ℕ, 512 < n →
      IsLeast {q : ℕ | q.Prime ∧ (q - 1).divisors.card = 2 ^ n} p →
      ∀ x : ℕ, x.divisors.card = 2 ^ (2 * n) → p - 1 < x := by
  exact ⟨fun h n p hn hp => (sharp_bound_iff _ _).mp (h n p hn hp),
    fun h n p hn hp => (sharp_bound_iff _ _).mpr (h n p hn hp)⟩

end A343Equality
