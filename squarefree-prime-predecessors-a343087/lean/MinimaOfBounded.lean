-- GPT 6.3 Astra
-- SPDX-License-Identifier: Apache-2.0

import OMAReductions.R_oeis_a343087_R1_H2_R1

/-!
# Passing from bounded witnesses to equality of the two minima

The witnesses for any finite interval may be supplied by separate
certificates. The argument does not require the witness to be minimal.
-/

namespace A343Equality

theorem minima_of_bounded {N : ℕ} (hbounded : ∀ i : ℕ, 4 ≤ i → i ≤ N →
    ∃ q : ℕ, q.Prime ∧ (q - 1).divisors.card = 2 ^ i ∧
        q - 1 < Nat.factorial (2 * i + 1)) :
    ∀ n : ℕ, 1 ≤ n → n ≤ N → ∃ p : ℕ,
      IsLeast {q : ℕ | q.Prime ∧ (q - 1).divisors.card = 2 ^ n} p ∧
      IsLeast {m : ℕ | 2 ≤ m ∧ (m - 1).divisors.card = m.divisors.card ^ n} p := by
  classical
  intro n hn hN
  by_cases h4 : 4 ≤ n
  · obtain ⟨q, hq, hcard, hbound⟩ := hbounded n h4 hN
    have he : ∃ r : ℕ, r.Prime ∧ (r - 1).divisors.card = 2 ^ n := ⟨q, hq, hcard⟩
    let p := Nat.find he
    have hp : IsLeast {r : ℕ | r.Prime ∧ (r - 1).divisors.card = 2 ^ n} p :=
      ⟨Nat.find_spec he, fun r hr => Nat.find_min' he hr⟩
    have hpq : p ≤ q := Nat.find_min' he ⟨hq, hcard⟩
    refine ⟨p, hp, OMA.R_oeis_a343087_R1.isLeast_all_of_prime_and_no_composite hp ?_⟩
    intro m hm hnp _ hmp heq
    have hlower := OMA.R_oeis_a343087_R1_H2_R1.composite_factorial_lower_bound hm hnp heq
    omega
  · have hs : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hs with rfl | rfl | rfl
    · exact OMA.R_oeis_a343087_R1.case_n_1
    · exact OMA.R_oeis_a343087_R1.case_n_2
    · exact OMA.R_oeis_a343087_R1.case_n_3

end A343Equality
