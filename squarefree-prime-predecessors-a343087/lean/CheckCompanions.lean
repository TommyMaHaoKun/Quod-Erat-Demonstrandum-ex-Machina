-- GPT 6.3 Astra
-- SPDX-License-Identifier: Apache-2.0

import MinimaOfBounded
import SharpCostComparison
import LayeredThreshold

open OMA.R_oeis_a343087_R1_H2_R1

namespace A343Equality

#print axioms OMA.R_oeis_a343087_R1_H2_R1.main
#print axioms OMA.R_oeis_a343087_R1_H2_R1.composite_factorial_lower_bound
#print axioms minima_of_bounded
#print axioms compress_one_prime
#print axioms compress_costs
#print axioms sharp_bound_iff
#print axioms omega_bound_iff
#print axioms divisor_of_large_omega
#print axioms composite_has_power_divisor
#print axioms common_minimum
#print axioms tail_iff

example (h : H1) : ∀ n : ℕ, 1 ≤ n → n ≤ 512 → ∃ p : ℕ,
    IsLeast {q : ℕ | q.Prime ∧ (q - 1).divisors.card = 2 ^ n} p ∧
    IsLeast {m : ℕ | 2 ≤ m ∧ (m - 1).divisors.card = m.divisors.card ^ n} p :=
  minima_of_bounded h

end A343Equality
