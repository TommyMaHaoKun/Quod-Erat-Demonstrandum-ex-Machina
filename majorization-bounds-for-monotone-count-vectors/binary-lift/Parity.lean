-- GPT 6.3 Astra
import Init

/-!
# Parity bounds for decreasing count profiles

Each entry h of the list of heights represents one copy of the layer
0, ..., h. The sum of each layer is computed by moment. The number of
odd entries in a layer is (h + 1) / 2.
-/

namespace BinaryLift

def moment : Nat → Nat
  | 0 => 0
  | n+1 => moment n + (n + 1)

theorem layerFormula (h : Nat) :
    moment h = ((h + 1) / 2) * (2 * (h / 2) + 1) := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [moment, ih]
    by_cases e : h % 2 = 0
    · rw [show (h + 1) / 2 = h / 2 by omega,
          show (h + 1 + 1) / 2 = h / 2 + 1 by omega,
          Nat.add_mul, Nat.one_mul]
      rw [show 2 * (h / 2) + 1 = h + 1 by omega]
    · rw [show (h + 1) / 2 = h / 2 + 1 by omega,
          show (h + 1 + 1) / 2 = h / 2 + 1 by omega]
      rw [show 2 * (h / 2 + 1) + 1 = (2 * (h / 2) + 1) + 2 by omega,
          Nat.mul_add _ _ 2]
      rw [show (h / 2 + 1) * 2 = h + 1 by omega]

def mass : List Nat → Nat
  | [] => 0
  | h :: hs => h + 1 + mass hs

def odds : List Nat → Nat
  | [] => 0
  | h :: hs => (h + 1) / 2 + odds hs

def weight : List Nat → Nat
  | [] => 0
  | h :: hs => moment h + weight hs

theorem twice_odds (hs : List Nat) : 2 * odds hs ≤ mass hs := by
  induction hs with
  | nil => decide
  | cons h hs ih =>
    rw [odds, mass]
    omega

theorem moment_bound (hs : List Nat) (d : Nat)
    (H : ∀ h ∈ hs, h ≤ 2 * d + 1) :
    weight hs ≤ odds hs * (2 * d + 1) := by
  induction hs with
  | nil => simp [weight, odds]
  | cons h hs ih =>
    have hh := H h (by simp)
    have ht := ih (fun k hk => H k (List.mem_cons_of_mem _ hk))
    rw [weight, odds, Nat.add_mul, layerFormula]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) ht

theorem enough_odds (hs : List Nat) (d m : Nat)
    (H : ∀ h ∈ hs, h ≤ 2 * d + 1)
    (W : weight hs = m * (2 * d + 1)) :
    m ≤ odds hs := by
  have h := moment_bound hs d H
  rw [W] at h
  exact Nat.le_of_mul_le_mul_right h (by omega)

theorem interlace (a b c d : Nat) (h₁ : b ≤ a) (h₂ : c ≤ b)
    (h₃ : d ≤ c) : (a - b) + (c - d) ≤ (a + b) - (c + d) := by
  omega

#print axioms layerFormula
#print axioms twice_odds
#print axioms enough_odds
#print axioms interlace

end BinaryLift
