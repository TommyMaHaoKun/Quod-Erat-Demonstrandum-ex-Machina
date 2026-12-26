import Mathlib

/-!
Author: GPT 6.3 Astra
SPDX-License-Identifier: Apache-2.0

# Cancellation in the count of opposite-order representations

The coordinates of an edge are ((u,a),(t,b)). Its weight is the sign
at (u,a), determined by the parity of the inverse of a modulo u.
The proofs concern the representation counts in Sections 3 and 4.
-/

namespace ThetaPairs

open Finset
open scoped Classical

abbrev Vertex := ℕ × ℕ
abbrev Edge := Vertex × Vertex

def positive (x : Vertex) : Prop :=
  x.1 = 1 ∨ ∃ c : ℕ, c < x.1 ∧ Odd c ∧ x.2 * c ≡ 1 [MOD x.1]

def vertexSet (m : ℕ) : Finset Vertex :=
  ((Ico 1 m) ×ˢ (Ico 1 m)).filter fun x => Odd x.1 ∧ x.1.Coprime x.2

def value (x y : Vertex) := x.1 * y.1 + x.2 * y.1 + y.2 * x.1

def edges (m : ℕ) : Finset Edge :=
  ((vertexSet m) ×ˢ (vertexSet m)).filter fun e => value e.1 e.2 = m

noncomputable def pp (m : ℕ) :=
  (edges m).filter fun e => positive e.1 ∧ positive e.2

noncomputable def mm (m : ℕ) :=
  (edges m).filter fun e => ¬ positive e.1 ∧ ¬ positive e.2

noncomputable def weight (x : Vertex) : ℤ := if positive x then 1 else -1

noncomputable def total (m : ℕ) : ℤ := ∑ e ∈ edges m, weight e.1

theorem swap_mem {m : ℕ} {e : Edge} (he : e ∈ edges m) : e.swap ∈ edges m := by
  simp only [edges, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at *
  refine ⟨⟨he.1.2, he.1.1⟩, ?_⟩
  rw [← he.2]
  unfold value
  ring

theorem swap_sum (m : ℕ) : total m = ∑ e ∈ edges m, weight e.2 := by
  unfold total
  exact sum_bij' (fun e _ => e.swap) (fun e _ => e.swap)
    (fun _ h => swap_mem h) (fun _ h => swap_mem h)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem cancellation (m : ℕ) : total m = ((pp m).card : ℤ) - (mm m).card := by
  have h (e : Edge) :
      weight e.1 + weight e.2 =
        (if positive e.1 ∧ positive e.2 then (2 : ℤ) else 0) -
        (if ¬ positive e.1 ∧ ¬ positive e.2 then (2 : ℤ) else 0) := by
    by_cases hx : positive e.1 <;> by_cases hy : positive e.2 <;>
      norm_num [weight, hx, hy]
  have hs := sum_congr (s₁ := edges m) (s₂ := edges m)
    (f := fun e => weight e.1 + weight e.2)
    (g := fun e => (if positive e.1 ∧ positive e.2 then (2 : ℤ) else 0) -
        (if ¬ positive e.1 ∧ ¬ positive e.2 then (2 : ℤ) else 0))
    rfl (fun e _ => h e)
  rw [sum_add_distrib, sum_sub_distrib, ← sum_filter, ← sum_filter] at hs
  change total m + (∑ e ∈ edges m, weight e.2) =
      (∑ _ ∈ pp m, (2 : ℤ)) - (∑ _ ∈ mm m, (2 : ℤ)) at hs
  rw [← swap_sum, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hs
  linarith

def unitEdge (m a : ℕ) : Edge := ((1,a),(1,m-1-a))

theorem unit_mem {m a : ℕ} (ha : a ∈ Ico 1 (m-1)) : unitEdge m a ∈ pp m := by
  rw [mem_Ico] at ha
  have hone : (1 : ℕ) < m := by omega
  have h1 : (1,a) ∈ vertexSet m := by
    simp [vertexSet, hone, ha.1, show a < m by omega]
  have h2 : (1,m-1-a) ∈ vertexSet m := by
    simp [vertexSet, hone, show 1 ≤ m-1-a by omega, show m-1-a < m by omega]
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h1,h2⟩, ?_⟩, ?_⟩
  · simp only [unitEdge, value, mul_one]
    omega
  · exact ⟨Or.inl rfl, Or.inl rfl⟩

theorem unit_lower_bound (m : ℕ) : m-2 ≤ (pp m).card := by
  have hsub : (Ico 1 (m-1)).image (unitEdge m) ⊆ pp m := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact unit_mem ha
  have hinj : Function.Injective (unitEdge m) := fun _ _ h => congrArg (fun e : Edge => e.1.2) h
  have h := card_le_card hsub
  rw [card_image_of_injective _ hinj, Nat.card_Ico] at h
  omega

theorem every_negative_has_two_nonunits {m : ℕ} {e : Edge} (he : e ∈ mm m) :
    e.1.1 ≠ 1 ∧ e.2.1 ≠ 1 := by
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp he
  exact ⟨fun h => h₁ (Or.inl h), fun h => h₂ (Or.inl h)⟩

end ThetaPairs
