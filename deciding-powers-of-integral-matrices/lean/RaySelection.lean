import Mathlib

-- Author: GPT 6.3 Astra
-- SPDX-License-Identifier: Apache-2.0

/-!
# Selecting local contributions in a finite ray class group

The sum over the primes outside the exceptional set is a finite-support sum.
Each recurring pattern supplies a generator of its cyclic subgroup at
infinitely many places. Different places may supply different generators,
and the sets of available places for different patterns may overlap.
-/

namespace RaySelection

open Finset

variable {I C P : Type*} [AddCommGroup C]

/-- Places in the finite set B are unavailable. A witness uses each chosen
place once. All unchosen places contribute zero. -/
def Attains (D : I → Set C) (B : Finset I) (x : C) : Prop :=
  ∃ s : Finset I, Disjoint s B ∧
    ∃ f : I → C, (∀ i ∈ s, f i ∈ D i) ∧ ∑ i ∈ s, f i = x

/-- A contribution can be made while avoiding any given finite set. -/
def Freely (D : I → Set C) (x : C) : Prop :=
  ∀ B : Finset I, Attains D B x

theorem zero (D : I → Set C) : Freely D 0 := by
  intro B
  exact ⟨∅, by simp, fun _ => 0, by simp, by simp⟩

theorem combine {D : I → Set C} {x y : C}
    (hx : Freely D x) (hy : Freely D y) : Freely D (x + y) := by
  classical
  intro B
  obtain ⟨s,hs,f,hf,hx'⟩ := hx B
  obtain ⟨t,ht,g,hg,hy'⟩ := hy (B ∪ s)
  obtain ⟨htB,hts⟩ := Finset.disjoint_union_right.mp ht
  let v := fun i => if i ∈ s then f i else g i
  refine ⟨s ∪ t, Finset.disjoint_union_left.mpr ⟨hs,htB⟩, v, ?_, ?_⟩
  · intro i hi
    by_cases his : i ∈ s
    · simpa only [v, if_pos his] using hf i his
    · simpa only [v, if_neg his] using hg i ((Finset.mem_union.mp hi).resolve_left his)
  · rw [Finset.sum_union hts.symm, ← hx', ← hy']
    congr 1
    · exact Finset.sum_congr rfl (fun i hi => if_pos hi)
    · exact Finset.sum_congr rfl (fun i hi =>
        if_neg (Finset.disjoint_left.mp hts hi))

/-- A fixed contribution available at infinitely many places is freely attainable. -/
theorem recurring {D : I → Set C} {c : C}
    (h : {i | c ∈ D i}.Infinite) : Freely D c := by
  intro B
  obtain ⟨i, hi, hiB⟩ := h.exists_notMem_finset B
  refine ⟨{i}, by simpa using hiB, fun _ => c, ?_, by simp⟩
  intro j hj
  obtain rfl := Finset.mem_singleton.mp hj
  exact hi

/-- Passing to a single recurrent generator uses only finiteness of C. -/
theorem pattern [Finite C] {D : I → Set C} {H : AddSubgroup C}
    (h : {i | ∃ c ∈ D i, ∀ x ∈ H, ∃ n : ℕ, n • c = x}.Infinite)
    {x : C} (hx : x ∈ H) : Freely D x := by
  classical
  let V (c : C) : Set I := {i | c ∈ D i ∧ ∀ y ∈ H, ∃ n : ℕ, n • c = y}
  have key : ∃ c : C, (V c).Infinite := by
    by_contra! hfin
    apply h
    apply (Set.finite_iUnion (f := V) hfin).subset
    rintro i ⟨c,hc,gen⟩
    exact Set.mem_iUnion.mpr ⟨c,hc,gen⟩
  obtain ⟨c,hc⟩ := key
  have hc' : Freely D c := recurring (hc.mono (fun _ hi => hi.1))
  obtain ⟨i,hi⟩ := hc.nonempty
  obtain ⟨n,rfl⟩ := hi.2 x hx
  clear hi hx
  induction n with
  | zero => simpa using zero D
  | succ n ih => simpa only [succ_nsmul] using combine ih hc'

/-- The additive closure of all recurring cyclic subgroups is precisely
the set of attainable sums avoiding B. The cover assumption is needed
only away from B. -/
theorem attainable_iff [Finite C] (D : I → Set C) (B : Finset I)
    (H : P → AddSubgroup C)
    (cover : ∀ i ∉ B, ∀ c ∈ D i, ∃ p, c ∈ H p)
    (supply : ∀ p, {i | ∃ c ∈ D i, ∀ x ∈ H p, ∃ n : ℕ, n • c = x}.Infinite)
    (x : C) :
    Attains D B x ↔ x ∈ AddSubmonoid.closure {c | ∃ p, c ∈ H p} := by
  constructor
  · rintro ⟨s,hs,f,hf,rfl⟩
    apply AddSubmonoid.sum_mem
    intro i hi
    exact AddSubmonoid.subset_closure
      (cover i (Finset.disjoint_left.mp hs hi) (f i) (hf i hi))
  · intro h
    have a : Freely D x := by
      induction h using AddSubmonoid.closure_induction with
      | mem y h =>
        obtain ⟨p,hp⟩ := h
        exact pattern (supply p) hp
      | zero => exact zero D
      | add a b _ _ ha hb => exact combine ha hb
    exact a B

end RaySelection

/-!
# A split determinant and an open integrality condition

In Proposition 4.1, G is the finite adelic centralizer, R its rational
points, P the integral subgroup, T the determinant group, U the local
congruence subgroup and W the set of locally admissible conjugators.
The lifting hypothesis is density restricted to the determinant kernel.
-/

namespace RayApproximation

variable {G T : Type*} [Group G] [CommGroup T] [TopologicalSpace G]
    [IsTopologicalGroup G]

theorem criterion
    (δ : G →* T) (s : T →* G) (sectionEq : ∀ t, δ (s t) = t)
    (R P : Subgroup G) (U : Subgroup T) (W : Set G)
    (secUnit : ∀ u ∈ U, s u ∈ P)
    (secRat : ∀ r ∈ R, s (δ r) ∈ R)
    (density : ∀ a ∈ δ.ker, a ∈ closure ((↑(R ⊓ δ.ker) : Set G)))
    (op : IsOpen W) (stable : ∀ p ∈ P, ∀ w ∈ W, p * w ∈ W) :
    (∃ g ∈ R, g ∈ W) ↔ ∃ w ∈ W, ∃ r ∈ R, ∃ u ∈ U, δ w = δ r * u := by
  constructor
  · rintro ⟨g,hr,hw⟩
    exact ⟨g,hw,g,hr,1,U.one_mem,by simp⟩
  · rintro ⟨w,hw,r,hr,u,hu,h⟩
    let t := s (δ r)
    let a := (s u)⁻¹ * w * t⁻¹
    have ha : a ∈ δ.ker := by
      rw [MonoidHom.mem_ker]
      simp only [a,t,map_mul,map_inv,sectionEq,h]
      rw [mul_comm (δ r) u, inv_mul_cancel_left, mul_inv_cancel]
    have ho : IsOpen ((fun y : G => y * t) ⁻¹' W) :=
      op.preimage (continuous_id.mul continuous_const)
    have ham : a ∈ (fun y : G => y * t) ⁻¹' W := by
      change (s u)⁻¹ * w * t⁻¹ * t ∈ W
      rw [inv_mul_cancel_right]
      exact stable _ (P.inv_mem (secUnit _ hu)) _ hw
    obtain ⟨g, hg, hR⟩ := (mem_closure_iff.mp (density a ha)) _ ho ham
    exact ⟨g * t, R.mul_mem hR.1 (secRat r hr), hg⟩

end RayApproximation
