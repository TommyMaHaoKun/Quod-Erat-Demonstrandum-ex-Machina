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

namespace RaySelection

/-- Separate the finitely many exceptional places from the additive
closure of the recurring patterns. -/
theorem exceptional_sum_iff {I C P : Type*} [AddCommGroup C] [Finite C]
    (D : I → Set C) (B : Finset I) (H : P → AddSubgroup C)
    (cover : ∀ i ∉ B, ∀ c ∈ D i, ∃ p, c ∈ H p)
    (supply : ∀ p, {i | ∃ c ∈ D i, ∀ x ∈ H p, ∃ n : ℕ, n • c = x}.Infinite) :
    (∃ F : Finset I, B ⊆ F ∧ ∃ c : I → C, (∀ i ∈ F, c i ∈ D i) ∧ ∑ i ∈ F, c i = 0) ↔
    (∃ b : I → C, (∀ i ∈ B, b i ∈ D i) ∧
      -(∑ i ∈ B, b i) ∈ AddSubmonoid.closure {c | ∃ p, c ∈ H p}) := by
  classical
  constructor
  · rintro ⟨F,hB,c,hc,hzero⟩
    refine ⟨c,fun i hi => hc _ (hB hi),?_⟩
    apply (attainable_iff D B H cover supply _).mp
    refine ⟨F \ B,Finset.sdiff_disjoint,c,?_,?_⟩
    · exact fun i hi => hc i (Finset.mem_sdiff.mp hi).1
    · exact eq_neg_of_add_eq_zero_left ((Finset.sum_sdiff hB).trans hzero)
  · rintro ⟨b,hb,hmem⟩
    obtain ⟨S,hs,c,hc,he⟩ := (attainable_iff D B H cover supply _).mpr hmem
    let a (i) := if i ∈ B then b i else c i
    refine ⟨S ∪ B,Finset.subset_union_right,a,?_,?_⟩
    · intro i hi
      by_cases h : i ∈ B
      · simpa only [a,if_pos h] using hb i h
      · simpa only [a,if_neg h] using hc i ((Finset.mem_union.mp hi).resolve_right h)
    · have h₁ : ∑ i ∈ S, a i = ∑ i ∈ S, c i := Finset.sum_congr rfl
        (fun _ hi => if_neg (Finset.disjoint_left.mp hs hi))
      have h₂ : ∑ i ∈ B, a i = ∑ i ∈ B, b i := Finset.sum_congr rfl (fun _ hi => if_pos hi)
      rw [Finset.sum_union hs,h₁,h₂,he,neg_add_cancel]

end RaySelection

namespace RaySelection

/-- Replacing a Frobenius generator by its a-th power multiplies every
coordinate of the contribution by a. A single exponent coprime to q
therefore leaves the cyclic subgroup unchanged. -/
theorem same_generator {C : Type*} [AddCommGroup C] [Finite C]
    {q a : ℕ} {c : C} (hq : q • c = 0) (ha : a.Coprime q) :
    a • c ∈ AddSubgroup.zmultiples c ∧
    ∀ x ∈ AddSubgroup.zmultiples c, ∃ n : ℕ, n • (a • c) = x := by
  constructor
  · exact (AddSubgroup.zmultiples c).nsmul_mem (AddSubgroup.mem_zmultiples c) a
  · intro x hx
    have h : Nat.gcdA a q • (a • c) = c := by
      have e := Nat.gcd_eq_gcd_ab a q
      rw [ha.gcd_eq_one,Nat.cast_one,mul_comm (a : ℤ),mul_comm (q : ℤ)] at e
      have he := congrArg (fun z : ℤ => z • c) e
      rw [one_smul,add_smul,mul_smul,mul_smul,natCast_zsmul,natCast_zsmul,hq,smul_zero,add_zero] at he
      exact he.symm
    have hm : x ∈ AddSubgroup.zmultiples (a • c) := by
      obtain ⟨z,hz⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
      refine AddSubgroup.mem_zmultiples_iff.mpr ⟨z * Nat.gcdA a q,?_⟩
      rw [mul_smul,h,hz]
    exact (isOfFinAddOrder_of_finite _).mem_multiples_iff_mem_zmultiples.mpr hm

end RaySelection

/-!
# A finite obstruction to simultaneous local orbit conditions

This is the group-theoretic step after strong approximation and the
description of the ray class quotient. The local groups can vary with
the place. The proof uses neither a choice of uniformizers nor a section
of the ray class map.
-/

namespace AdelicOrbit

variable {I G T C : Type*} [Group G] [CommGroup T] [AddCommGroup C]
  {L U : I → Type*} [∀ i, Group (L i)] [∀ i, CommGroup (U i)]
  [∀ i, TopologicalSpace (L i)] [∀ i, IsTopologicalGroup (L i)]

/-- Given local determinant values with total class zero, the split
determinant section moves the local witnesses to the determinant-one
subgroup. Density then gives a rational witness.

The finite set B contains all exceptional places. The hypothesis
`approximate` is strong approximation for the determinant kernel, stated
in terms of finitely many open conditions and integrality elsewhere.
The hypothesis `class_zero` describes the kernel of the ray class map. -/
theorem finite_obstruction
    (B : Finset I)
    (ι : ∀ i, G →* L i) (τ : ∀ i, T →* U i)
    (δ : G →* T) (σ : T →* G)
    (d : ∀ i, L i →* U i) (s : ∀ i, U i →* L i)
    (K : ∀ i, Subgroup (L i)) (A : ∀ i, Subgroup (U i))
    (X : ∀ i, Set (L i)) (χ : ∀ i, U i → C)
    (split : ∀ i u, d i (s i u) = u)
    (decomp : ∀ i g, d i (ι i g) = τ i (δ g))
    (compat : ∀ i t, ι i (σ t) = s i (τ i t))
    (section_units : ∀ i u, u ∈ A i → s i u ∈ K i)
    (stable : ∀ i k, k ∈ K i → ∀ g ∈ X i, k * g ∈ X i)
    (opened : ∀ i, IsOpen (X i))
    (good : ∀ i ∉ B, (1 : L i) ∈ X i)
    (integral : ∀ g : G, ∃ F : Finset I, ∀ i ∉ F, ι i g ∈ K i)
    (det_units : ∀ i ∉ B, ∀ k ∈ K i, d i k ∈ A i)
    (class_zero : ∀ (F : Finset I), B ⊆ F → ∀ u : ∀ i, U i,
      (∀ i ∉ F, u i ∈ A i) →
        (∑ i ∈ F, χ i (u i) = 0 ↔ ∃ t : T, ∀ i, (τ i t)⁻¹ * u i ∈ A i))
    (approximate : ∀ (F : Finset I) (Y : ∀ i, Set (L i)),
      (∀ i ∈ F, IsOpen (Y i)) → (∀ i ∈ F, ∃ h ∈ Y i, d i h = 1) →
        ∃ h : G, (∀ i ∈ F, ι i h ∈ Y i) ∧ (∀ i ∉ F, ι i h ∈ K i)) :
    (∃ g : G, ∀ i, ι i g ∈ X i) ↔
    ∃ (F : Finset I), B ⊆ F ∧ ∃ c : I → C,
      (∀ i ∈ F, c i ∈ (χ i ∘ d i) '' X i) ∧ ∑ i ∈ F, c i = 0 := by
  classical
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨F,hF⟩ := integral g
    let u := fun i => d i (ι i g)
    refine ⟨B ∪ F,Finset.subset_union_left,fun i => χ i (u i),?_,?_⟩
    · exact fun i _ => ⟨ι i g,hg i,rfl⟩
    · have hu : ∀ i ∉ B ∪ F, u i ∈ A i := by
        intro i hi
        simp only [Finset.mem_union, not_or] at hi
        exact det_units i hi.1 _ (hF i hi.2)
      apply (class_zero _ Finset.subset_union_left u hu).mpr
      exact ⟨δ g,fun i => by simp [u,decomp]⟩
  · rintro ⟨F,hB,c,hc,hzero⟩
    have hex : ∀ i, ∃ g ∈ X i, (i ∈ F → χ i (d i g) = c i) ∧ (i ∉ F → g = 1) := by
      intro i
      by_cases hi : i ∈ F
      · obtain ⟨g,hg,he⟩ := hc i hi
        exact ⟨g,hg,fun _ => he,fun hn => (hn hi).elim⟩
      · exact ⟨1,good i (fun hiB => hi (hB hiB)),fun h => (hi h).elim,fun _ => rfl⟩
    choose g hg hx using hex
    let u := fun i => d i (g i)
    have hu : ∀ i ∉ F, u i ∈ A i := by
      intro i hi
      simp only [u,(hx i).2 hi,map_one]
      exact (A i).one_mem
    have hsum : ∑ i ∈ F, χ i (u i) = 0 :=
      (Finset.sum_congr rfl (fun i hi => (hx i).1 hi)).trans hzero
    obtain ⟨t,ht⟩ := (class_zero _ hB _ hu).mp hsum
    let a (i) := (τ i t)⁻¹ * u i
    let Y (i) := {w : L i | w * ι i (σ t) ∈ X i}
    obtain ⟨S,hS⟩ := integral (σ t)
    have ho : ∀ i ∈ F ∪ S, IsOpen (Y i) := by
      intro i _
      exact (opened i).preimage (continuous_id.mul continuous_const)
    have hy : ∀ i ∈ F ∪ S, ∃ h ∈ Y i, d i h = 1 := by
      intro i _
      refine ⟨(s i (a i))⁻¹ * g i * (ι i (σ t))⁻¹,?_,?_⟩
      · change (s i (a i))⁻¹ * g i * (ι i (σ t))⁻¹ * ι i (σ t) ∈ X i
        rw [inv_mul_cancel_right]
        exact stable i _ ((K i).inv_mem (section_units i _ (ht i))) _ (hg i)
      · simp only [map_mul,map_inv,compat,split,a,u]
        rw [mul_comm (τ i t)⁻¹, mul_assoc, inv_mul_cancel]
    obtain ⟨h,h₁,h₂⟩ := approximate _ _ ho hy
    refine ⟨h * σ t,?_⟩
    intro i
    rw [map_mul]
    by_cases hi : i ∈ F ∪ S
    · exact h₁ i hi
    · have hiF : i ∉ F := fun h' => hi (Finset.mem_union_left _ h')
      have hiS : i ∉ S := fun h' => hi (Finset.mem_union_right _ h')
      simpa only [mul_one] using stable i _ ((K i).mul_mem (h₂ i hi) (hS i hiS)) 1
        (good i (fun h' => hiF (hB h')))

/-- With recurrent cyclic subgroups, the search over all finite sets of
places reduces to the contributions at B and a subgroup membership test. -/
theorem orbit_criterion
    (B : Finset I)
    (ι : ∀ i, G →* L i) (τ : ∀ i, T →* U i)
    (δ : G →* T) (σ : T →* G)
    (d : ∀ i, L i →* U i) (s : ∀ i, U i →* L i)
    (K : ∀ i, Subgroup (L i)) (A : ∀ i, Subgroup (U i))
    (X : ∀ i, Set (L i)) (χ : ∀ i, U i → C)
    (split : ∀ i u, d i (s i u) = u)
    (decomp : ∀ i g, d i (ι i g) = τ i (δ g))
    (compat : ∀ i t, ι i (σ t) = s i (τ i t))
    (section_units : ∀ i u, u ∈ A i → s i u ∈ K i)
    (stable : ∀ i k, k ∈ K i → ∀ g ∈ X i, k * g ∈ X i)
    (opened : ∀ i, IsOpen (X i))
    (good : ∀ i ∉ B, (1 : L i) ∈ X i)
    (integral : ∀ g : G, ∃ F : Finset I, ∀ i ∉ F, ι i g ∈ K i)
    (det_units : ∀ i ∉ B, ∀ k ∈ K i, d i k ∈ A i)
    (class_zero : ∀ (F : Finset I), B ⊆ F → ∀ u : ∀ i, U i,
      (∀ i ∉ F, u i ∈ A i) →
        (∑ i ∈ F, χ i (u i) = 0 ↔ ∃ t : T, ∀ i, (τ i t)⁻¹ * u i ∈ A i))
    (approximate : ∀ (F : Finset I) (Y : ∀ i, Set (L i)),
      (∀ i ∈ F, IsOpen (Y i)) → (∀ i ∈ F, ∃ h ∈ Y i, d i h = 1) →
        ∃ h : G, (∀ i ∈ F, ι i h ∈ Y i) ∧ (∀ i ∉ F, ι i h ∈ K i))
    {P : Type*} [Finite C] (H : P → AddSubgroup C)
    (cover : ∀ i ∉ B, ∀ c ∈ (χ i ∘ d i) '' X i, ∃ p, c ∈ H p)
    (supply : ∀ p, {i | ∃ c ∈ (χ i ∘ d i) '' X i,
      ∀ x ∈ H p, ∃ n : ℕ, n • c = x}.Infinite) :
    (∃ g : G, ∀ i, ι i g ∈ X i) ↔
    (∃ b : I → C, (∀ i ∈ B, b i ∈ (χ i ∘ d i) '' X i) ∧
      -(∑ i ∈ B, b i) ∈ AddSubmonoid.closure {c | ∃ p, c ∈ H p}) := by
  exact (finite_obstruction B ι τ δ σ d s K A X χ split decomp compat section_units
    stable opened good integral det_units class_zero approximate).trans
    (RaySelection.exceptional_sum_iff (fun i => (χ i ∘ d i) '' X i) B H cover supply)

end AdelicOrbit
