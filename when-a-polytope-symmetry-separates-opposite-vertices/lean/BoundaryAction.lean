import FiniteTurn

/-!
# Extending the action from a cross-polytope to the ambient space

Author: GPT 6.3 Astra
Credit: @TommyMaHaoKun
Source: https://mathoverflow.net/questions/223642

On the boundary ∑ |xᵢ| = 1 suppose the order-three generator is continuous
and pointwise equal to one of finitely many affine maps. Radial extension
gives a continuous selection from a finite list of linear maps.
-/

open OMA.S_mo_223642 Set Filter
open scoped Topology

noncomputable section

namespace AntipodalPolytope

variable {d n : ℕ}

def radius (x : Space d) : ℝ := ∑ i, |x i|

theorem radius_zero : radius (0 : Space d) = 0 := by
  simp [radius]

theorem radius_neg (x : Space d) : radius (-x) = radius x := by
  simp [radius]

theorem radius_pos {x : Space d} (hx : x ≠ 0) : 0 < radius x :=
  (norm_pos_iff.mpr hx).trans_le (FiniteTurn.norm_bound x)

theorem radius_smul (a : ℝ) (x : Space d) : radius (a • x) = |a| * radius x := by
  simp [radius, abs_mul, Finset.mul_sum]

theorem continuous_radius : Continuous (radius (d := d)) := by
  unfold radius
  fun_prop

def project (x : Space d) := (radius x)⁻¹ • x

theorem radius_project {x : Space d} (hx : x ≠ 0) : radius (project x) = 1 := by
  have hr := radius_pos hx
  rw [project, radius_smul, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']

theorem project_neg (x : Space d) : project (-x) = -project x := by
  rw [project, project, radius_neg, smul_neg]

def sector (s : Fin d → Bool) : StrongDual ℝ (Space d) :=
  ∑ i, if s i then EuclideanSpace.proj i else -EuclideanSpace.proj i

theorem sector_attained (x : Space d) : ∃ s, sector s x = radius x := by
  refine ⟨fun i => decide (0 ≤ x i), ?_⟩
  rw [sector, sum_apply, radius]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases h : 0 ≤ x i
  · rw [if_pos (decide_eq_true h), abs_of_nonneg h]
    rfl
  · rw [if_neg (by simp [h]), abs_of_neg (not_le.mp h)]
    rfl

/-- The action identities are required only on the boundary.
The values of the map away from this boundary are arbitrary. -/
structure BoundaryAction (d n : ℕ) where
  turn : Space d → Space d
  cont : ContinuousOn turn {x | radius x = 1}
  boundary : ∀ x, radius x = 1 → radius (turn x) = 1
  linear : Fin n → Space d →L[ℝ] Space d
  shift : Fin n → Space d
  active : ∀ x, radius x = 1 → ∃ j, linear j x + shift j = turn x
  cube : ∀ x, radius x = 1 → turn (turn (turn x)) = x
  dihedral : ∀ x, radius x = 1 → turn (-x) = -turn (turn x)
  moves : ∃ x, radius x = 1 ∧ turn x ≠ x

namespace BoundaryAction

variable (D : BoundaryAction d n)

def extend (x : Space d) := radius x • D.turn (project x)

theorem extend_zero : D.extend 0 = 0 := by
  rw [extend, radius_zero, zero_smul]

theorem extend_eq {x : Space d} (hx : radius x = 1) : D.extend x = D.turn x := by
  rw [extend, project, hx, inv_one, one_smul, one_smul]

theorem extend_ray {x : Space d} (hx : radius x = 1) {a : ℝ} (ha : 0 < a) :
    D.extend (a • x) = a • D.turn x := by
  rw [extend, project, radius_smul, hx, abs_of_pos ha, mul_one, inv_smul_smul₀ ha.ne']

theorem radius_extend (x : Space d) : radius (D.extend x) = radius x := by
  by_cases hx : x = 0
  · rw [hx, D.extend_zero]
  · rw [extend, radius_smul, abs_of_pos (radius_pos hx), D.boundary _ (radius_project hx), mul_one]

theorem twice {x : Space d} (hx : x ≠ 0) :
    D.extend (D.extend x) = radius x • D.turn (D.turn (project x)) :=
  D.extend_ray (D.boundary _ (radius_project hx)) (radius_pos hx)

theorem cube_extend (x : Space d) : D.extend (D.extend (D.extend x)) = x := by
  by_cases hx : x = 0
  · rw [hx, D.extend_zero, D.extend_zero, D.extend_zero]
  · have h := radius_project hx
    rw [D.twice hx, D.extend_ray (D.boundary _ (D.boundary _ h)) (radius_pos hx),
      D.cube _ h, project, smul_inv_smul₀ (radius_pos hx).ne']

theorem dihedral_extend (x : Space d) : D.extend (-x) = -D.extend (D.extend x) := by
  by_cases hx : x = 0
  · rw [hx, neg_zero, D.extend_zero, D.extend_zero, neg_zero]
  · rw [D.twice hx, extend, radius_neg, project_neg, D.dihedral _ (radius_project hx), smul_neg]

theorem moves_extend : ∃ x, D.extend x ≠ x := by
  obtain ⟨x, hx, hm⟩ := D.moves
  exact ⟨x, by rw [D.extend_eq hx]; exact hm⟩

theorem continuous_extend : Continuous D.extend := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    rw [ContinuousAt, D.extend_zero]
    apply squeeze_zero_norm (a := radius)
    · exact fun y => (FiniteTurn.norm_bound _).trans_eq (D.radius_extend y)
    · simpa only [radius_zero] using
        (continuous_radius.continuousAt (x := (0 : Space d))).tendsto
  · have hp : ContinuousAt project x :=
      (continuous_radius.continuousAt.inv₀ (radius_pos hx).ne').smul continuousAt_id
    have hl : Tendsto project (𝓝 x) (𝓝[{y | radius y = 1}] (project x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hp, (eventually_ne_nhds hx).mono fun _ h => radius_project h⟩
    have hh : ContinuousAt (D.turn ∘ project) x :=
      Filter.Tendsto.comp (D.cont _ (radius_project hx)) hl
    exact continuous_radius.continuousAt.smul hh

abbrev Index (d n : ℕ) := Fin n × (Fin d → Bool)

def branch (i : Index d n) : Space d →L[ℝ] Space d :=
  D.linear i.1 + (sector i.2).smulRight (D.shift i.1)

theorem branch_at (x : Space d) : ∃ i, D.branch i x = D.extend x := by
  by_cases hx : x = 0
  · obtain ⟨z, hz, _⟩ := D.moves
    obtain ⟨j, _⟩ := D.active z hz
    exact ⟨(j, fun _ => true), by rw [hx, map_zero, D.extend_zero]⟩
  obtain ⟨s, hs⟩ := sector_attained x
  obtain ⟨j, hj⟩ := D.active _ (radius_project hx)
  refine ⟨(j, s), ?_⟩
  change (D.linear j + (sector s).smulRight (D.shift j)) x = D.extend x
  rw [add_apply, ContinuousLinearMap.smulRight_apply, hs, extend, ← hj, smul_add, project,
    map_smul, smul_inv_smul₀ (radius_pos hx).ne']

def data : FiniteTurn d (Fintype.card (Index d n)) :=
  let e := Fintype.equivFin (Index d n)
  { turn := D.extend
    cont := D.continuous_extend
    linear := fun i => D.branch (e.symm i)
    active := by
      intro x
      obtain ⟨i, hi⟩ := D.branch_at x
      exact ⟨e i, by rw [Equiv.symm_apply_apply, hi]⟩
    cube := D.cube_extend
    dihedral := D.dihedral_extend
    moves := D.moves_extend }

end BoundaryAction

/-- Reduction of the negated original statement to the PL action
on the boundary of the six-dimensional cross-polytope. -/
theorem boundary_reduction (input : ∃ n, Nonempty (BoundaryAction 6 n)) :
    ¬ (type_of% @OMA.S_mo_223642.main) := by
  obtain ⟨n, ⟨D⟩⟩ := input
  exact action_reduction ⟨_, ⟨D.data⟩⟩

end AntipodalPolytope

#print axioms AntipodalPolytope.boundary_reduction
