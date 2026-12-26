import FanGeometry

/-!
# From a positively homogeneous piecewise linear action to FanData

Author: GPT 6.3 Astra
Credit: @TommyMaHaoKun
Source: https://mathoverflow.net/questions/223642

Represent the order-three generator as a finite vector linear combination
of maxima of finite lists of linear forms. This is the usual representation
of a homogeneous PL map by differences of convex functions. The finite bound
below makes the combined gauge convex and records the order-three action by
cyclic permutation of triples of maximizing indices.
-/

open OMA.S_mo_223642
open scoped BigOperators

noncomputable section

namespace AntipodalPolytope

/-- The last inequality is a harmless normalization of the presentation.
Zero vector coefficients allow extra rows max(xᵢ, -xᵢ). -/
structure PLAction (d r k : ℕ) where
  form : Fin r → Fin k → StrongDual ℝ (Space d)
  value : Fin r → Space d → ℝ
  le_value : ∀ j i x, form j i x ≤ value j x
  attained : ∀ j x, ∃ i, form j i x = value j x
  weight : Fin r → Space d
  turn : Space d → Space d
  expansion : ∀ x, turn x = ∑ j, value j x • weight j
  cube : ∀ x, turn (turn (turn x)) = x
  dihedral : ∀ x, turn (-x) = -turn (turn x)
  moves : ∃ x, turn x ≠ x
  lower : ∀ x, ‖x‖ ≤ ∑ j, (value j x + value j (-x))

namespace PLAction

variable {d r k : ℕ} (D : PLAction d r k)

abbrev Choice (r k : ℕ) := Fin r → Fin k
abbrev Pair (r k : ℕ) := Choice r k × Choice r k
abbrev Triple (r k : ℕ) := Pair r k × Pair r k × Pair r k

def base (x : Space d) : ℝ := ∑ j, (D.value j x + D.value j (-x))

def support (s : Pair r k) : StrongDual ℝ (Space d) :=
  ∑ j, (D.form j (s.1 j) - D.form j (s.2 j))

def branch (u : Choice r k) : Space d →L[ℝ] Space d :=
  ∑ j, (D.form j (u j)).smulRight (D.weight j)

def loss (u : Choice r k) (x : Space d) : ℝ :=
  ∑ j, (D.value j x - D.form j (u j) x)

theorem value_hom (j : Fin r) (t : ℝ) (ht : 0 < t) (x : Space d) :
    D.value j (t • x) = t * D.value j x := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := D.attained j (t • x)
    rw [← hi, map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (D.le_value _ _ _) ht.le
  · obtain ⟨i, hi⟩ := D.attained j x
    have h := D.le_value j i (t • x)
    rwa [map_smul, smul_eq_mul, hi] at h

theorem hom (t : ℝ) (ht : 0 < t) (x : Space d) : D.turn (t • x) = t • D.turn x := by
  rw [D.expansion, D.expansion x, Finset.smul_sum]
  simp only [D.value_hom _ _ ht, mul_smul]

theorem base_even (x : Space d) : D.base (-x) = D.base x := by
  simp only [base, neg_neg, add_comm (D.value _ (-x))]

theorem loss_nonneg (u : Choice r k) (x : Space d) : 0 ≤ D.loss u x :=
  Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (D.le_value _ _ _)

theorem loss_zero (u : Choice r k) (x : Space d) (h : D.loss u x = 0) :
    D.branch u x = D.turn x := by
  have hh : ∀ j ∈ Finset.univ, D.value j x - D.form j (u j) x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (D.le_value j (u j) x))).mp h
  rw [branch, D.expansion, sum_apply]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [ContinuousLinearMap.smulRight_apply, sub_eq_zero.mp (hh j hj)]

theorem loss_formula (s : Pair r k) (x : Space d) :
    D.base x - D.support s x = D.loss s.1 x + D.loss s.2 (-x) := by
  simp only [base, support, loss, sum_apply, sub_apply,
    map_neg, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem support_le (s : Pair r k) (x : Space d) : D.support s x ≤ D.base x := by
  apply sub_nonneg.mp
  rw [D.loss_formula]
  exact add_nonneg (D.loss_nonneg _ _) (D.loss_nonneg _ _)

theorem support_attained (x : Space d) : ∃ s, D.support s x = D.base x := by
  choose u hu using fun j => D.attained j x
  choose v hv using fun j => D.attained j (-x)
  refine ⟨(u,v), (sub_eq_zero.mp ?_).symm⟩
  rw [D.loss_formula]
  simp [loss, hu, hv]

theorem support_exact {s : Pair r k} {x : Space d} (h : D.support s x = D.base x) :
    D.branch s.1 x = D.turn x ∧ D.branch s.2 x = D.turn (D.turn x) := by
  have h0 := D.loss_formula s x
  rw [h, sub_self] at h0
  have hp := D.loss_nonneg s.1 x
  have hm := D.loss_nonneg s.2 (-x)
  refine ⟨D.loss_zero _ _ (by linarith), ?_⟩
  have hh := D.loss_zero s.2 (-x) (by linarith)
  rwa [map_neg, D.dihedral, neg_inj] at hh

/-- A single finite constant bounds every component of each slope. -/
def bound : ℝ := ∑ s : Pair r k, ∑ j, |D.support s (D.weight j)|

theorem bound_nonneg : 0 ≤ D.bound := by
  unfold bound
  positivity

theorem slope_bound (s : Pair r k) (j : Fin r) : |D.support s (D.weight j)| ≤ D.bound := by
  apply le_trans (b := ∑ i, |D.support s (D.weight i)|)
  · exact Finset.single_le_sum (f := fun i => |D.support s (D.weight i)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  · exact Finset.single_le_sum (f := fun t => ∑ i, |D.support t (D.weight i)|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ s)

theorem branch_error (s : Pair r k) (u : Choice r k) (x : Space d) :
    |D.support s (D.branch u x) - D.support s (D.turn x)| ≤ D.bound * D.loss u x := by
  rw [branch, sum_apply, D.expansion, map_sum, map_sum,
    ← Finset.sum_sub_distrib, loss, Finset.mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine Finset.sum_le_sum ?_
  intro j hj
  rw [ContinuousLinearMap.smulRight_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (D.le_value _ _ _)),
      mul_comm]
  exact mul_le_mul_of_nonneg_right (D.slope_bound _ _) (sub_nonneg.mpr (D.le_value _ _ _))

/-- The large coefficient pays for the error from both linear extensions.
The resulting gauge need not be constant on the orbits of the action. -/
def gauge (x : Space d) : ℝ :=
  (D.bound + 1) * D.base x + D.base (D.turn x) + D.base (D.turn (D.turn x))

def piece (s : Triple r k) : StrongDual ℝ (Space d) :=
  (D.bound + 1) • D.support s.1 +
  (D.support s.2.1).comp (D.branch s.1.1) +
  (D.support s.2.2).comp (D.branch s.1.2)

theorem piece_apply (s : Triple r k) (x : Space d) :
    D.piece s x = (D.bound + 1) * D.support s.1 x +
      D.support s.2.1 (D.branch s.1.1 x) + D.support s.2.2 (D.branch s.1.2 x) := by
  simp only [piece, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul]

theorem piece_le (s : Triple r k) (x : Space d) :
    D.piece s x ≤ D.gauge x - (D.base x - D.support s.1 x) := by
  have e1 := (le_abs_self _).trans (D.branch_error s.2.1 s.1.1 x)
  have e2 := (neg_le_abs _).trans (D.branch_error s.2.2 s.1.2 (-x))
  simp only [map_neg, D.dihedral] at e2
  have h := congrArg (fun z => D.bound * z) (D.loss_formula s.1 x)
  rw [D.piece_apply, gauge]
  linarith [D.support_le s.2.1 (D.turn x), D.support_le s.2.2 (D.turn (D.turn x))]

theorem piece_exact (s : Triple r k) (x : Space d) :
    D.piece s x = D.gauge x ↔
      D.support s.1 x = D.base x ∧
      D.support s.2.1 (D.turn x) = D.base (D.turn x) ∧
      D.support s.2.2 (D.turn (D.turn x)) = D.base (D.turn (D.turn x)) := by
  constructor
  · intro h
    have hs : D.support s.1 x = D.base x := by
      linarith [D.piece_le s x, D.support_le s.1 x]
    obtain ⟨hu, hv⟩ := D.support_exact hs
    rw [D.piece_apply, gauge, hs, hu, hv] at h
    have hp := D.support_le s.2.1 (D.turn x)
    have hm := D.support_le s.2.2 (D.turn (D.turn x))
    exact ⟨hs, by linarith, by linarith⟩
  · rintro ⟨hs, ht, hw⟩
    obtain ⟨hu, hv⟩ := D.support_exact hs
    rw [D.piece_apply, gauge, hs, hu, hv, ht, hw]

theorem gauge_attained (x : Space d) : ∃ s, D.piece s x = D.gauge x := by
  obtain ⟨s, hs⟩ := D.support_attained x
  obtain ⟨t, ht⟩ := D.support_attained (D.turn x)
  obtain ⟨u, hu⟩ := D.support_attained (D.turn (D.turn x))
  exact ⟨(s, t, u), (D.piece_exact _ _).mpr ⟨hs, ht, hu⟩⟩

theorem gauge_lower (x : Space d) : ‖x‖ ≤ D.gauge x := by
  have h : ∀ y, 0 ≤ D.base y := fun y => (norm_nonneg y).trans (D.lower y)
  have hx : ‖x‖ ≤ D.base x := D.lower x
  unfold gauge
  linarith [mul_nonneg D.bound_nonneg (h x), h (D.turn x), h (D.turn (D.turn x))]

theorem gauge_even (x : Space d) : D.gauge (-x) = D.gauge x := by
  simp only [gauge, D.base_even, D.dihedral, D.cube]
  ring

def cycle (r k : ℕ) : Equiv.Perm (Triple r k) where
  toFun := fun s => (s.2.1, s.2.2, s.1)
  invFun := fun s => (s.2.2, s.1, s.2.1)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem cycle_exact (s : Triple r k) (x : Space d) :
    D.piece s x = D.gauge x ↔ D.piece (cycle r k s) (D.turn x) = D.gauge (D.turn x) := by
  rw [D.piece_exact, D.piece_exact, D.cube]
  exact ⟨fun ⟨h, h', h''⟩ => ⟨h', h'', h⟩, fun ⟨h, h', h''⟩ => ⟨h'', h, h'⟩⟩

/-- Flatten triples to one finite index type for the polytope construction. -/
def data : FanData d (Fintype.card (Triple r k)) :=
  let e := Fintype.equivFin (Triple r k)
  { form := fun i => D.piece (e.symm i)
    gauge := D.gauge
    le_gauge := by
      intro i x
      exact (D.piece_le _ _).trans (sub_le_self _ (sub_nonneg.mpr (D.support_le _ _)))
    attained := by
      intro x
      obtain ⟨s, hs⟩ := D.gauge_attained x
      exact ⟨e s, by rw [Equiv.symm_apply_apply, hs]⟩
    lower := D.gauge_lower
    even := D.gauge_even
    turn := D.turn
    hom := D.hom
    cube := D.cube
    dihedral := D.dihedral
    moves := D.moves
    perm := (e.symm.trans (cycle r k)).trans e
    chamber := by
      intro i x
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      exact D.cycle_exact _ _
    linear := by
      intro i
      refine ⟨D.branch (e.symm i).1.1, ?_⟩
      intro x hx
      exact (D.support_exact ((D.piece_exact _ _).mp hx).1).1.symm }

end PLAction

theorem pl_reduction (input : ∃ r k, Nonempty (PLAction 6 r k)) :
    ¬(type_of% @OMA.S_mo_223642.main) := by
  obtain ⟨r, k, ⟨D⟩⟩ := input
  exact reduction ⟨_, ⟨D.data⟩⟩

end AntipodalPolytope

#print axioms AntipodalPolytope.pl_reduction
