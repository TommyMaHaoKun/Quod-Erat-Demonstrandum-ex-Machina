import OMAStatements.S_mo_223642

/-!
# A polyhedral action suffices to refute the antipodal assertion

Author: GPT 6.3 Astra
Credit: @TommyMaHaoKun
Source: https://mathoverflow.net/questions/223642

A finite list of linear pieces defines an even gauge. A positively homogeneous
map of order three permutes its chambers, acts linearly on each chamber, and
is conjugated to its inverse by negation. The construction below produces a
finite polytope, identifies every exposed face by its tight inequalities,
and normalizes the action to a permutation of its vertices.

The remaining geometric input is the existence of the data in dimension
six. The paper supplies it using the dihedral action and the invariant fan.
-/

open OMA.S_mo_223642 Set Filter
open scoped Topology

noncomputable section

namespace AntipodalPolytope

/-- The domains of linearity are the loci on which the respective forms
attain the gauge. The action can change the value of the gauge. -/
structure FanData (d n : ℕ) where
  form : Fin n → StrongDual ℝ (Space d)
  gauge : Space d → ℝ
  le_gauge : ∀ i x, form i x ≤ gauge x
  attained : ∀ x, ∃ i, form i x = gauge x
  lower : ∀ x, ‖x‖ ≤ gauge x
  even : ∀ x, gauge (-x) = gauge x
  turn : Space d → Space d
  hom : ∀ (t : ℝ), 0 < t → ∀ x, turn (t • x) = t • turn x
  cube : ∀ x, turn (turn (turn x)) = x
  dihedral : ∀ x, turn (-x) = -turn (turn x)
  moves : ∃ x, turn x ≠ x
  perm : Equiv.Perm (Fin n)
  chamber : ∀ i x, form i x = gauge x ↔ form (perm i) (turn x) = gauge (turn x)
  linear : ∀ i, ∃ L : Space d →L[ℝ] Space d, ∀ x, form i x = gauge x → turn x = L x

namespace FanData

variable {d n : ℕ} (D : FanData d n)

def body : Set (Space d) := {x | ∀ i, D.form i x ≤ 1}

def active (x : Space d) : Set (Fin n) := {i | D.form i x = 1}

def cut (s : Set (Fin n)) : Set (Space d) := {x | x ∈ D.body ∧ s ⊆ D.active x}

theorem body_iff {x : Space d} : x ∈ D.body ↔ D.gauge x ≤ 1 := by
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := D.attained x
    exact hi.symm.le.trans (hx i)
  · exact fun hx i => (D.le_gauge i x).trans hx

theorem symmetric {x : Space d} (hx : x ∈ D.body) : -x ∈ D.body := by
  rw [D.body_iff, D.even]
  exact D.body_iff.mp hx

theorem zero_mem : 0 ∈ D.body := by
  intro i
  simp

theorem convex : Convex ℝ D.body := by
  intro x hx y hy a b ha hb hab i
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left (hx i) ha, mul_le_mul_of_nonneg_left (hy i) hb]

theorem compact : IsCompact D.body := by
  have hc : IsClosed D.body := by
    rw [show D.body = ⋂ i, {x | D.form i x ≤ 1} by ext; simp [body]]
    exact isClosed_iInter (fun i => isClosed_le (D.form i).continuous continuous_const)
  apply (isCompact_closedBall (0 : Space d) 1).of_isClosed_subset hc
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (D.lower x).trans (D.body_iff.mp hx)

theorem cut_exposed (s : Set (Fin n)) : IsExposed ℝ D.body (D.cut s) := by
  induction s, Set.toFinite s using Set.Finite.induction_on with
  | empty =>
    rw [show D.cut ∅ = D.body by ext; simp [cut]]
  | @insert i s _ _ ih =>
    have h : IsExposed ℝ D.body (D.cut {i}) := by
      rintro ⟨w, hw, hi⟩
      have hw' : D.form i w = 1 := hi (Set.mem_singleton i)
      refine ⟨D.form i, Set.Subset.antisymm ?_ ?_⟩
      · rintro x ⟨hx,h⟩
        have hix : D.form i x = 1 := h (Set.mem_singleton i)
        exact ⟨hx, fun y hy => (hy i).trans hix.ge⟩
      · rintro x ⟨hx,h⟩
        refine ⟨hx, Set.singleton_subset_iff.mpr ?_⟩
        exact le_antisymm (hx i) (hw'.symm.le.trans (h w hw))
    rw [show D.cut (insert i s) = D.cut {i} ∩ D.cut s by
      ext x
      simp only [cut, mem_ofPred_eq, mem_inter_iff, insert_subset_iff, singleton_subset_iff]
      tauto]
    exact h.inter ih

/-- If every inequality tight at x is tight at y, extend the segment from y
past x. Finiteness gives one common positive length for the extension. -/
theorem extend {x y : Space d} (hx : x ∈ D.body)
    (hs : D.active x ⊆ D.active y) :
    ∃ z ∈ D.body, x ∈ openSegment ℝ y z := by
  let u (t : ℝ) := x + t • (x - y)
  have hu : ∀ᶠ t in 𝓝 0, u t ∈ D.body := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, D.form i (u t) ≤ 1
    refine eventually_all.mpr ?_
    intro i
    by_cases hi : D.form i x = 1
    · have hy : D.form i y = 1 := hs hi
      exact Eventually.of_forall fun t => by simp [u, hi, hy]
    · have hc : ContinuousAt (fun t => D.form i (u t)) (0 : ℝ) := by
        unfold u
        fun_prop
      have hlt : D.form i (u 0) < 1 := by simpa [u] using lt_of_le_of_ne (hx i) hi
      exact (hc.eventually_lt continuousAt_const hlt).mono (fun t ht => ht.le)
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hz⟩ := (hp.and (hu.filter_mono nhdsWithin_le_nhds)).exists
  let a := t / (1+t)
  let b := 1 / (1+t)
  have hab : a+b=1 := by
    dsimp [a,b]
    field_simp
    ring
  have hbt : b*t=a := by dsimp [a,b]; ring
  refine ⟨u t, hz, a, b, by dsimp [a]; positivity, by dsimp [b]; positivity, hab, ?_⟩
  unfold u
  rw [smul_add, smul_smul, hbt, smul_sub]
  calc
    _ = (a+b) • x := by rw [add_smul]; abel
    _ = x := by rw [hab, one_smul]

theorem vertex_iff {x : Space d} :
    x ∈ D.body.extremePoints ℝ ↔
      x ∈ D.body ∧ ∀ y ∈ D.body, D.active x ⊆ D.active y → y = x := by
  constructor
  · intro hx
    refine ⟨hx.1, ?_⟩
    intro y hy hs
    obtain ⟨z, hz, h⟩ := D.extend hx.1 hs
    exact hx.2 hy hz h
  · rintro ⟨hx, hs⟩
    have he : D.cut (D.active x) = {x} := by
      apply Set.Subset.antisymm
      · exact fun y hy => Set.mem_singleton_iff.mpr (hs y hy.1 hy.2)
      · exact Set.singleton_subset_iff.mpr ⟨hx, Set.Subset.rfl⟩
    have h := D.cut_exposed (D.active x)
    rw [he] at h
    exact h.isExtreme.mem_extremePoints

theorem vertices_finite : (D.body.extremePoints ℝ).Finite := by
  have hinj : Set.InjOn D.active (D.body.extremePoints ℝ) := by
    intro x hx y hy h
    exact ((D.vertex_iff.mp hx).2 y hy.1 h.subset).symm
  exact Set.Finite.of_injOn (fun _ _ => Set.mem_univ _) hinj
    (Set.toFinite (Set.univ : Set (Set (Fin n))))

theorem finite_hull :
    ∃ S : Finset (Space d), S.Nonempty ∧ D.body = convexHull ℝ (S : Set (Space d)) := by
  classical
  have he := D.compact.extremePoints_nonempty ⟨0, D.zero_mem⟩
  refine ⟨D.vertices_finite.toFinset, ?_, ?_⟩
  · exact D.vertices_finite.toFinset_nonempty.mpr he
  · rw [Set.Finite.coe_toFinset]
    have h := closure_convexHull_extremePoints D.compact D.convex
    rw [(D.vertices_finite.isClosed_convexHull ℝ).closure_eq] at h
    exact h.symm

/-- A point of a nonempty exposed face with the fewest tight inequalities
determines that face. -/
theorem exposed_cut {F : Set (Space d)} (hf : IsExposed ℝ D.body F)
    (hne : F.Nonempty) : ∃ s, F = D.cut s := by
  classical
  have he : ∃ n : ℕ, ∃ x ∈ F, (D.active x).ncard = n := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨_, x, hx, rfl⟩
  obtain ⟨x,hx,hmin⟩ := Nat.find_spec he
  refine ⟨D.active x, Set.Subset.antisymm ?_ ?_⟩
  · intro y hy
    let z := (1/2 : ℝ) • x + (1/2 : ℝ) • y
    have hz : z ∈ F := hf.convex D.convex hx hy (by norm_num) (by norm_num) (by norm_num)
    have hz' : D.active z ⊆ D.active x ∩ D.active y := by
      intro i hi
      change D.form i z = 1 at hi
      simp only [z, map_add, map_smul, smul_eq_mul] at hi
      have hx' := hf.subset hx i
      have hy' := hf.subset hy i
      change D.form i x = 1 ∧ D.form i y = 1
      constructor <;> linarith
    have hcard : (D.active x).ncard ≤ (D.active z).ncard := by
      rw [hmin]
      exact Nat.find_min' he ⟨z,hz,rfl⟩
    have hzx := Set.eq_of_subset_of_ncard_le (hz'.trans Set.inter_subset_left) hcard
    exact ⟨hf.subset hy, fun i hi => (hz' (hzx.symm ▸ hi)).2⟩
  · rintro y ⟨hy,hsub⟩
    obtain ⟨z, hz, hs⟩ := D.extend (hf.subset hx) hsub
    exact hf.isExtreme.2 hy hz hx hs

theorem gauge_zero : D.gauge 0 = 0 := by
  obtain ⟨i, hi⟩ := D.attained 0
  exact hi.symm.trans (map_zero _)

theorem gauge_pos {x : Space d} (hx : x ≠ 0) : 0 < D.gauge x :=
  (norm_pos_iff.mpr hx).trans_le (D.lower _)

theorem gauge_hom (t : ℝ) (ht : 0 < t) (x : Space d) :
    D.gauge (t • x) = t * D.gauge x := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := D.attained (t • x)
    rw [← hi, map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (D.le_gauge _ _) ht.le
  · obtain ⟨i, hi⟩ := D.attained x
    have h := D.le_gauge i (t • x)
    rwa [map_smul, smul_eq_mul, hi] at h

theorem turn_zero : D.turn 0 = 0 := by
  have h := D.hom 2 (by norm_num) 0
  rw [smul_zero, two_smul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem turn_ne_zero {x : Space d} (hx : x ≠ 0) : D.turn x ≠ 0 := by
  intro h
  have hc := D.cube x
  rw [h, D.turn_zero, D.turn_zero] at hc
  exact hx hc.symm

def normalize (x : Space d) : Space d := (D.gauge x)⁻¹ • x

def step (x : Space d) : Space d := D.normalize (D.turn x)

theorem normalize_gauge {x : Space d} (hx : x ≠ 0) : D.gauge (D.normalize x) = 1 := by
  have h := D.gauge_pos hx
  rw [normalize, D.gauge_hom _ (inv_pos.mpr h), inv_mul_cancel₀ h.ne']

theorem normalize_smul (x : Space d) {t : ℝ} (ht : 0 < t) :
    D.normalize (t • x) = D.normalize x := by
  rw [normalize, D.gauge_hom _ ht, mul_inv_rev, smul_smul, mul_assoc,
      inv_mul_cancel₀ ht.ne', mul_one, normalize]

theorem normalize_neg (x : Space d) : D.normalize (-x) = - D.normalize x := by
  simp only [normalize, D.even, smul_neg]

theorem step_normalize {x : Space d} (hx : x ≠ 0) : D.step (D.normalize x) = D.step x := by
  have ht := inv_pos.mpr (D.gauge_pos hx)
  change D.normalize (D.turn ((D.gauge x)⁻¹ • x)) = D.normalize (D.turn x)
  rw [D.hom _ ht, D.normalize_smul _ ht]

theorem step_sq {x : Space d} (hx : x ≠ 0) :
    D.step (D.step x) = D.normalize (D.turn (D.turn x)) :=
  D.step_normalize (D.turn_ne_zero hx)

theorem unit_ne_zero {x : Space d} (hx : D.gauge x = 1) : x ≠ 0 := by
  rintro rfl
  rw [D.gauge_zero] at hx
  exact zero_ne_one hx

theorem step_unit {x : Space d} (hx : D.gauge x = 1) : D.gauge (D.step x) = 1 :=
  D.normalize_gauge (D.turn_ne_zero (D.unit_ne_zero hx))

theorem step_cube {x : Space d} (hx : D.gauge x = 1) :
    D.step (D.step (D.step x)) = x := by
  have hn := D.unit_ne_zero hx
  rw [D.step_sq hn, D.step_normalize (D.turn_ne_zero (D.turn_ne_zero hn))]
  change D.normalize (D.turn (D.turn (D.turn x))) = x
  rw [D.cube, normalize, hx, inv_one, one_smul]

theorem vertex_unit {x : Space d} (hx : x ∈ D.body.extremePoints ℝ) :
    D.gauge x = 1 := by
  apply le_antisymm (D.body_iff.mp hx.1)
  by_contra! h
  have eq : ∀ y ∈ D.body, y = x := by
    intro y hy
    apply (D.vertex_iff.mp hx).2 y hy
    intro i hi
    exact ((D.le_gauge i x).trans_lt h).ne hi |>.elim
  obtain ⟨v, hv⟩ := D.moves
  have hv0 : v ≠ 0 := fun he => hv (by rw [he, D.turn_zero])
  have hg := D.normalize_gauge hv0
  have he := eq (D.normalize v) (D.body_iff.mpr hg.le)
  exact h.ne (he ▸ hg)

theorem active_step {x : Space d} (hx : D.gauge x = 1) (i : Fin n) :
    i ∈ D.active x ↔ D.perm i ∈ D.active (D.step x) := by
  have ht := D.gauge_pos (D.turn_ne_zero (D.unit_ne_zero hx))
  change D.form i x = 1 ↔ D.form (D.perm i) ((D.gauge (D.turn x))⁻¹ • D.turn x) = 1
  rw [map_smul, smul_eq_mul, mul_comm, ← div_eq_mul_inv, div_eq_iff ht.ne',
    one_mul, ← D.chamber, hx]

theorem active_mono {x y : Space d} (hx : D.gauge x = 1) (hy : D.gauge y = 1)
    (hs : D.active x ⊆ D.active y) : D.active (D.step x) ⊆ D.active (D.step y) := by
  intro i hi
  obtain ⟨j, rfl⟩ := D.perm.surjective i
  exact (D.active_step hy j).mp (hs ((D.active_step hx j).mpr hi))

/-- A chamber permutation preserves vertices after radial normalization. -/
theorem step_vertex {x : Space d} (hx : x ∈ D.body.extremePoints ℝ) :
    D.step x ∈ D.body.extremePoints ℝ := by
  have hg := D.vertex_unit hx
  have hu := D.step_unit hg
  refine D.vertex_iff.mpr ⟨D.body_iff.mpr hu.le, ?_⟩
  intro y hy hsub
  have hy' : D.gauge y = 1 := by
    obtain ⟨i, hi⟩ := D.attained (D.step x)
    have ht : D.form i y = 1 := hsub (hi.trans hu)
    exact le_antisymm (D.body_iff.mp hy) (ht.symm.le.trans (D.le_gauge _ _))
  have hs := D.active_mono (D.step_unit hu) (D.step_unit hy')
    (D.active_mono hu hy' hsub)
  rw [D.step_cube hg] at hs
  have he := (D.vertex_iff.mp hx).2 _ (D.body_iff.mpr (D.step_unit (D.step_unit hy')).le) hs
  exact (D.step_cube hy').symm.trans (congrArg D.step he)

def action : Equiv.Perm (D.body.extremePoints ℝ) where
  toFun x := ⟨D.step x.val, D.step_vertex x.property⟩
  invFun x := ⟨D.step (D.step x.val), D.step_vertex (D.step_vertex x.property)⟩
  left_inv x := Subtype.ext (D.step_cube (D.vertex_unit x.property))
  right_inv x := Subtype.ext (D.step_cube (D.vertex_unit x.property))

theorem action_cube (x : D.body.extremePoints ℝ) : D.action (D.action (D.action x)) = x :=
  Subtype.ext (D.step_cube (D.vertex_unit x.property))

theorem action_cut (x : D.body.extremePoints ℝ) (s : Set (Fin n)) :
    x.val ∈ D.cut s ↔ (D.action x).val ∈ D.cut (D.perm '' s) := by
  have hx := D.vertex_unit x.property
  constructor
  · intro h
    refine ⟨(D.action x).property.1, ?_⟩
    rintro i ⟨j, hj, rfl⟩
    exact (D.active_step hx j).mp (h.2 hj)
  · intro h
    refine ⟨x.property.1, ?_⟩
    intro i hi
    exact (D.active_step hx i).mpr (h.2 ⟨i,hi,rfl⟩)

theorem maps_face (s : Set (D.body.extremePoints ℝ)) (hs : IsFaceVertexSet D.body s) :
    IsFaceVertexSet D.body (D.action '' s) := by
  obtain ⟨F, hF, rfl⟩ := hs
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, isExposed_empty, by simp⟩
  obtain ⟨t, rfl⟩ := D.exposed_cut hF hne
  refine ⟨_, D.cut_exposed (D.perm '' t), ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := D.action.surjective y
  constructor
  · rintro ⟨z,hz,he⟩
    obtain rfl := D.action.injective he
    exact (D.action_cut _ t).mp hz
  · intro h
    exact ⟨x,(D.action_cut x t).mpr h,rfl⟩

theorem action_face (s : Set (D.body.extremePoints ℝ)) :
    IsFaceVertexSet D.body s ↔ IsFaceVertexSet D.body (D.action '' s) := by
  refine ⟨D.maps_face s, ?_⟩
  intro h
  have hm := D.maps_face _ (D.maps_face _ h)
  rw [Set.image_image, Set.image_image,
    show (fun x => D.action (D.action (D.action x))) = id from funext D.action_cube,
    Set.image_id] at hm
  exact hm

theorem neg_vertex {x : Space d} (hx : x ∈ D.body.extremePoints ℝ) :
    -x ∈ D.body.extremePoints ℝ := by
  refine mem_extremePoints_iff_left.mpr ⟨D.symmetric hx.1, ?_⟩
  intro y hy z hz hs
  have ht : x ∈ openSegment ℝ (-y) (-z) := by
    obtain ⟨a,b,ha,hb,hab,he⟩ := hs
    exact ⟨a,b,ha,hb,hab, by rw [smul_neg, smul_neg, ← neg_add, he, neg_neg]⟩
  exact (neg_eq_iff_eq_neg.mp (hx.2 (D.symmetric hy) (D.symmetric hz) ht))

/-- A ray fixed by the projective action is fixed pointwise by the
homogeneous map, since the positive scaling factor has cube one. -/
theorem fixed_ray {x : Space d} (hx : D.gauge x = 1) (hs : D.step x = x) :
    D.turn x = x := by
  let t := D.gauge (D.turn x)
  have ht : 0 < t := D.gauge_pos (D.turn_ne_zero (D.unit_ne_zero hx))
  have he : D.turn x = t • x := by
    calc
      D.turn x = t • D.step x := (smul_inv_smul₀ ht.ne' (D.turn x)).symm
      _ = t • x := congrArg (fun y => t • y) hs
  have he' : D.turn (D.turn x) = t • (t • x) := by
    calc
      D.turn (D.turn x) = D.turn (t • x) := congrArg _ he
      _ = t • (t • x) := by rw [D.hom _ ht, he]
  have he'' : x = t • (t • (t • x)) := by
    calc
      x = D.turn (D.turn (D.turn x)) := (D.cube x).symm
      _ = D.turn (t • (t • x)) := congrArg _ he'
      _ = t • (t • (t • x)) := by rw [D.hom _ ht, D.hom _ ht, he]
  have ht3 : t ^ 3 = (1 : ℝ) ^ 3 := by
    have hg := congrArg D.gauge he''
    rw [D.gauge_hom _ ht, D.gauge_hom _ ht, D.gauge_hom _ ht, hx] at hg
    simpa [pow_succ, mul_assoc] using hg.symm
  have ht1 := (pow_left_inj₀ ht.le zero_le_one (by decide : 3 ≠ 0)).mp ht3
  rwa [ht1, one_smul] at he

/-- If the normalized action were odd on vertices, dihedral conjugacy
would make it both its own inverse and of order dividing three. -/
theorem fixes_vertices
    (hodd : ∀ x y : D.body.extremePoints ℝ, y.val = -x.val →
      (D.action y).val = -(D.action x).val) :
    ∀ x ∈ D.body.extremePoints ℝ, D.turn x = x := by
  intro x hx
  have hu := D.vertex_unit hx
  have hn := D.unit_ne_zero hu
  have ho : D.step (-x) = - D.step x :=
    hodd ⟨x,hx⟩ ⟨-x,D.neg_vertex hx⟩ rfl
  have he : D.step (D.step x) = D.step x := by
    apply neg_injective
    rw [D.step_sq hn, ← D.normalize_neg, ← D.dihedral]
    exact ho
  apply D.fixed_ray hu
  exact he.symm.trans ((congrArg D.step he).symm.trans (D.step_cube hu))

/-- On a chamber the map is linear. A linear map that fixes all vertices
of an exposed face fixes the whole face by Krein--Milman. -/
theorem fixes_boundary
    (hv : ∀ x ∈ D.body.extremePoints ℝ, D.turn x = x)
    {x : Space d} (hx : D.gauge x = 1) : D.turn x = x := by
  obtain ⟨i,hi⟩ := D.attained x
  obtain ⟨L,hL⟩ := D.linear i
  let F := D.cut {i}
  have hf : IsExposed ℝ D.body F := D.cut_exposed _
  have hxF : x ∈ F :=
    ⟨D.body_iff.mpr hx.le, Set.singleton_subset_iff.mpr (hi.trans hx)⟩
  have hlin (y : Space d) (hy : y ∈ F) : D.turn y = L y := by
    apply hL
    have ht : D.form i y = 1 := hy.2 (Set.mem_singleton i)
    exact le_antisymm (D.le_gauge _ _) ((D.body_iff.mp hy.1).trans ht.ge)
  let K := {y : Space d | L y = y}
  have hclosed : IsClosed K := isClosed_eq L.continuous continuous_id
  have hconv : Convex ℝ K := by
    intro y hy z hz a b _ _ _
    change L y = y at hy
    change L z = z at hz
    change L (a • y + b • z) = _
    rw [map_add, map_smul, map_smul, hy, hz]
  have hk : F.extremePoints ℝ ⊆ K := by
    intro y hy
    exact (hlin y hy.1).symm.trans (hv y (hf.isExtreme.extremePoints_subset_extremePoints hy))
  have hall : F ⊆ K := by
    have hkm := closure_convexHull_extremePoints (hf.isCompact D.compact) (hf.convex D.convex)
    rw [← hkm]
    exact closure_minimal (convexHull_min hk hconv) hclosed
  exact (hlin x hxF).trans (hall hxF)

theorem not_odd :
    ¬ ∀ x y : D.body.extremePoints ℝ, y.val = -x.val →
      (D.action y).val = -(D.action x).val := by
  intro hodd
  obtain ⟨x,hx⟩ := D.moves
  have hn : x ≠ 0 := fun he => hx (by rw [he, D.turn_zero])
  have ht := D.gauge_pos hn
  have hb := D.fixes_boundary (D.fixes_vertices hodd) (D.normalize_gauge hn)
  unfold normalize at hb
  rw [D.hom _ (inv_pos.mpr ht)] at hb
  have hc := congrArg (fun y => D.gauge x • y) hb
  exact hx (by simpa only [smul_inv_smul₀ ht.ne'] using hc)

/-- The data produce an explicit polytope and an explicit permutation.
The failure occurs on at least one pair of vertices. -/
theorem witness :
    ∃ x y : D.body.extremePoints ℝ, y.val = -x.val ∧
      (D.action y).val ≠ -(D.action x).val := by
  by_contra! h
  exact D.not_odd h

end FanData

/-- A conditional refutation of the exact MathOverflow statement. -/
theorem reduction (data : ∃ n : ℕ, Nonempty (FanData 6 n)) :
    ¬ (type_of% @OMA.S_mo_223642.main) := by
  obtain ⟨n, ⟨D⟩⟩ := data
  intro positive
  exact D.not_odd (positive 6 D.body D.finite_hull (fun _ hx => D.symmetric hx)
    D.action D.action_face)

end AntipodalPolytope

#print axioms AntipodalPolytope.reduction
