import PLAction

/-!
# Continuous selection from finite lists of linear maps

Author: GPT 6.3 Astra
Credit: @TommyMaHaoKun
Source: https://mathoverflow.net/questions/223642

For a continuous map that at each point agrees with one member of a
finite list of linear maps, each coordinate is a difference of two
maxima of linear forms. The argument below only uses line segments.
-/

open OMA.S_mo_223642 Set Filter
open scoped Topology

noncomputable section

namespace AntipodalPolytope

/-- A continuous selection from a finite list of linear forms. -/
structure Selector (d n : ℕ) where
  L : Fin n → StrongDual ℝ (Space d)
  f : Space d → ℝ
  cont : Continuous f
  active : ∀ x, ∃ i, L i x = f x

namespace Selector

variable {d n : ℕ} (D : Selector d n)

/-- An affine function agreeing with a moving continuous graph is active
near a point only if it can agree at that point. -/
private theorem local_active {n : ℕ} (h : ℝ → ℝ) (q : Fin n → ℝ → ℝ)
    (hc : Continuous h) (qc : ∀ i, Continuous (q i)) (t : ℝ) :
    ∀ᶠ u in 𝓝 t, ∀ i, q i u = h u → q i t = h t := by
  apply Filter.eventually_all.mpr
  intro i
  by_cases hi : q i t = h t
  · exact Filter.Eventually.of_forall fun _ _ => hi
  · have hu := (isClosed_eq (qc i) hc).isOpen_compl.eventually_mem hi
    exact hu.mono fun u hu' he => False.elim (hu' he)

/-- A continuous choice of finitely many affine functions on the interval
with both endpoint values zero has a branch nonnegative at the left and
nonpositive at the right. -/
private theorem crossing {n : ℕ} (a b : Fin n → ℝ) (h : ℝ → ℝ)
    (hc : Continuous h) (hl : h 0 = 0) (hr : h 1 = 0)
    (hsel : ∀ t, ∃ i, (1 - t) * a i + t * b i = h t) :
    ∃ i, 0 ≤ a i ∧ b i ≤ 0 := by
  by_contra! hn
  let q : Fin n → ℝ → ℝ := fun i t => (1 - t) * a i + t * b i
  have qc : ∀ i, Continuous (q i) := by intro i; unfold q; fun_prop
  let U := {i | 0 < b i}
  let E := ⋃ i ∈ U, {t | q i t = h t}
  have hE : IsClosed E := (Set.toFinite U).isClosed_biUnion fun i _ => isClosed_eq (qc i) hc
  let S := Set.Icc (0:ℝ) 1 ∩ {t | 0 ≤ h t} ∩ E
  have hs : IsCompact S :=
    (isCompact_Icc.inter_right (isClosed_le continuous_const hc)).inter_right hE
  have h0 : 0 ∈ S := by
    obtain ⟨i, hi⟩ := hsel 0
    have ha : a i = 0 := by simpa [hl] using hi
    exact ⟨⟨⟨le_rfl, zero_le_one⟩, hl.ge⟩, mem_iUnion₂.mpr ⟨i, hn i ha.ge, hi⟩⟩
  obtain ⟨t, ⟨⟨⟨ht0, ht1⟩, ht⟩, he⟩, hmax⟩ :=
    hs.exists_isMaxOn ⟨0, h0⟩ (continuous_id.continuousOn)
  change 0 ≤ h t at ht
  have hlt : t < 1 := by
    refine lt_of_le_of_ne ht1 ?_
    rintro rfl
    obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.mp he
    have hb : b i = 0 := by simpa [q, hr] using (show q i 1 = h 1 from hqi)
    exact ne_of_gt (show 0 < b i from hi) hb
  have hall : ∀ᶠ u in 𝓝[>] t, ∀ i, q i u = h u → q i t = h t :=
    (local_active h q hc qc t).filter_mono nhdsWithin_le_nhds
  have hioc : ∀ᶠ u in 𝓝[>] t, u ∈ Ioc t 1 := Ioc_mem_nhdsGT hlt
  obtain ⟨u, hact, htu, hu1⟩ := (hall.and hioc).exists
  obtain ⟨i, hi⟩ := hsel u
  have hit : (1 - t) * a i + t * b i = h t := hact i hi
  have hib : 0 < b i := by
    by_contra! him
    have hia : a i < 0 := lt_of_not_ge fun hai => (hn i hai).not_ge him
    have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hia
    exact (not_lt_of_ge ht) (hit ▸ add_neg_of_neg_of_nonpos hneg
      (mul_nonpos_of_nonneg_of_nonpos ht0 him))
  have hu : 0 ≤ h u := by
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hlt)
    rw [← hi]
    have hh : 0 ≤ (1 - u) * ((1 - t) * a i + t * b i) :=
      mul_nonneg (sub_nonneg.mpr hu1) (hit.symm ▸ ht)
    nlinarith only [hh, mul_nonneg (sub_nonneg.mpr htu.le) hib.le]
  have hus : u ∈ S :=
    ⟨⟨⟨ht0.trans htu.le, hu1⟩, hu⟩, mem_iUnion₂.mpr ⟨i, hib, hi⟩⟩
  exact htu.not_ge (hmax hus)

theorem straddling (x y : Space d) : ∃ i, D.f x ≤ D.L i x ∧ D.L i y ≤ D.f y := by
  let h : ℝ → ℝ := fun t => D.f ((1 - t) • x + t • y) - ((1 - t) * D.f x + t * D.f y)
  have hc : Continuous h := by
    unfold h
    have hfc := D.cont
    fun_prop
  have hsel : ∀ t, ∃ i, (1 - t) * (D.L i x - D.f x) + t * (D.L i y - D.f y) = h t := by
    intro t
    obtain ⟨i, hi⟩ := D.active ((1 - t) • x + t • y)
    refine ⟨i, ?_⟩
    unfold h
    rw [← hi, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  obtain ⟨i, hp, hm⟩ := crossing (fun i => D.L i x - D.f x)
    (fun i => D.L i y - D.f y) h hc (by simp [h]) (by simp [h]) hsel
  exact ⟨i, sub_nonneg.mp hp, sub_nonpos.mp hm⟩

abbrev Signs (n : ℕ) := Fin n → Fin n → Bool

def signs (x : Space d) : Signs n := fun i j => decide (D.L j x ≤ D.L i x)

def signed (s : Signs n) (i j : Fin n) : StrongDual ℝ (Space d) :=
  if s i j then D.L i - D.L j else D.L j - D.L i

def slope (s : Signs n) : StrongDual ℝ (Space d) := ∑ i, ∑ j, D.signed s i j

def bend (x : Space d) : ℝ := ∑ i, ∑ j, |D.L i x - D.L j x|

def gap (s : Signs n) (x : Space d) (i j : Fin n) : ℝ :=
  |D.L i x - D.L j x| - D.signed s i j x

theorem gap_nonneg (s : Signs n) (x : Space d) (i j : Fin n) :
    0 ≤ D.gap s x i j := by
  unfold gap signed
  split
  · exact sub_nonneg.mpr (le_abs_self _)
  · rw [abs_sub_comm]
    exact sub_nonneg.mpr (le_abs_self _)

theorem sum_gap (s : Signs n) (x : Space d) :
    D.bend x - D.slope s x = ∑ i, ∑ j, D.gap s x i j := by
  simp only [bend, slope, sum_apply, gap, Finset.sum_sub_distrib]

theorem slope_le (s : Signs n) (x : Space d) : D.slope s x ≤ D.bend x := by
  apply sub_nonneg.mp
  rw [D.sum_gap]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => D.gap_nonneg s x i j

theorem slope_exact (x : Space d) : D.slope (D.signs x) x = D.bend x := by
  simp only [slope, sum_apply, bend]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : D.L j x ≤ D.L i x
  · simp [signed, signs, h, abs_of_nonneg (sub_nonneg.mpr h)]
  · simp [signed, signs, h, abs_of_neg (sub_neg.mpr (not_le.mp h))]

theorem gap_le (s : Signs n) (x : Space d) (i j : Fin n) :
    D.gap s x i j ≤ D.bend x - D.slope s x := by
  rw [D.sum_gap]
  exact (Finset.single_le_sum (f := D.gap s x i)
    (fun _ _ => D.gap_nonneg _ _ _ _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun p => ∑ q, D.gap s x p q)
        (fun _ _ => Finset.sum_nonneg fun _ _ => D.gap_nonneg _ _ _ _) (Finset.mem_univ i))

theorem corrected_le (x : Space d) (p : Fin n) (hp : D.L p x = D.f x) (y : Space d) :
    D.L p y + D.slope (D.signs x) y ≤ D.f y + D.bend y := by
  obtain ⟨i, hi, hj⟩ := D.straddling x y
  have h : D.L p x ≤ D.L i x := hp.le.trans hi
  have g := D.gap_le (D.signs x) y i p
  simp only [gap, signed, signs, decide_eq_true h, if_true, sub_apply] at g
  linarith [abs_nonneg (D.L i y - D.L p y)]

open Classical in
/-- Keep only slopes that occur at a point. Fill unused slots with a
supporting slope at zero to keep all rows the same length. -/
def corrected (p : Fin n) (s : Signs n) : StrongDual ℝ (Space d) :=
  if ∃ x, D.L p x = D.f x ∧ s = D.signs x then
    D.L p + D.slope s
  else D.L (D.active 0).choose + D.slope (D.signs 0)

theorem corrected_bound (p : Fin n) (s : Signs n) (y : Space d) :
    D.corrected p s y ≤ D.f y + D.bend y := by
  unfold corrected
  split
  · next h =>
      obtain ⟨x, hp, rfl⟩ := h
      exact D.corrected_le _ _ hp _
  · exact D.corrected_le _ _ (D.active 0).choose_spec _

theorem corrected_exact (x : Space d) (p : Fin n) (hp : D.L p x = D.f x) :
    D.corrected p (D.signs x) x = D.f x + D.bend x := by
  unfold corrected
  rw [if_pos ⟨x, hp, rfl⟩, add_apply, hp, D.slope_exact]

end Selector

/-- A continuous map whose value at any point is given by a member
of a finite list of linear maps, with the dihedral action identities. -/
structure FiniteTurn (d n : ℕ) where
  turn : Space d → Space d
  cont : Continuous turn
  linear : Fin n → Space d →L[ℝ] Space d
  active : ∀ x, ∃ j, linear j x = turn x
  cube : ∀ x, turn (turn (turn x)) = x
  dihedral : ∀ x, turn (-x) = -turn (turn x)
  moves : ∃ x, turn x ≠ x

namespace FiniteTurn

variable {d n : ℕ} (D : FiniteTurn d n)

def coord (i : Fin d) : Selector d n where
  L := fun p => (EuclideanSpace.proj i).comp (D.linear p)
  f := fun x => D.turn x i
  cont := (EuclideanSpace.proj i).continuous.comp D.cont
  active := by
    intro x
    obtain ⟨p, hp⟩ := D.active x
    exact ⟨p, by rw [ContinuousLinearMap.comp_apply, hp]; rfl⟩

abbrev Row (d : ℕ) := Fin d ⊕ Fin d ⊕ Fin d
abbrev Column (n : ℕ) := Fin n × Selector.Signs n × Bool

/-- Two rows express each coordinate of the map as a difference of
maxima. The last group of rows supplies a lower bound on the gauge. -/
def value : Row d → Space d → ℝ
  | .inl i, x => D.turn x i + (D.coord i).bend x
  | .inr (.inl i), x => (D.coord i).bend x
  | .inr (.inr i), x => |x i|

def form : Row d → Column n → StrongDual ℝ (Space d)
  | .inl i, u => (D.coord i).corrected u.1 u.2.1
  | .inr (.inl i), u => (D.coord i).slope u.2.1
  | .inr (.inr i), u => if u.2.2 then EuclideanSpace.proj i else -EuclideanSpace.proj i

def weight : Row d → Space d
  | .inl i => EuclideanSpace.basisFun (Fin d) ℝ i
  | .inr (.inl i) => -EuclideanSpace.basisFun (Fin d) ℝ i
  | .inr (.inr _) => 0

theorem le_value (j : Row d) (u : Column n) (x : Space d) : D.form j u x ≤ D.value j x := by
  rcases j with i | (i | i)
  · exact (D.coord i).corrected_bound _ _ _
  · exact (D.coord i).slope_le _ _
  · rw [form, value]
    split
    · exact le_abs_self _
    · exact neg_le_abs _

theorem attained (j : Row d) (x : Space d) : ∃ u, D.form j u x = D.value j x := by
  obtain ⟨p, hp⟩ := D.active x
  rcases j with i | (i | i)
  · obtain ⟨q, hq⟩ := (D.coord i).active x
    exact ⟨(q, (D.coord i).signs x, false), (D.coord i).corrected_exact x q hq⟩
  · exact ⟨(p, (D.coord i).signs x, false), (D.coord i).slope_exact x⟩
  · by_cases h : 0 ≤ x i
    · exact ⟨(p, (D.coord i).signs x, true), (abs_of_nonneg h).symm⟩
    · exact ⟨(p, (D.coord i).signs x, false), (abs_of_neg (not_le.mp h)).symm⟩

theorem expansion (x : Space d) : D.turn x = ∑ j, D.value j x • weight j := by
  simp only [Fintype.sum_sum_type, value, weight, smul_neg, smul_zero, Finset.sum_const_zero,
    add_zero, add_smul, Finset.sum_add_distrib, Finset.sum_neg_distrib, add_neg_cancel_right]
  simpa only [EuclideanSpace.basisFun_repr] using
    ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (D.turn x)).symm

theorem even_nonneg (j : Row d) (x : Space d) : 0 ≤ D.value j x + D.value j (-x) := by
  obtain ⟨u, hu⟩ := D.attained j x
  have h := D.le_value j u (-x)
  rw [map_neg, hu] at h
  linarith

theorem norm_bound (x : Space d) : ‖x‖ ≤ ∑ i, |x i| := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have h := norm_sum_le Finset.univ (fun i => e.repr x i • e i)
  rw [e.sum_repr] at h
  simpa only [e, EuclideanSpace.basisFun_repr, norm_smul, Real.norm_eq_abs,
    OrthonormalBasis.norm_eq_one, mul_one] using h

theorem lower (x : Space d) : ‖x‖ ≤ ∑ j, (D.value j x + D.value j (-x)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  apply le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => D.even_nonneg _ _)
  apply le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => D.even_nonneg _ _)
  exact (norm_bound x).trans (Finset.sum_le_sum fun i _ =>
    le_add_of_nonneg_right (abs_nonneg ((-x) i)))

def presentation : PLAction d (Fintype.card (Row d)) (Fintype.card (Column n)) :=
  let e := (Fintype.equivFin (Row d)).symm
  let g := (Fintype.equivFin (Column n)).symm
  { form := fun j u => D.form (e j) (g u)
    value := fun j => D.value (e j)
    le_value := fun _ _ _ => D.le_value _ _ _
    attained := by
      intro j x
      obtain ⟨u, hu⟩ := D.attained (e j) x
      exact ⟨g.symm u, by rw [Equiv.apply_symm_apply, hu]⟩
    weight := fun j => weight (e j)
    turn := D.turn
    expansion := by
      intro x
      rw [e.sum_comp (fun j => D.value j x • weight j)]
      exact D.expansion x
    cube := D.cube
    dihedral := D.dihedral
    moves := D.moves
    lower := by
      intro x
      rw [e.sum_comp (fun j => D.value j x + D.value j (-x))]
      exact D.lower x }

end FiniteTurn

/-- The sole input is a dihedral action with standard antipode and
a nonidentity continuous generator chosen from finitely many linear maps. -/
theorem action_reduction (input : ∃ n, Nonempty (FiniteTurn 6 n)) :
    ¬ (type_of% @OMA.S_mo_223642.main) := by
  obtain ⟨n, ⟨D⟩⟩ := input
  exact pl_reduction ⟨_, _, ⟨D.presentation⟩⟩

end AntipodalPolytope

#print axioms AntipodalPolytope.action_reduction
