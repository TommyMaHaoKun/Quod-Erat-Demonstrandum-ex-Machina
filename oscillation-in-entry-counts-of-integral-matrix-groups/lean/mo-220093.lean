import OMAStatements.S_mo_220093

/-!
# Oscillation in integral matrix counts
GPT 6.3 Astra

A conditional negative solution to MathOverflow 220093. See paper.tex for
the mathematical proof of SparseCentralPowers. All steps from this central
power statement to the negation of the imported declaration are formalized
here. The stronger accumulation-interval theorem is in the paper.

The imported module supplies IntegerMatrices, matrixCount, and the type of
the question. No theorem asserting convergence is used as evidence.
-/

/-! The parabolic representation used to disprove MathOverflow 220093. -/

namespace Astra220093

open OMA.S_mo_220093 Matrix

abbrev Triple := ℤ × ℤ × ℤ

def quadratic (x : Triple) (e : ℤ) : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 2*x.1, 2*x.2.1, 2*x.2.2, x.1^2 + x.2.1^2 + x.2.2^2 + e;
     0, 1, 0, 0, x.1;
     0, 0, 1, 0, x.2.1;
     0, 0, 0, 1, x.2.2;
     0, 0, 0, 0, 1]

theorem quadratic_zero : quadratic 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [quadratic, Matrix.one_apply]

set_option maxHeartbeats 1500000 in
theorem quadratic_add (x y : Triple) (e f : ℤ) :
    quadratic (x + y) (e + f) = quadratic x e * quadratic y f := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [quadratic, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

def short {ι : Type*} (M : Matrix ι ι ℤ) (b : ℕ) : Prop :=
  ∀ i j, |M i j| ≤ (b : ℤ)

theorem short_quadratic (x : Triple) (e : ℤ) {b : ℕ} (hb : 1 ≤ b) :
    short (quadratic x e) b ↔
    |2*x.1| ≤ (b : ℤ) ∧ |2*x.2.1| ≤ (b : ℤ) ∧ |2*x.2.2| ≤ (b : ℤ) ∧
    |x.1^2 + x.2.1^2 + x.2.2^2 + e| ≤ (b : ℤ) := by
  constructor
  · intro h
    exact ⟨h 0 1, h 0 2, h 0 3, h 0 4⟩
  · rintro ⟨h1, h2, h3, h4⟩ i j
    norm_num at h1 h2 h3
    fin_cases i <;> fin_cases j <;> norm_num [quadratic] <;> omega

theorem short_pair {m n : ℕ}
    (M : Matrix (Fin m) (Fin m) ℤ) (N : Matrix (Fin n) (Fin n) ℤ) (b : ℕ) :
    short (Matrix.fromBlocks M 0 0 N) b ↔ short M b ∧ short N b := by
  constructor
  · intro h
    exact ⟨fun i j => h (.inl i) (.inl j), fun i j => h (.inr i) (.inr j)⟩
  · rintro ⟨hM, hN⟩ (i | i) (j | j)
    · exact hM i j
    · simp
    · simp
    · exact hN i j

theorem short_reindex {ι κ : Type*} (e : ι ≃ κ) (M : Matrix ι ι ℤ) (b : ℕ) :
    short (Matrix.reindex e e M) b ↔ short M b := by
  constructor
  · intro h i j
    simpa [Matrix.reindex_apply] using h (e i) (e j)
  · intro h i j
    exact h (e.symm i) (e.symm j)

abbrev MZ (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

variable {P : Type*} [Group P]

def assemble {m n : ℕ} (A : P →* MZ m) (B : P →* MZ n) :
    P →* MZ (m + n) where
  toFun p := Matrix.reindexRingEquiv ℤ finSumFinEquiv (Matrix.fromBlocks (A p) 0 0 (B p))
  map_one' := by rw [map_one, map_one, Matrix.fromBlocks_one, map_one]
  map_mul' := by
    intro p q
    rw [← map_mul, Matrix.fromBlocks_multiply, map_mul, map_mul]
    simp

theorem short_assemble {m n : ℕ} (A : P →* MZ m) (B : P →* MZ n) (p : P) (b : ℕ) :
    short (assemble A B p) b ↔ short (A p) b ∧ short (B p) b :=
  (short_reindex finSumFinEquiv (Matrix.fromBlocks (A p) 0 0 (B p)) b).trans
    (short_pair (A p) (B p) b)

abbrev Box (P : Type*) := P × Multiplicative Triple

variable (A : P →* MZ 4) (χ : P →* Multiplicative ℤ)

def unipotent : Box P →* MZ 5 where
  toFun y := quadratic y.2.toAdd (χ y.1).toAdd
  map_one' := by
    change quadratic 0 (χ 1).toAdd = 1
    rw [map_one]
    exact quadratic_zero
  map_mul' := by
    intro y z
    change quadratic (y.2.toAdd + z.2.toAdd) (χ (y.1 * z.1)).toAdd = _
    rw [map_mul]
    exact quadratic_add _ _ _ _

def representation : Box P →* IntegerMatrices 9 :=
  (assemble (A.comp (MonoidHom.fst P (Multiplicative Triple))) (unipotent χ)).toHomUnits

abbrev Γ := (representation A χ).range

def point (p : P) (x : Triple) : Γ A χ :=
  (representation A χ).rangeRestrict (p, Multiplicative.ofAdd x)

theorem all_points (g : Γ A χ) : ∃ p x, point A χ p x = g := by
  obtain ⟨⟨p, x⟩, hx⟩ := (representation A χ).rangeRestrict_surjective g
  exact ⟨p, x.toAdd, hx⟩

theorem point_inj (p : P) : Function.Injective (point A χ p) := by
  intro x y he
  have h := congrArg (fun g : Γ A χ => (g.val : MZ 9)) he
  let e : (Fin 4 ⊕ Fin 5) ≃ Fin 9 := finSumFinEquiv
  have h' : (Matrix.fromBlocks (A p) 0 0 (quadratic x (χ p).toAdd)) =
      Matrix.fromBlocks (A p) 0 0 (quadratic y (χ p).toAdd) :=
    (Matrix.reindexRingEquiv ℤ e).injective h
  have hu : quadratic x (χ p).toAdd = quadratic y (χ p).toAdd := by
    ext i j
    exact congrArg (fun M => M (.inr i) (.inr j)) h'
  exact Prod.ext (congrArg (fun M => M 1 4) hu)
    (Prod.ext (congrArg (fun M => M 2 4) hu) (congrArg (fun M => M 3 4) hu))

theorem short_point (p : P) (x : Triple) {b : ℕ} (hb : 1 ≤ b) :
    short ((point A χ p x).val : MZ 9) b ↔ short (A p) b ∧
    |2*x.1| ≤ (b : ℤ) ∧ |2*x.2.1| ≤ (b : ℤ) ∧ |2*x.2.2| ≤ (b : ℤ) ∧
    |x.1^2 + x.2.1^2 + x.2.2^2 + (χ p).toAdd| ≤ (b : ℤ) :=
  (short_assemble (A.comp (MonoidHom.fst P (Multiplicative Triple)))
    (unipotent χ) (p, Multiplicative.ofAdd x) b).trans
    (and_congr_right fun _ => short_quadratic x (χ p).toAdd hb)

theorem fg_Γ [Group.FG P] : (Γ A χ).FG :=
  (Group.fg_iff_subgroup_fg _).mp inferInstance

end Astra220093

namespace Astra220093

open Filter
open scoped Topology

theorem low_subsequence {c n : ℕ} (hc : 125^5 < c) (hn : 0 < n) (h : n ≤ 125*c^7) :
    Real.log (n : ℝ) / Real.log ((c^4 : ℕ) : ℝ) < 9/5 := by
  have hp : 1 < (c : ℝ) := by exact_mod_cast (show 1 < c by omega)
  have hw : (125 : ℝ)^5 < c := by exact_mod_cast hc
  have hlog := Real.log_lt_log (by positivity) hw
  rw [Real.log_pow] at hlog
  have hu : (n : ℝ) ≤ 125 * (c : ℝ)^7 := by exact_mod_cast h
  have hu' := Real.log_le_log (by positivity) hu
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hu'
  rw [Nat.cast_pow, Real.log_pow]
  apply (div_lt_iff₀ (mul_pos (by norm_num) (Real.log_pos hp))).mpr
  norm_num at hlog hu' ⊢
  linarith

theorem high_subsequence {r n : ℕ} (hr : 9^10 * 2^19 < r) (h : r^2 ≤ 9*n) :
    19/10 < Real.log (n : ℝ) / Real.log ((2*r : ℕ) : ℝ) := by
  have hp : 1 < (r : ℝ) := by exact_mod_cast (show 1 < r by omega)
  have hn : 0 < n := Nat.pos_of_ne_zero fun he => by
    rw [he, mul_zero] at h
    exact (not_lt_of_ge h) (by positivity)
  have hw : (9 : ℝ)^10 * 2^19 < r := by exact_mod_cast hr
  have hlog := Real.log_lt_log (by positivity) hw
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  have hl : (r : ℝ)^2 ≤ 9 * (n : ℝ) := by exact_mod_cast h
  have hl' := Real.log_le_log (by positivity) hl
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at hl'
  rw [Nat.cast_mul, Nat.cast_ofNat]
  apply (lt_div_iff₀ (Real.log_pos (by linarith : (1 : ℝ) < 2 * r))).mpr
  rw [Real.log_mul (by norm_num) (by positivity)]
  norm_num at hlog hl' ⊢
  linarith

theorem no_limit (E : ℕ → ℕ)
    (hl : ∀ u : ℕ, ∃ c ≥ u, 0 < E (c^4) ∧ E (c^4) ≤ 125*c^7)
    (hh : ∀ u : ℕ, ∃ r ≥ u, r^2 ≤ 9 * E (2*r)) :
    ¬ ∃ a : ℝ, Tendsto (fun b : ℕ => Real.log (E b : ℝ) / Real.log (b : ℝ)) atTop (𝓝 a) := by
  rintro ⟨a, ha⟩
  rcases lt_or_ge a (19/10) with ht | ht
  · obtain ⟨u, hu⟩ := eventually_atTop.1 (ha.eventually_lt_const ht)
    obtain ⟨r, hr, hh'⟩ := hh (u+9^10*2^19+1)
    exact (not_lt_of_ge (hu (2*r) (by omega)).le) (high_subsequence (by omega) hh')
  · obtain ⟨u, hu⟩ := eventually_atTop.1 (ha.eventually_const_lt (by linarith : 9/5 < a))
    obtain ⟨c, hc, hn, hl'⟩ := hl (u+125^5+1)
    have hc' : u ≤ c^4 := le_trans (by omega : u ≤ c) (Nat.le_self_pow (by norm_num) c)
    exact (not_lt_of_ge (hu (c^4) hc').le) (low_subsequence (by omega) hn hl')

end Astra220093

/-! A direct integral representation with adjustable expansion on all reduced words. -/
namespace Astra220093

open Matrix

abbrev Letter (r : ℕ) := Fin r × Bool
variable {r : ℕ}

def flipLetter (s : Letter r) : Letter r := (s.1, !s.2)

def index (s : Letter r) : ℕ := 2*s.1.val + if s.2 then 1 else 2

def center (d : ℕ) (s : Letter r) : ℤ := ((d : ℤ)+1) * index s

theorem index_inj : Function.Injective (index (r := r)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  cases a <;> cases b <;> simp [index] at h ⊢ <;> omega

theorem center_large (d : ℕ) (s : Letter r) : (d : ℤ)+1 ≤ center d s := by
  have h : 1 ≤ index s := by unfold index; split <;> omega
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast h)

theorem center_dist (d : ℕ) {s t : Letter r} (h : s ≠ t) :
    (d : ℤ)+1 ≤ |center d s - center d t| := by
  have hi : index s ≠ index t := fun e => h (index_inj e)
  have hd : 1 ≤ |(index s : ℤ) - index t| := by
    have := abs_pos.mpr (show (index s : ℤ) - index t ≠ 0 by omega)
    omega
  unfold center
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d : ℤ)+1)]
  exact le_mul_of_one_le_right (by positivity) hd

def raw (a b : ℤ) : MZ 2 := !![a, -1-a*b; 1, -b]

def signed (d : ℕ) (s : Letter r) : MZ 2 :=
  if s.2 then raw (center d s) (center d (flipLetter s))
  else -raw (center d s) (center d (flipLetter s))

theorem raw_inverse (a b : ℤ) : raw a b * raw b a = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [raw, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  ring

def letterUnit (d : ℕ) (i : Fin r) : (MZ 2)ˣ where
  val := raw (center d (i,true)) (center d (i,false))
  inv := -raw (center d (i,false)) (center d (i,true))
  val_inv := by rw [mul_neg, raw_inverse, neg_neg]
  inv_val := by rw [neg_mul, raw_inverse, neg_neg]

def rho (d : ℕ) : FreeGroup (Fin r) →* MZ 2 :=
  (Units.coeHom _).comp (FreeGroup.lift (letterUnit d))

theorem rho_cons (d : ℕ) (s : Letter r) (w : List (Letter r)) :
    rho d (FreeGroup.mk (s :: w)) = signed d s * rho d (FreeGroup.mk w) := by
  unfold rho
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.lift_mk, FreeGroup.lift_mk,
    List.map_cons, List.prod_cons, map_mul]
  rcases s with ⟨i,b⟩
  cases b <;> rfl

theorem rho_empty (d : ℕ) : rho (r := r) d (FreeGroup.mk []) = 1 := by
  exact map_one _

theorem column_step (d : ℕ) (s : Letter r) (M : MZ 2) :
    |(signed d s * M) 1 0| = |M 0 0 - center d (flipLetter s) * M 1 0| ∧
    |(signed d s * M) 0 0 - center d s * (signed d s * M) 1 0| = |M 1 0| := by
  let a := center d s
  let b := center d (flipLetter s)
  have h : (raw a b * M) 1 0 = M 0 0 - b * M 1 0 := by
    simp [raw, Matrix.mul_apply, Fin.sum_univ_succ]
    ring
  have h' : (raw a b * M) 0 0 - a * (raw a b * M) 1 0 = -M 1 0 := by
    rw [h]
    simp [raw, Matrix.mul_apply, Fin.sum_univ_succ]
    ring
  unfold signed
  split
  · exact ⟨congrArg abs h, by rw [h', abs_neg]⟩
  · rw [neg_mul, Matrix.neg_apply, Matrix.neg_apply, abs_neg]
    refine ⟨congrArg abs h, ?_⟩
    change |-(raw a b * M) 0 0 - a * -(raw a b * M) 1 0| = _
    rw [show -(raw a b * M) 0 0 - a * -(raw a b * M) 1 0 =
      -((raw a b * M) 0 0 - a * (raw a b * M) 1 0) by ring, h', neg_neg]

theorem expand_int {d : ℕ} {a b x y : ℤ} (hd : (d : ℤ)+1 ≤ |a-b|)
    (hc : |x-a*y| ≤ |y|) :
    (d : ℤ)*|y| ≤ |x-b*y| := by
  have h : |(a-b)*y| ≤ |x-b*y| + |x-a*y| := by
    rw [show (a-b)*y = (x-b*y) - (x-a*y) by ring]
    exact abs_sub _ _
  rw [abs_mul] at h
  nlinarith [mul_le_mul_of_nonneg_right hd (abs_nonneg y)]

theorem not_flip {s t : Letter r} (h : s.1 = t.1 → s.2 = t.2) : t ≠ flipLetter s := by
  intro he
  subst t
  have := h rfl
  simp [flipLetter] at this

theorem column_induction {d : ℕ} (hd : 1 ≤ d) (s : Letter r) (w : List (Letter r))
    (hw : FreeGroup.IsReduced (s :: w)) :
    let M := rho d (FreeGroup.mk (s :: w))
    |M 0 0 - center d s * M 1 0| ≤ |M 1 0| ∧ (d : ℤ)^w.length ≤ |M 1 0| := by
  induction w generalizing s with
  | nil =>
    dsimp only
    rw [rho_cons, rho_empty, (column_step _ _ _).2, (column_step _ _ _).1]
    norm_num [Matrix.one_apply]
  | cons t w ih =>
    obtain ⟨hst, htw⟩ := FreeGroup.isReduced_cons_cons.mp hw
    obtain ⟨h,h'⟩ := ih t htw
    have hex := expand_int (center_dist d (not_flip hst)) h
    dsimp only
    rw [rho_cons, (column_step _ _ _).2, (column_step _ _ _).1]
    constructor
    · exact le_trans (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hd)) hex
    · rw [List.length_cons, pow_succ']
      exact (mul_le_mul_of_nonneg_left h' (by positivity)).trans hex

theorem rho_expands {d b : ℕ} (hd : 1 ≤ d) {u : FreeGroup (Fin r)}
    (h : short (rho d u) b) :
    d^u.toWord.length ≤ b := by
  have aux : ∀ w : List (Letter r), FreeGroup.IsReduced w →
      (d : ℤ)^w.length ≤ |(rho d (FreeGroup.mk w)) 0 0| := by
    rintro (_ | ⟨s,w⟩) hw
    · rw [rho_empty]
      norm_num
    · obtain ⟨h1,h2⟩ := column_induction hd s w hw
      have ha := center_large d s
      have he := expand_int (b := 0) (d := d) (a := center d s)
        (by rw [sub_zero, abs_of_nonneg (by omega : 0 ≤ center d s)]; exact ha) h1
      rw [zero_mul, sub_zero] at he
      rw [List.length_cons, pow_succ']
      exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans he
  have hw := aux u.toWord FreeGroup.isReduced_toWord
  rw [FreeGroup.mk_toWord] at hw
  exact_mod_cast hw.trans (h 0 0)

theorem short_mul {M N : MZ 2} {a b : ℕ} (hM : short M a) (hN : short N b) :
    short (M*N) (2*a*b) := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  have h0 := mul_le_mul (hM i 0) (hN 0 j) (abs_nonneg _) (by positivity)
  have h1 := mul_le_mul (hM i 1) (hN 1 j) (abs_nonneg _) (by positivity)
  push_cast
  linarith

theorem rho_bound (r d : ℕ) : ∃ k : ℕ, ∀ u : FreeGroup (Fin r),
    short (rho d u) (2^(k*u.toWord.length)) := by
  let weight : Letter r × Fin 2 × Fin 2 → ℕ :=
    fun t => (signed d t.1 t.2.1 t.2.2).natAbs
  let m := Finset.univ.sup weight
  have hm : ∀ s : Letter r, short (signed d s) m := by
    intro s i j
    have h : (signed d s i j).natAbs ≤ m :=
      Finset.le_sup (f := weight) (Finset.mem_univ (s,i,j))
    simpa using (show ((signed d s i j).natAbs : ℤ) ≤ m by exact_mod_cast h)
  let k := 2*m
  have hk : 2*m ≤ 2^k := (Nat.lt_two_pow_self : k < 2^k).le
  have aux : ∀ w : List (Letter r), short (rho d (FreeGroup.mk w)) (2^(k*w.length)) := by
    intro w
    induction w with
    | nil =>
      rw [rho_empty]
      intro i j
      rw [Matrix.one_apply]
      split <;> norm_num
    | cons s w ih =>
      rw [rho_cons, List.length_cons, Nat.mul_succ, pow_add, mul_comm (2^(k*w.length))]
      intro i j
      exact (short_mul (hm s) ih i j).trans (by exact_mod_cast Nat.mul_le_mul_right _ hk)
  refine ⟨k, fun u => ?_⟩
  have h := aux u.toWord
  rwa [FreeGroup.mk_toWord] at h

end Astra220093

/-!
# Central fibre products

For a map π : F → Q and a central element z of infinite order in Q, a pair
in the fibre product over Q/⟨z⟩ has a well-defined signed discrepancy in ℤ.
The discrepancy is a homomorphism. If F is finitely generated and the kernel
of the composite to Q/⟨z⟩ is finitely normally generated, the fibre product
is finitely generated.
-/

namespace Astra220093

variable {F Q : Type*} [Group F] [Group Q]
variable (π : F →* Q) (z : Q)
variable (hzc : ∀ q : Q, q * z = z * q)
variable (hz : Function.Injective (fun k : ℤ => z ^ k))

include hzc in
private theorem centralPower (q : Q) (k : ℤ) : q * z ^ k = z ^ k * q :=
  (show Commute q z from hzc q).zpow_right k

include hzc in
private theorem gap_mul (x y : F × F) (m n : ℤ)
    (hx : π x.1 * (π x.2)⁻¹ = z ^ m)
    (hy : π y.1 * (π y.2)⁻¹ = z ^ n) :
    π (x * y).1 * (π (x * y).2)⁻¹ = z ^ (m + n) := by
  calc
    _ = π x.1 * (π y.1 * (π y.2)⁻¹) * (π x.2)⁻¹ := by simp [mul_assoc]
    _ = z ^ n * (π x.1 * (π x.2)⁻¹) := by
      rw [hy, centralPower z hzc (π x.1) n, mul_assoc]
    _ = z ^ (m + n) := by rw [hx, add_comm m n, zpow_add]

/-- The fibre product of F with itself over the quotient of Q by ⟨z⟩. -/
def P (hzc : ∀ q : Q, q * z = z * q) : Subgroup (F × F) where
  carrier := { x | ∃ k : ℤ, π x.1 * (π x.2)⁻¹ = z ^ k }
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro x y ⟨m, hx⟩ ⟨n, hy⟩
    exact ⟨m + n, gap_mul π z hzc x y m n hx hy⟩
  inv_mem' := by
    rintro x ⟨m, hx⟩
    refine ⟨-m, ?_⟩
    calc
      _ = (π x.1)⁻¹ * (π x.1 * (π x.2)⁻¹)⁻¹ * π x.1 := by
        simp [mul_assoc]
      _ = z ^ (-m) := by
        rw [hx, ← zpow_neg, centralPower z hzc (π x.1)⁻¹ (-m)]
        simp [mul_assoc]

theorem mem_P_iff (x : F × F) :
    x ∈ P π z hzc ↔ ∃ k : ℤ, π x.1 * (π x.2)⁻¹ = z ^ k := Iff.rfl

private noncomputable def exponent (x : P π z hzc) : ℤ :=
  Classical.choose ((mem_P_iff π z hzc x.val).mp x.property)

private theorem exponent_spec (x : P π z hzc) :
    π x.val.1 * (π x.val.2)⁻¹ = z ^ exponent π z hzc x :=
  Classical.choose_spec ((mem_P_iff π z hzc x.val).mp x.property)

/-- The signed power of z, in the multiplicative presentation of the integers. -/
noncomputable def χ (hzc : ∀ q : Q, q * z = z * q)
    (hz : Function.Injective (fun k : ℤ => z ^ k)) :
    P π z hzc →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (exponent π z hzc x)
  map_one' := by
    change Multiplicative.ofAdd (exponent π z hzc 1) = Multiplicative.ofAdd 0
    apply congrArg Multiplicative.ofAdd
    apply hz
    dsimp only
    rw [← exponent_spec]
    simp
  map_mul' x y := by
    change Multiplicative.ofAdd (exponent π z hzc (x * y)) =
      Multiplicative.ofAdd (exponent π z hzc x + exponent π z hzc y)
    apply congrArg Multiplicative.ofAdd
    apply hz
    dsimp only
    rw [← exponent_spec]
    exact gap_mul π z hzc _ _ _ _ (exponent_spec π z hzc x) (exponent_spec π z hzc y)

theorem χ_spec (x : P π z hzc) :
    π x.val.1 * (π x.val.2)⁻¹ = z ^ (χ π z hzc hz x).toAdd :=
  exponent_spec π z hzc x

theorem χ_eq_iff (x : P π z hzc) (k : ℤ) :
    (χ π z hzc hz x).toAdd = k ↔ π x.val.1 * (π x.val.2)⁻¹ = z ^ k := by
  rw [χ_spec π z hzc hz]
  exact hz.eq_iff.symm

theorem lift_power (x : F) (k : ℤ) (hx : π x = z ^ k) :
    ∃ u : P π z hzc, u.val = (x, 1) ∧ (χ π z hzc hz u).toAdd = k := by
  have h : π x * (π 1)⁻¹ = z ^ k := by simpa using hx
  exact ⟨⟨(x,1), k, h⟩, rfl, (χ_eq_iff π z hzc hz _ k).mpr h⟩

theorem χ_surjective (hπ : Function.Surjective π) :
    Function.Surjective (χ π z hzc hz) := by
  intro a
  obtain ⟨x,hx⟩ := hπ (z ^ a.toAdd)
  obtain ⟨u, -, hu⟩ := lift_power π z hzc hz x a.toAdd hx
  exact ⟨u, congrArg Multiplicative.ofAdd hu⟩

/-- Diagonal generators and lifts of the defining relators generate the fibre product. -/
theorem P_fg [Group.FG F] (R : Set F) (hR : R.Finite)
    (hn : ∀ x : F, x ∈ Subgroup.normalClosure R ↔ ∃ k : ℤ, π x = z ^ k) :
    (P π z hzc).FG := by
  obtain ⟨S, hS, hf⟩ := Group.fg_iff.mp (inferInstance : Group.FG F)
  let d : F →* F × F := (MonoidHom.id F).prod (MonoidHom.id F)
  let l : F →* F × F := (MonoidHom.id F).prod (1 : F →* F)
  let T := (d '' S) ∪ (l '' R)
  let H := Subgroup.closure T
  refine (Subgroup.fg_iff _).mpr ⟨T, le_antisymm ?_ ?_, (hf.image d).union (hR.image l)⟩
  · apply (Subgroup.closure_le _).mpr
    rintro _ (⟨s, -, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact ⟨0, by change π s * (π s)⁻¹ = z ^ (0 : ℤ); simp⟩
    · obtain ⟨k, hk⟩ := (hn r).mp (Subgroup.subset_normalClosure hr)
      exact ⟨k, by change π r * (π 1)⁻¹ = z ^ k; simpa using hk⟩
  · have hd : ∀ x : F, (x, x) ∈ H := by
      have h : Subgroup.closure S ≤ H.comap d :=
        (Subgroup.closure_le _).mpr fun s hs =>
          Subgroup.subset_closure (k := T) (Or.inl ⟨s, hs, rfl⟩)
      intro x
      exact h (show x ∈ Subgroup.closure S by rw [hS]; trivial)
    have hl : Subgroup.normalClosure R ≤ H.comap l := by
      apply (Subgroup.closure_le _).mpr
      intro y hy
      obtain ⟨r, hr, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hy
      obtain ⟨g, rfl⟩ := isConj_iff.mp hc
      have hj : (r, (1 : F)) ∈ H :=
        Subgroup.subset_closure (k := T) (Or.inr ⟨r, hr, rfl⟩)
      change (g * r * g⁻¹, (1 : F)) ∈ H
      simpa using H.mul_mem (H.mul_mem (hd g) hj) (H.inv_mem (hd g))
    rintro ⟨x, y⟩ ⟨k, hk⟩
    have hxy : x * y⁻¹ ∈ Subgroup.normalClosure R :=
      (hn _).mpr ⟨k, by rw [map_mul, map_inv]; exact hk⟩
    have hm : (x * y⁻¹, (1 : F)) ∈ H := hl hxy
    simpa using H.mul_mem hm (hd y)

theorem P_group_fg [Group.FG F] (R : Set F) (hR : R.Finite)
    (hn : ∀ x : F, x ∈ Subgroup.normalClosure R ↔ ∃ k : ℤ, π x = z ^ k) :
    Group.FG (P π z hzc) :=
  (Group.fg_iff_subgroup_fg _).mpr (P_fg π z hzc R hR hn)

/-- A finite presentation of Q on the image generators provides the required relators. -/
theorem P_fg_of_presentation [Group.FG F] (hπ : Function.Surjective π)
    (hk : π.ker.IsFinitelyNormallyGenerated) : Group.FG (P π z hzc) := by
  let hzN : (Subgroup.zpowers z).Normal := by
    constructor
    intro x hx q
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    rw [centralPower z hzc, mul_inv_cancel_right]
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩
  let hzF : Group.FG (Subgroup.zpowers z) :=
    (Group.fg_iff_subgroup_fg _).mpr ((Subgroup.fg_iff _).mpr
      ⟨{z}, (Subgroup.zpowers_eq_closure z).symm, Set.finite_singleton _⟩)
  have hn := (Subgroup.IsFinitelyNormallyGenerated.of_FG (Subgroup.zpowers z)).comap hπ hk
  obtain ⟨R, hR, hnR⟩ := hn
  apply P_group_fg π z hzc R hR
  intro x
  rw [hnR, Subgroup.mem_comap, Subgroup.mem_zpowers_iff]
  exact exists_congr fun _ => eq_comm

/-- Every finitely presented Q admits a finite-rank free cover with this property. -/
theorem exists_free_cover [hQ : Group.IsFinitelyPresented Q] :
    ∃ (r : ℕ) (φ : FreeGroup (Fin r) →* Q), Function.Surjective φ ∧
      Group.FG (P φ z hzc) ∧ Function.Surjective (χ φ z hzc hz) := by
  obtain ⟨r, φ, he, hk⟩ := hQ.out
  exact ⟨r, φ, he, P_fg_of_presentation φ z hzc he hk, χ_surjective φ z hzc hz he⟩

end Astra220093

namespace Astra220093

/-- Store the first n reduced letters, padding the end with none. -/
private def packedWord (r n : ℕ) (g : FreeGroup (Fin r)) (i : Fin n) :
    Option (Fin r × Bool) := g.toWord[i.val]?

private theorem packedWord_injOn (r n : ℕ) :
    Set.InjOn (packedWord r n) {g : FreeGroup (Fin r) | g.toWord.length ≤ n} := by
  intro x hx y hy hxy
  change x.toWord.length ≤ n at hx
  change y.toWord.length ≤ n at hy
  apply FreeGroup.toWord_injective
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · exact congrFun hxy ⟨i, hi⟩
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem wordBall_finite (r n : ℕ) :
    Set.Finite {g : FreeGroup (Fin r) | g.toWord.length ≤ n} :=
  Set.Finite.of_injOn (fun _ _ => Set.mem_univ _) (packedWord_injOn r n) (Set.finite_univ)

theorem wordBall_card_sharp (r n : ℕ) :
    Set.ncard {g : FreeGroup (Fin r) | g.toWord.length ≤ n} ≤ (2 * r + 1) ^ n := by
  have h := Set.ncard_le_ncard_of_injOn (packedWord r n)
    (fun _ _ => Set.mem_univ _) (packedWord_injOn r n)
  simpa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, mul_comm] using h

theorem wordBall_card (r n : ℕ) :
    Set.ncard {g : FreeGroup (Fin r) | g.toWord.length ≤ n} ≤ (2 * r + 2) ^ (n + 1) :=
  (wordBall_card_sharp r n).trans <|
    (Nat.pow_le_pow_left (show 2 * r + 1 ≤ 2 * r + 2 by omega) n).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))

end Astra220093

namespace Astra220093

open OMA.S_mo_220093

abbrev cut {n : ℕ} (G : Subgroup (IntegerMatrices n)) (b : ℕ) :=
  {g : G | short (g.val : MZ n) b}

theorem cut_finite {n : ℕ} (G : Subgroup (IntegerMatrices n)) (b : ℕ) :
    (cut G b).Finite := by
  let f : cut G b → Fin n → Fin n → Set.Icc (-(b : ℤ)) (b : ℤ) :=
    fun g i j => ⟨(g.val.val : MZ n) i j, abs_le.mp (g.property i j)⟩
  have hf : Function.Injective f := by
    intro g h e
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    ext i j
    exact congrArg Subtype.val (congrFun (congrFun e i) j)
  exact Set.finite_coe_iff.mp (Finite.of_injective _ hf)

theorem positive_count {n : ℕ} (G : Subgroup (IntegerMatrices n)) {b : ℕ}
    (hb : 1 ≤ b) : 0 < matrixCount G b := by
  apply (Set.ncard_pos (cut_finite G b)).mpr
  refine ⟨1, ?_⟩
  change short (1 : MZ n) b
  intro i j
  rw [Matrix.one_apply]
  split <;> norm_num
  omega

def coordRange (c : ℕ) : Set ℤ := Set.Icc (-(2*(c : ℤ)^2)) (2*(c : ℤ)^2)

theorem coord_card (c : ℕ) : (coordRange c).ncard = 4*c^2+1 := by
  unfold coordRange
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
  rw [show (2*(c : ℤ)^2 + 1 - -(2*(c : ℤ)^2)) = ((4*c^2+1 : ℕ) : ℤ) by push_cast; ring]
  exact Int.toNat_natCast _

theorem coord_cover {x : Triple} {e : ℤ} {c : ℕ}
    (he : |e| ≤ ((c^4 : ℕ) : ℤ))
    (hx : |x.1^2+x.2.1^2+x.2.2^2+e| ≤ ((c^4 : ℕ) : ℤ)) :
    x ∈ coordRange c ×ˢ coordRange c ×ˢ coordRange c := by
  rw [Nat.cast_pow] at he hx
  have hh := (abs_le.mp hx).2
  have hl := (abs_le.mp he).1
  have h1 := sq_nonneg x.1
  have h2 := sq_nonneg x.2.1
  have h3 := sq_nonneg x.2.2
  have h4 := show 0 ≤ (c : ℤ)^4 by positivity
  exact ⟨abs_le_of_sq_le_sq' (by nlinarith) (by positivity),
    abs_le_of_sq_le_sq' (by nlinarith) (by positivity),
    abs_le_of_sq_le_sq' (by nlinarith) (by positivity)⟩

variable {P : Type*} [Group P]
variable (A : P →* MZ 4) (χ : P →* Multiplicative ℤ)

def smallPairs (b : ℕ) : Set P := {p | short (A p) b}

theorem valley_bound {c : ℕ} (hc : 1 ≤ c)
    (hf : (smallPairs A (c^4)).Finite)
    (hs : (smallPairs A (c^4)).ncard ≤ c)
    (he : ∀ p ∈ smallPairs A (c^4), |(χ p).toAdd| ≤ ((c^4 : ℕ) : ℤ)) :
    matrixCount (Γ A χ) (c^4) ≤ 125*c^7 := by
  let f : P × Triple → Γ A χ := fun t => point A χ t.1 t.2
  let C := coordRange c
  let S := smallPairs A (c^4) ×ˢ C ×ˢ C ×ˢ C
  have hC : C.Finite := Set.finite_Icc _ _
  have hS : S.Finite := hf.prod (hC.prod (hC.prod hC))
  have hsub : cut (Γ A χ) (c^4) ⊆ f '' S := by
    intro g hg
    obtain ⟨p, x, rfl⟩ := all_points A χ g
    obtain ⟨hp, -, -, -, hx⟩ := (short_point A χ p x (show 1 ≤ c^4 by
      exact one_le_pow₀ hc)).mp hg
    exact ⟨(p,x), ⟨hp, coord_cover (he p hp) hx⟩, rfl⟩
  have hc' : 4*c^2 + 1 ≤ 5*c^2 := by nlinarith
  calc
    matrixCount (Γ A χ) (c^4) ≤ (f '' S).ncard := Set.ncard_le_ncard hsub (hS.image f)
    _ ≤ S.ncard := Set.ncard_image_le hS
    _ = (smallPairs A (c^4)).ncard * ((4*c^2+1) * ((4*c^2+1)*(4*c^2+1))) := by
      simp only [S, C, Set.ncard_prod, coord_card]
    _ ≤ c * (5*c^2 * (5*c^2 * (5*c^2))) := by gcongr
    _ = 125*c^7 := by ring

theorem shell_fill {r x y : ℕ} (hx : 3*x ≤ r) (hy : 3*y ≤ r) :
    ∃ z : ℕ, z ≤ r ∧ x^2+y^2+z^2 ≤ r^2 ∧ r^2 ≤ x^2+y^2+z^2+2*r := by
  have hxy : x^2+y^2 ≤ r^2 := by
    nlinarith [Nat.pow_le_pow_left hx 2, Nat.pow_le_pow_left hy 2]
  let s := r^2-(x^2+y^2)
  have hs : s+(x^2+y^2) = r^2 := Nat.sub_add_cancel hxy
  have hz := Nat.sqrt_le s
  have hz' := Nat.lt_succ_sqrt s
  have hr : s.sqrt ≤ r := by
    by_contra! h
    nlinarith
  exact ⟨s.sqrt, hr, by nlinarith, by nlinarith⟩

abbrev Plane (r : ℕ) := Fin (r/3+1) × Fin (r/3+1)

theorem peak_bound {r : ℕ} (hr : 1 ≤ r) (p : P)
    (hp : short (A p) (2*r)) (he : (χ p).toAdd = -(r : ℤ)^2) :
    r^2 ≤ 9 * matrixCount (Γ A χ) (2*r) := by
  have hchoose : ∀ t : Plane r, ∃ z : ℕ, z ≤ r ∧
      t.1.val^2 + t.2.val^2 + z^2 ≤ r^2 ∧ r^2 ≤ t.1.val^2 + t.2.val^2 + z^2 + 2*r := by
    intro t
    exact shell_fill (by omega) (by omega)
  choose z hz using hchoose
  let X : Plane r → Triple := fun t => ((t.1.val : ℤ), (t.2.val : ℤ), (z t : ℤ))
  let f : Plane r → Γ A χ := fun t => point A χ p (X t)
  have hin : Function.Injective f := by
    intro a b heq
    have h := point_inj A χ p heq
    have h1 : (a.1.val : ℤ) = b.1.val := congrArg Prod.fst h
    have h2 : (a.2.val : ℤ) = b.2.val := congrArg (fun t => t.2.1) h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

  have hsub : Set.range f ⊆ cut (Γ A χ) (2*r) := by
    rintro _ ⟨t,rfl⟩
    apply (short_point A χ p (X t) (show 1 ≤ 2*r by omega)).mpr
    obtain ⟨hzr,hlo,hhi⟩ := hz t
    refine ⟨hp, ?_, ?_, ?_, ?_⟩
    · dsimp [X]
      rw [abs_le]
      omega
    · dsimp [X]
      rw [abs_le]
      omega
    · dsimp [X]
      rw [abs_le]
      omega
    · dsimp [X]
      rw [he, abs_le]
      have hlo' : (t.1.val : ℤ)^2 + (t.2.val : ℤ)^2 + (z t : ℤ)^2 ≤ (r : ℤ)^2 :=
        by exact_mod_cast hlo
      have hhi' : (r : ℤ)^2 ≤ (t.1.val : ℤ)^2 + (t.2.val : ℤ)^2 +
          (z t : ℤ)^2 + 2*(r : ℤ) := by exact_mod_cast hhi
      constructor <;> linarith
  have hcard := Set.ncard_le_ncard hsub (cut_finite _ _)
  rw [Set.ncard_range_of_injective hin, Nat.card_eq_fintype_card] at hcard
  simp only [Plane, Fintype.card_prod, Fintype.card_fin] at hcard
  change r^2 ≤ 9 * (cut (Γ A χ) (2*r)).ncard
  have hr' : r ≤ 3 * (r/3+1) := by omega
  nlinarith [Nat.pow_le_pow_left hr' 2]

/-- Divergence from sparse, bounded base images and isolated negative squares. -/
theorem disprove_of_heights [Group.FG P]
    (hl : ∀ u, ∃ c ≥ u, (smallPairs A (c^4)).Finite ∧
      (smallPairs A (c^4)).ncard ≤ c ∧
      ∀ p ∈ smallPairs A (c^4), |(χ p).toAdd| ≤ ((c^4 : ℕ) : ℤ))
    (hh : ∀ u, ∃ r ≥ u, ∃ p, short (A p) (2*r) ∧ (χ p).toAdd = -(r : ℤ)^2) :
    ¬ (type_of% @OMA.S_mo_220093.main) := by
  intro h
  apply no_limit (matrixCount (Γ A χ)) _ _ (h 9 (by norm_num) _ (fg_Γ A χ))
  · intro u
    obtain ⟨c, hc, hf, hs, he⟩ := hl (u+1)
    exact ⟨c, by omega, positive_count _ (one_le_pow₀ (by omega)),
      valley_bound A χ (by omega) hf hs he⟩
  · intro u
    obtain ⟨r, hr, p, hp, he⟩ := hh (u+1)
    exact ⟨r, by omega, peak_bound A χ (by omega) p hp he⟩

end Astra220093

namespace Astra220093

/-- A specialized form of Lemma 2. The exponent bound is needed only before
the next sparse index. The finite presentation uses the generators of π. -/
def SparseCentralPowers : Prop :=
  ∃ (Q : Type) (_ : Group Q) (r : ℕ) (π : FreeGroup (Fin r) →* Q) (z : Q),
    Function.Surjective π ∧ π.ker.IsFinitelyNormallyGenerated ∧
    (∀ q : Q, q*z = z*q) ∧ Function.Injective (fun k : ℤ => z^k) ∧
    ∀ u : ℕ, ∃ N ≥ u,
      (∃ w, π w = z^(-((2^(N^2) : ℕ) : ℤ)^2) ∧ w.toWord.length ≤ 4*N+4) ∧
      (∀ (w : FreeGroup (Fin r)) (e : ℤ) (L : ℕ), 1 ≤ L → w.toWord.length ≤ L →
        2*L^2 < N^8 → π w = z^e →
        |e| ≤ ((L^2 + L^4*(2^(N^2))^2 : ℕ) : ℤ))

def alphabet (r : ℕ) := 2*r+2
def expansion (r : ℕ) := alphabet r ^ 16
def scale (r N : ℕ) := alphabet r ^ (2*(N^3+1))

theorem scale_large (r N : ℕ) : N ≤ scale r N := by
  have hn := Nat.le_self_pow (by decide : 3 ≠ 0) N
  exact (Nat.lt_two_pow_self : N < 2^N).le.trans <|
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show N ≤ 2*(N^3+1) by omega)).trans
      (Nat.pow_le_pow_left (by unfold alphabet; omega) _)

theorem sparse_gap {N : ℕ} (hN : 3 ≤ N) : 2*(2*N^3)^2 < N^8 := by
  have h : 8 < N^2 := by nlinarith
  have hp : 0 < N^6 := by positivity
  nlinarith [Nat.mul_lt_mul_of_pos_right h hp]

theorem sparse_cap (r N : ℕ) :
    (2*N^3)^2 + (2*N^3)^4*(2^(N^2))^2 ≤ scale r N ^ 4 := by
  have ht : 2*N^3 ≤ 2^(N^3+1) := by
    rw [pow_succ 2 (N^3)]
    have := (Nat.lt_two_pow_self : N^3 < 2^(N^3))
    omega
  have ht' : N^2 ≤ N^3 := by
    cases N with
    | zero => simp
    | succ N => exact Nat.pow_le_pow_right (by omega) (by decide)
  calc
    _ ≤ (2^(N^3+1))^2 + (2^(N^3+1))^4*(2^(N^2))^2 := by gcongr
    _ = 2^((N^3+1)*2) + 2^((N^3+1)*4+N^2*2) := by
      rw [pow_mul 2 (N^3+1) 2, pow_add 2 ((N^3+1)*4) (N^2*2),
        pow_mul 2 (N^3+1) 4, pow_mul 2 (N^2) 2]
    _ ≤ 2^((N^3+1)*4+N^2*2) + 2^((N^3+1)*4+N^2*2) := by
      exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (by omega)) _
    _ = 2^((N^3+1)*4+N^2*2+1) := by
      rw [pow_succ 2 ((N^3+1)*4+N^2*2), mul_two (2^((N^3+1)*4+N^2*2))]
    _ ≤ 2^(2*(N^3+1)*4) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ scale r N ^ 4 := by
      unfold scale
      rw [← pow_mul]
      exact Nat.pow_le_pow_left (by unfold alphabet; omega) _

variable {r : ℕ}
abbrev FGWords (r : ℕ) := FreeGroup (Fin r)
abbrev PairWords (r : ℕ) := FGWords r × FGWords r

def freeBlocks (S : Subgroup (PairWords r)) : S →* MZ 4 :=
  assemble ((rho (expansion r)).comp ((MonoidHom.fst (FGWords r) (FGWords r)).comp S.subtype))
    ((rho (expansion r)).comp ((MonoidHom.snd (FGWords r) (FGWords r)).comp S.subtype))

theorem short_blocks (S : Subgroup (PairWords r)) (p : S) (b : ℕ) :
    short (freeBlocks S p) b ↔ short (rho (expansion r) p.val.1) b ∧
      short (rho (expansion r) p.val.2) b :=
  short_assemble _ _ _ _

theorem reduced_length {N : ℕ} {w : FGWords r}
    (h : short (rho (expansion r) w) (scale r N ^ 4)) :
    w.toWord.length ≤ N^3 := by
  have hd : 1 ≤ expansion r := one_le_pow₀ (by unfold alphabet; omega)
  have hpow := rho_expands hd h
  unfold expansion scale at hpow
  rw [← pow_mul, ← pow_mul] at hpow
  have hlen := (Nat.pow_le_pow_iff_right (by unfold alphabet; omega : 1 < alphabet r)).mp hpow
  omega

theorem pair_length {N : ℕ} {S : Subgroup (PairWords r)} (p : S)
    (h : p ∈ smallPairs (freeBlocks S) (scale r N^4)) :
    p.val.1.toWord.length ≤ N^3 ∧ p.val.2.toWord.length ≤ N^3 := by
  obtain ⟨h1,h2⟩ := (short_blocks S p _).mp h
  exact ⟨reduced_length h1, reduced_length h2⟩

theorem pair_count (N : ℕ) (S : Subgroup (PairWords r)) :
    (smallPairs (freeBlocks S) (scale r N ^ 4)).Finite ∧
    (smallPairs (freeBlocks S) (scale r N ^ 4)).ncard ≤ scale r N := by
  let U := {w : FGWords r | w.toWord.length ≤ N^3}
  let T := smallPairs (freeBlocks S) (scale r N ^ 4)
  have hf : U.Finite := wordBall_finite r (N^3)
  have ht : ∀ p ∈ T, (p : PairWords r) ∈ U ×ˢ U := fun p h => pair_length p h
  have hi : Set.InjOn Subtype.val T := Subtype.val_injective.injOn
  refine ⟨Set.Finite.of_injOn (fun _ h => ht _ h) hi (hf.prod hf), ?_⟩
  refine (Set.ncard_le_ncard_of_injOn Subtype.val ht hi (hf.prod hf)).trans ?_
  have hc : U.ncard ≤ alphabet r ^ (N^3+1) := wordBall_card r (N^3)
  rw [Set.ncard_prod, scale, two_mul, pow_add]
  exact Nat.mul_le_mul hc hc

/-- A full negation of the OMA statement follows from the sparse central power lemma. -/
theorem conditional_disproof (h : SparseCentralPowers) :
    ¬ (type_of% @OMA.S_mo_220093.main) := by
  obtain ⟨Q, inst, r, π, z, hπ, hker, hzc, hz, hs⟩ := h
  let S := P π z hzc
  let ψ := χ π z hzc hz
  let hfg : Group.FG S := P_fg_of_presentation π z hzc hπ hker
  apply disprove_of_heights (freeBlocks S) ψ
  · intro u
    obtain ⟨N, hN, -, hl⟩ := hs (u+3)
    obtain ⟨hf, hc⟩ := pair_count N S
    refine ⟨scale r N, le_trans (by omega : u ≤ N) (scale_large r N), hf, hc, ?_⟩
    intro p hp
    obtain ⟨ha,hb⟩ := pair_length p hp
    have hw : (p.val.1 * p.val.2⁻¹).toWord.length ≤ 2*N^3 := by
      have hn := FreeGroup.norm_mul_le p.val.1 p.val.2⁻¹
      rw [FreeGroup.norm_inv_eq] at hn
      unfold FreeGroup.norm at hn
      omega
    have heq : π (p.val.1 * p.val.2⁻¹) = z ^ (ψ p).toAdd := by
      rw [map_mul, map_inv]
      exact χ_spec π z hzc hz p
    have hn : 3 ≤ N := by omega
    have hL : 1 ≤ 2*N^3 := by
      have := Nat.le_self_pow (by decide : 3 ≠ 0) N
      omega
    exact (hl _ _ _ hL hw (sparse_gap hn) heq).trans (by exact_mod_cast sparse_cap r N)
  · intro u
    obtain ⟨k, hk⟩ := rho_bound r (expansion r)
    obtain ⟨N, hN, ⟨w, hw, hlen⟩, -⟩ := hs (u+8*k+1)
    obtain ⟨p,hp,hχ⟩ := lift_power π z hzc hz w _ hw
    have h2 : N ≤ 2^(N^2) :=
      (Nat.le_self_pow (by decide : 2 ≠ 0) N).trans (Nat.lt_two_pow_self : N^2 < 2^(N^2)).le
    refine ⟨2^(N^2), le_trans (by omega : u ≤ N) h2, p, ?_, hχ⟩
    apply (short_blocks S p _).mpr
    rw [hp]
    have he : k*w.toWord.length ≤ N^2 := by
      calc
        k*w.toWord.length ≤ k*(4*N+4) := Nat.mul_le_mul_left _ hlen
        _ ≤ k*(8*N) := Nat.mul_le_mul_left _ (by omega)
        _ = (8*k)*N := by ring
        _ ≤ N*N := Nat.mul_le_mul_right _ (by omega)
        _ = N^2 := by ring
    constructor
    · intro i j
      have hle : 2^(k*w.toWord.length) ≤ 2*2^(N^2) :=
        le_trans (Nat.pow_le_pow_right (by decide) he) (by omega)
      exact (hk w i j).trans (by exact_mod_cast hle)
    · change short (rho (r := r) (expansion r) 1) _
      rw [map_one]
      intro i j
      rw [Matrix.one_apply]
      have hpos : 1 ≤ (2 : ℤ)^(N^2) := one_le_pow₀ (by norm_num)
      split <;> norm_num <;> omega

end Astra220093

#print axioms Astra220093.conditional_disproof
