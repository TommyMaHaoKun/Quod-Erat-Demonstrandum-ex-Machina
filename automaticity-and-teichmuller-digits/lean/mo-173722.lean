import OMAStatements.S_mo_173722

/-!
# A conditional disproof of MO 173722

The only explicit hypothesis is the distinct-column consequence of
the paper's rank theorem. The formal argument proves the direction of
Christol's theorem needed here, the Witt coordinate expansion, the
obstruction from the first digit and the passage from finite columns
to the full 5-kernel.
-/

open Filter
open OMA.S_mo_173722

namespace TeichmullerDigits

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "F" => ZMod 5
local notation "W" => WittVector 5 (ZMod 5)

/-- The kernel uses all residue classes at each power of five. -/
def kernel (a : ℕ → F) : Set (ℕ → F) :=
  {g | ∃ e r : ℕ, r < 5 ^ e ∧ g = fun n => a (5 ^ e * n + r)}

/-- Christol's algebraic-to-automatic implication, in kernel form. -/
def Christol : Prop :=
  ∀ f : PowerSeries F, IsAlgebraic (Polynomial F) f →
    (kernel (fun n => PowerSeries.coeff n f)).Finite

namespace AlgebraicSeries

open PowerSeries
local notation "S" => PowerSeries (ZMod 5)
local notation "PR" => Polynomial (ZMod 5)

/-- Cartier section retaining exponents congruent to r modulo 5. -/
noncomputable def cart (r : ℕ) : S →ₗ[F] S where
  toFun f := mk (fun i => coeff (5 * i + r) f)
  map_add' f g := by ext i; simp
  map_smul' c f := by ext i; simp

@[simp] theorem coeff_cart (r n : ℕ) (f : S) :
    coeff n (cart r f) = coeff (5 * n + r) f := by
  exact coeff_mk n (fun i => coeff (5 * i + r) f)

private theorem expansion (g : S) : expand 5 (by decide) g = g ^ 5 := by
  have h := MvPowerSeries.map_frobenius_expand 5 (by decide) (f := g)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at h
  exact h

theorem cart_mul {r : ℕ} (hr : r < 5) (f g : S) :
    cart r (f * g ^ 5) = cart r f * g := by
  ext n
  rw [coeff_cart, ← expansion, coeff_mul, coeff_mul]
  symm
  refine Finset.sum_of_injOn (fun z : ℕ × ℕ => (5 * z.1 + r, 5 * z.2)) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨i,j⟩ h
    simp only [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
    omega
  · rintro ⟨i,j⟩ h hn
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at h
    have hj : ¬ 5 ∣ j := by
      rintro ⟨k, hk⟩
      apply hn
      refine ⟨(i / 5,k), ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal]
        omega
      · simp only [Prod.mk.injEq]
        omega
    rw [coeff_expand_of_not_dvd 5 (by decide) g hj, mul_zero]
  · rintro ⟨i,j⟩ _
    simp only [coeff_cart, coeff_expand_mul]

theorem cart_nonzero {f : S} (h : f ≠ 0) : ∃ r : ℕ, r < 5 ∧ cart r f ≠ 0 := by
  by_contra! hn
  apply h
  ext n
  have e := congrArg (coeff (n / 5) (R := F)) (hn (n % 5) (by omega))
  rw [coeff_cart, show 5 * (n / 5) + n % 5 = n by omega, map_zero] at e
  exact e.trans (map_zero _).symm

def Short (d : ℕ) (P : S) : Prop := ∀ n, d < n → coeff n P = 0

theorem Short.mul {a b : ℕ} {P Q : S} (hp : Short a P) (hq : Short b Q) :
    Short (a + b) (P * Q) := by
  intro n hn
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i,j⟩ h
  simp only [Finset.HasAntidiagonal.mem_antidiagonal] at h
  by_cases hi : a < i
  · exact mul_eq_zero_of_left (hp i hi) _
  · exact mul_eq_zero_of_right _ (hq j (by omega))

theorem Short.cut {a b r : ℕ} {P : S} (h : Short a P) (hab : a ≤ 5 * b) :
    Short b (cart r P) := by
  intro n hn
  rw [coeff_cart]
  exact h _ (by omega)

theorem finite_short (d : ℕ) : {p : S | Short d p}.Finite := by
  let φ : {p : S | Short d p} → Fin (d + 1) → F := fun p i => coeff i.val p.val
  have inj : Function.Injective φ := by
    intro p q e
    apply Subtype.ext
    ext n
    by_cases h : d < n
    · rw [p.property n h, q.property n h]
    · exact congrFun e ⟨n, by omega⟩
  have : Finite {p : S | Short d p} := Finite.of_injective φ inj
  exact Set.toFinite _

/-- All products P f^(5^j) with the indicated two bounds, and their span. -/
def gens (f : S) (d : ℕ) (k : ℕ) : Set S :=
  {h | ∃ (P : S) (j : ℕ), Short d P ∧ j ≤ d ∧ h = P * f ^ (5 ^ (j + k) : ℕ)}

noncomputable def space (f : S) (d k : ℕ) : Submodule F S :=
  Submodule.span F (gens f d k)

theorem finite_space (f : S) (d k : ℕ) : (space f d k : Set S).Finite := by
  let φ : S × ℕ → S := fun u => u.1 * f ^ (5 ^ (u.2 + k) : ℕ)
  have h : (gens f d k).Finite := by
    refine (((finite_short d).prod (Set.finite_Iic d)).image φ).subset ?_
    rintro x ⟨P,j,hp,hj,rfl⟩
    exact ⟨(P,j), ⟨hp,hj⟩, rfl⟩
  have : Module.Finite F (space f d k) := Module.Finite.span_of_finite _ h
  have : Finite (space f d k) := Module.finite_of_finite F
  exact Set.toFinite _

theorem mem_space {f P : S} {d k j : ℕ} (hp : Short d P) (hj : j ≤ d) :
    P * f ^ (5 ^ (j + k) : ℕ) ∈ space f d k :=
  Submodule.subset_span ⟨P,j,hp,hj,rfl⟩

/-- A relation with a nonzero coefficient at the first Frobenius power. -/
def Relation (f : S) : Prop := ∃ d : ℕ, ∃ A : S,
  A ≠ 0 ∧ Short d A ∧ A * f ∈ space f d 1

theorem descend {f : S} (h : Relation (f ^ 5)) : Relation f := by
  obtain ⟨d,A,hA,hshort,hrel⟩ := h
  obtain ⟨r,hr,hn⟩ := cart_nonzero hA
  refine ⟨d,cart r A,hn,hshort.cut (by omega),?_⟩
  rw [← cart_mul hr]
  suffices ∀ y : S, y ∈ Submodule.span F (gens (f ^ 5) d 1) → cart r y ∈ space f d 1 from
    this _ hrel
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨P,j,hp,hj,rfl⟩ := hx
    rw [← pow_mul, Nat.mul_comm, pow_mul, cart_mul hr]
    exact mem_space (hp.cut (by omega)) hj
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using (space f d 1).add_mem hx hy
  | smul c x _ hx => simpa only [map_smul] using (space f d 1).smul_mem c hx

private theorem poly_map (P : PR) : algebraMap PR S P = (P : S) := rfl

/-- An integral multiple of f generates a finite module. Hence its
successive Frobenius powers satisfy a polynomial linear relation. -/
private theorem dependence {f : S} (hf : IsAlgebraic PR f) :
    ∃ (s : Finset ℕ) (P : ℕ → PR),
      (∑ i ∈ s, (P i : S) * f ^ (5 ^ i : ℕ)) = 0 ∧ ∃ i ∈ s, P i ≠ 0 := by
  obtain ⟨b,hb,hi⟩ := IsAlgebraic.iff_exists_smul_integral.mp hf
  let A := Algebra.adjoin PR ({b • f} : Set S)
  have : Module.Finite PR A := .of_fg hi.fg_adjoin_singleton
  have hbf : b • f ∈ A := Algebra.subset_adjoin (Set.mem_singleton _)
  let v : ℕ → A := fun i => ⟨(b • f) ^ (5 ^ i : ℕ), A.pow_mem hbf _⟩
  have hli : ¬ LinearIndependent PR v :=
    Module.Finite.not_linearIndependent_of_infinite (R := PR) (M := A) (v := v)
  obtain ⟨s,g,hs,j,hj,hn⟩ := not_linearIndependent_iff.mp hli
  refine ⟨s, (fun i => g i * b ^ (5 ^ i : ℕ)), ?_, j, hj, mul_ne_zero hn (pow_ne_zero _ hb)⟩
  have he := congrArg A.val hs
  rw [map_sum, map_zero] at he
  refine Eq.trans (Finset.sum_congr rfl ?_) he
  intro i _
  rw [map_smul]
  change ((g i * b ^ (5 ^ i : ℕ) : PR) : S) * f ^ (5 ^ i : ℕ) =
    g i • ((b • f) ^ (5 ^ i : ℕ))
  rw [Algebra.smul_def, Algebra.smul_def, poly_map, poly_map, mul_pow,
    Polynomial.coe_mul, Polynomial.coe_pow, mul_assoc]

private theorem from_dependence {f : S} (s : Finset ℕ) (P : ℕ → PR)
    (hs : (∑ i ∈ s, (P i : S) * f ^ (5 ^ i : ℕ)) = 0)
    (hn : ∃ i ∈ s, P i ≠ 0) :
    ∃ e : ℕ, Relation (f ^ (5 ^ e : ℕ)) := by
  classical
  let t := s.filter (fun i => P i ≠ 0)
  have ht : t.Nonempty := by
    obtain ⟨i,hi,hi'⟩ := hn
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,hi'⟩⟩
  let e := t.min' ht
  have he := Finset.mem_filter.mp (show e ∈ t from t.min'_mem ht)
  let d := s.sup (fun i => max i (P i).natDegree)
  have hdeg (i : ℕ) (h : i ∈ s) : i ≤ d ∧ Short d (P i : S) := by
    have hle : max i (P i).natDegree ≤ d := Finset.le_sup (f := fun j => max j (P j).natDegree) h
    refine ⟨(max_le_iff.mp hle).1, fun n hn' => ?_⟩
    rw [Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((max_le_iff.mp hle).2.trans_lt hn')
  refine ⟨e,d,(P e : S),fun h => he.2 (Polynomial.coe_eq_zero_iff.mp h),
    (hdeg _ he.1).2,?_⟩
  rw [← Finset.add_sum_erase _ _ he.1] at hs
  rw [eq_neg_of_add_eq_zero_left hs]
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  intro i hi
  obtain ⟨hne,his⟩ := Finset.mem_erase.mp hi
  by_cases hz : P i = 0
  · simp [hz]
  have hei : e < i :=
    lt_of_le_of_ne (t.min'_le _ (Finset.mem_filter.mpr ⟨his,hz⟩)) hne.symm
  let j := i - e - 1
  obtain ⟨hbound,hshort⟩ := hdeg i his
  have hmem := mem_space (f := f ^ (5 ^ e : ℕ)) (j := j) (k := 1)
    hshort (by dsimp [j]; omega)
  rw [← pow_mul, ← pow_add, show e + (j + 1) = i by dsimp [j]; omega] at hmem
  exact hmem

theorem relation {f : S} (hf : IsAlgebraic PR f) : Relation f := by
  obtain ⟨s,P,hs,hn⟩ := dependence hf
  obtain ⟨e,he⟩ := from_dependence s P hs hn
  induction e with
  | zero => simpa using he
  | succ j ih =>
    rw [pow_succ, pow_mul] at he
    exact ih (descend he)

theorem Short.pow {a : ℕ} {P : S} (hp : Short a P) (n : ℕ) :
    Short (n * a) (P ^ n) := by
  induction n with
  | zero =>
    intro j hj
    rw [pow_zero, coeff_one]
    exact if_neg (by omega)
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hp

/-- Terms with a positive Frobenius exponent allow the section to pass
through the power. -/
private theorem lower_high {d r : ℕ} (hr : r < 5) {P f x : S}
    (hp : Short (4 * d) P) (hx : x ∈ space f d 1) :
    cart r (P * x) ∈ space f d 0 := by
  change _ ∈ Submodule.span F (gens f d 1) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Q,j,hq,hj,rfl⟩ := hx
    rw [← mul_assoc, pow_succ, pow_mul, cart_mul hr]
    exact mem_space (k := 0) ((hp.mul hq).cut (by omega)) hj
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, map_add]
    exact (space f d 0).add_mem hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm, map_smul]
    exact (space f d 0).smul_mem c hx

private theorem lower_all {d r : ℕ} (hr : r < 5) {A f x : S}
    (ha : Short d A) (hrel : A * f ∈ space f d 1) (hx : x ∈ space f d 0) :
    cart r (A ^ 4 * x) ∈ space f d 0 := by
  change _ ∈ Submodule.span F (gens f d 0) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨P,j,hp,hj,rfl⟩ := hx
    rw [Nat.add_zero]
    cases j with
    | zero =>
      rw [pow_zero, pow_one, show A ^ 4 * (P * f) = (A ^ 3 * P) * (A * f) by ring]
      have hb := (ha.pow 3).mul hp
      rw [show 3 * d + d = 4 * d by omega] at hb
      exact lower_high hr hb hrel
    | succ j =>
      exact lower_high hr (ha.pow 4) (mem_space (k := 1) hp (Nat.le_of_succ_le hj))
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, map_add]
    exact (space f d 0).add_mem hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm, map_smul]
    exact (space f d 0).smul_mem c hx

/-- No division of formal series is required, even when A(0) vanishes. -/
theorem stable {d r : ℕ} (hr : r < 5) {A f g : S}
    (ha : Short d A) (hrel : A * f ∈ space f d 1) (hg : A * g ∈ space f d 0) :
    A * cart r g ∈ space f d 0 := by
  have h := lower_all hr ha hrel hg
  rw [show A ^ 4 * (A * g) = g * A ^ 5 by ring, cart_mul hr, mul_comm] at h
  exact h

theorem section_of_section {d : ℕ} {A f : S} (ha : Short d A)
    (hrel : A * f ∈ space f d 1) (e r : ℕ) (hr : r < 5 ^ e) :
    ∃ g : S, A * g ∈ space f d 0 ∧ ∀ n, coeff n g = coeff (5 ^ e * n + r) f := by
  induction e generalizing r with
  | zero =>
    have hr0 : r = 0 := by rw [pow_zero] at hr; omega
    refine ⟨f,?_,fun n => by simp [hr0]⟩
    simpa using mem_space (f := f) (j := 0) (k := 0) ha (Nat.zero_le d)
  | succ e ih =>
    have hp : 0 < 5 ^ e := by positivity
    have hr' : r / 5 ^ e < 5 := by
      rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm, ← pow_succ]
      exact hr
    obtain ⟨g,hg,he⟩ := ih _ (Nat.mod_lt r hp)
    refine ⟨cart (r / 5 ^ e) g, stable hr' ha hrel hg, fun n => ?_⟩
    rw [coeff_cart, he, pow_succ]
    have hi : 5 ^ e * (5 * n + r / 5 ^ e) + r % 5 ^ e = 5 ^ e * 5 * n + r := by
      rw [mul_add, ← mul_assoc, add_assoc, Nat.div_add_mod]
    rw [hi]

theorem christol_theorem : Christol := by
  intro f hf
  obtain ⟨d,A,hA,ha,hrel⟩ := relation hf
  let V : Set S := {g | A * g ∈ space f d 0}
  have hv : V.Finite := by
    have hi : Function.Injective (fun g : S => A * g) :=
      fun _ _ h => mul_left_cancel₀ hA h
    exact (finite_space f d 0).preimage hi.injOn
  refine (hv.image (fun g => fun n => coeff n g)).subset ?_
  rintro b ⟨e,r,hr,rfl⟩
  obtain ⟨g,hg,h⟩ := section_of_section ha hrel e r hr
  exact ⟨g,hg,funext h⟩

end AlgebraicSeries

/-- Equality of the Teichmüller expansion with an integer, tested modulo
every power of 5 in W(𝔽₅). -/
def Expands (a : ℕ → F) (z : ℤ) : Prop :=
  ∀ n : ℕ, ((5 : ℕ) : W) ^ (n + 1) ∣
    (z : W) - ∑ i ∈ Finset.Iic n, WittVector.teichmuller 5 (a i) * ((5 : ℕ) : W) ^ i

/-- Conjugating a fourth root of unity amounts to cubing it.
For every m the blocks of length N have more than m different columns
of height m, once N is sufficiently large. -/
def ColumnGrowth : Prop :=
  ∀ (a : ℕ → F) (z : ℤ),
    Expands a z → ¬ Expands (fun n => a n ^ 3) z →
    ∀ m : ℕ, 0 < m → ∀ᶠ N : ℕ in atTop,
    ∃ r : Fin (m + 1) → Fin N,
      Function.Injective (fun j => fun i : Fin m => a (N * i.val + (r j).val))

theorem expands_cast (z : ℤ) : Expands (z : W).coeff z := by
  have hf : (frobeniusEquiv F 5).symm = 1 := by
    ext x
    change (frobeniusEquiv F 5).symm x = x
    apply (frobeniusEquiv F 5).injective
    rw [RingEquiv.apply_symm_apply]
    exact (ZMod.pow_card x).symm
  intro n
  have hone : ∀ x : F, (1 : F ≃+* F) x = x := fun _ => rfl
  simpa only [hf, one_pow, hone] using
    WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff (z : W) n

theorem first_digit (a : ℕ → F) (z : ℤ) (h : Expands a z) : a 0 = (z : F) := by
  have hh := map_dvd (WittVector.constantCoeff : W →+* F) (h 0)
  have hzero : ((5 : ℕ) : F) = 0 := by decide
  have hI : Finset.Iic (0 : ℕ) = {0} := by ext i; simp
  rw [hI, Finset.sum_singleton, pow_zero, mul_one, pow_one, map_natCast, map_sub,
      map_intCast, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero] at hh
  rw [hzero, zero_dvd_iff, sub_eq_zero] at hh
  exact hh.symm

/-- The pigeonhole argument only needs finitely many rows per column. -/
theorem infinite_kernel (growth : ColumnGrowth) (a : ℕ → F) (z : ℤ)
    (ha : Expands a z) (hconj : ¬ Expands (fun n => a n ^ 3) z) :
    ¬ (kernel a).Finite := by
  classical
  intro hfin
  let _ := hfin.fintype
  let m := Fintype.card (kernel a) + 1
  obtain ⟨e, he⟩ := Filter.eventually_atTop.1 (growth a z ha hconj m (Nat.succ_pos _))
  have he' : e ≤ 5 ^ e :=
    e.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _)
  obtain ⟨r, hr⟩ := he _ he'
  let g : Fin (m + 1) → (kernel a) := fun j =>
    ⟨fun i => a (5 ^ e * i + (r j).val), ⟨e, (r j).val, (r j).isLt, rfl⟩⟩
  have hg : Function.Injective g := by
    intro j k hjk
    apply hr
    funext i
    exact congrArg (fun x : kernel a => x.val i.val) hjk
  have hbound := Fintype.card_le_of_injective g hg
  rw [Fintype.card_fin] at hbound
  dsimp [m] at hbound
  omega

theorem conditional_disproof (growth : ColumnGrowth) :
    ¬ (type_of% @OMA.S_mo_173722.main) := by
  intro halg
  have hfin := AlgebraicSeries.christol_theorem digitSeries halg
  simp only [digitSeries, PowerSeries.coeff_mk] at hfin
  have htwo : Expands (2 : W).coeff 2 := by
    simpa using expands_cast 2
  apply infinite_kernel growth _ 2 htwo _ hfin
  intro hc
  have hfirst := first_digit _ _ htwo
  have hbad := first_digit _ _ hc
  rw [hfirst] at hbad
  exact (by decide : ¬ ((2 : ℤ) : F) ^ 3 = ((2 : ℤ) : F)) hbad

end TeichmullerDigits
