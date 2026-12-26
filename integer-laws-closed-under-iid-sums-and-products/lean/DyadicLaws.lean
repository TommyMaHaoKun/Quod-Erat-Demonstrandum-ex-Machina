import Mathlib

/-!
# A one-parameter family closed under iid sums and products

Author: GPT 6.3 Astra
Credit: @TommyMaHaoKun
Source https://mathoverflow.net/questions/345970

The parameter is a reduced dyadic number strictly between zero and one.
It is recovered from the law as the probability of zero. The support of
every member is all of ℕ. The two closure laws are equalities of PMFs.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DyadicLaws

@[ext] structure Param where
  depth : ℕ
  num : ℕ
  hdepth : 0 < depth
  odd : Odd num
  small : num < 2 ^ depth

namespace Param

variable (p q : Param)

def value : ℝ := p.num / (2 : ℝ) ^ p.depth

lemma pos_num : 0 < p.num := by
  have h := Nat.odd_iff.mp p.odd
  omega

lemma pos : 0 < p.value := by
  have := p.pos_num
  unfold value
  positivity

lemma lt_one : p.value < 1 := by
  rw [value, div_lt_one (by positivity)]
  exact_mod_cast p.small

private lemma depth_le {a b : Param} (h : a.num * 2 ^ b.depth = b.num * 2 ^ a.depth) :
    b.depth ≤ a.depth := by
  by_contra! hlt
  have hk : 0 < b.depth - a.depth := Nat.sub_pos_of_lt hlt
  have e : b.num = a.num * 2 ^ (b.depth - a.depth) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ a.depth by positivity)
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hlt.le, h]
  have he : Even b.num := by
    rw [e]
    exact (even_two.pow_of_ne_zero hk.ne').mul_left _
  exact (Nat.not_even_iff_odd.mpr b.odd) he

theorem value_injective : Function.Injective value := by
  intro a b h
  have k : a.num * 2 ^ b.depth = b.num * 2 ^ a.depth := by
    rw [value, value, div_eq_div_iff (by positivity) (by positivity)] at h
    exact_mod_cast h
  have d := le_antisymm (depth_le k.symm) (depth_le k)
  rw [d] at k
  exact Param.ext d (Nat.eq_of_mul_eq_mul_right (by positivity) k)

def flip : Param :=
  ⟨p.depth, 2 ^ p.depth - p.num, p.hdepth,
    Nat.Even.sub_odd p.small.le (even_two.pow_of_ne_zero p.hdepth.ne') p.odd,
    Nat.sub_lt (by positivity) p.pos_num⟩

def F : Param :=
  ⟨p.depth + p.depth, p.num * p.num, by have := p.hdepth; omega, p.odd.mul p.odd,
    by rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt p.small p.small⟩

def G : Param := p.flip.F.flip

@[simp] lemma value_flip : p.flip.value = 1 - p.value := by
  change ((↑(2 ^ p.depth - p.num : ℕ) : ℝ) / 2 ^ p.depth) =
    1 - (p.num : ℝ) / 2 ^ p.depth
  rw [Nat.cast_sub p.small.le, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

@[simp] lemma value_F : p.F.value = p.value * p.value := by
  simp only [F, value, Nat.cast_mul, pow_add, div_mul_div_comm]

@[simp] lemma value_G : p.G.value = p.value + (1 - p.value) * p.value := by
  rw [G, value_flip, value_F, value_flip]
  ring

lemma F_injective : Function.Injective F := by
  intro a b h
  have e := congrArg value h
  rw [value_F, value_F] at e
  apply value_injective
  nlinarith [a.pos, b.pos]

lemma flip_injective : Function.Injective flip := by
  intro a b h
  have e := congrArg value h
  rw [value_flip, value_flip] at e
  apply value_injective
  linarith

lemma G_injective : Function.Injective G := by
  intro a b h
  exact flip_injective (F_injective (flip_injective h))

private lemma odd_sq (m : ℕ) (hm : Odd m) : ∃ a, m * m = 4 * a + 1 := by
  obtain ⟨k, rfl⟩ := hm
  exact ⟨k * k + k, by ring⟩

theorem disjoint : p.F ≠ q.G := by
  intro e
  have k := congrArg num e
  have u := congrArg (fun m => m + q.flip.F.num) k
  change p.num * p.num + q.flip.F.num =
    (2 ^ q.flip.F.depth - q.flip.F.num) + q.flip.F.num at u
  rw [Nat.sub_add_cancel q.flip.F.small.le] at u
  change p.num * p.num + q.flip.num * q.flip.num = 2 ^ (q.depth + q.depth) at u
  have d : q.depth + q.depth = 2 + (q.depth + q.depth - 2) := by
    have := q.hdepth
    omega
  obtain ⟨a, ha⟩ := odd_sq p.num p.odd
  obtain ⟨b, hb⟩ := odd_sq q.flip.num q.flip.odd
  rw [ha, hb, d, pow_add] at u
  norm_num at u
  omega

lemma depth_F : p.depth < p.F.depth := by
  change p.depth < p.depth + p.depth
  exact Nat.lt_add_of_pos_right p.hdepth

lemma depth_G : p.depth < p.G.depth := p.depth_F

end Param


def iid (op : ℕ → ℕ → ℕ) (μ : PMF ℕ) : PMF ℕ :=
  μ.bind (fun a => μ.map (op a))

abbrev sumLaw := iid (· + ·)
abbrev prodLaw := iid (· * ·)

def mass (μ : PMF ℕ) : ℝ := (μ 0).toReal

lemma iid_support {μ : PMF ℕ} (h : ∀ k, k ∈ μ.support)
    {op : ℕ → ℕ → ℕ} {u : ℕ} (hu : ∀ k, op u k = k) :
    ∀ k, k ∈ (iid op μ).support := by
  intro k
  rw [iid, PMF.mem_support_bind_iff]
  exact ⟨u, h u, (PMF.mem_support_map_iff _ _ _).mpr ⟨k, h k, hu k⟩⟩

lemma sum_mass (μ : PMF ℕ) : mass (sumLaw μ) = mass μ * mass μ := by
  have h : sumLaw μ 0 = μ 0 * μ 0 := by
    rw [sumLaw, iid, PMF.bind_apply, tsum_eq_single 0]
    · rw [PMF.map_apply]
      simp
    · intro b hb
      rw [PMF.map_apply]
      have e (a : ℕ) : 0 ≠ b + a := by omega
      simp [e]
  rw [mass, h, ENNReal.toReal_mul]
  rfl

lemma prod_mass (μ : PMF ℕ) :
    mass (prodLaw μ) = mass μ + (1 - mass μ) * mass μ := by
  let T : ℝ≥0∞ := ∑' n : ℕ, μ (n + 1)
  have total : μ 0 + T = 1 := by
    exact (tsum_eq_zero_add' ENNReal.summable).symm.trans μ.tsum_coe
  have ht : T ≠ ⊤ := by
    intro h
    rw [h, add_top] at total
    exact ENNReal.top_ne_one total
  have tr : T.toReal = 1 - mass μ := by
    have z := congrArg ENNReal.toReal total
    rw [ENNReal.toReal_add (μ.apply_ne_top 0) ht, ENNReal.toReal_one] at z
    unfold mass
    linarith
  have h : prodLaw μ 0 = μ 0 + T * μ 0 := by
    rw [prodLaw, iid, PMF.bind_apply, tsum_eq_zero_add' ENNReal.summable]
    have zero : (μ.map (fun b : ℕ => 0 * b)) 0 = 1 := by
      rw [PMF.map_apply]
      simp
    rw [zero, mul_one]
    congr 1
    unfold T
    rw [← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro b
    rw [PMF.map_apply]
    have e (a : ℕ) : 0 = (b + 1) * a ↔ 0 = a := by
      rw [eq_comm, mul_eq_zero]
      simp [eq_comm]
    simp [e]
  rw [mass, h, ENNReal.toReal_add (μ.apply_ne_top 0)
      (ENNReal.mul_ne_top ht (μ.apply_ne_top 0)), ENNReal.toReal_mul, tr]
  rfl

namespace Param

def unit (p : Param) : unitInterval := ⟨p.value, p.pos.le, p.lt_one.le⟩

lemma unit_ne_zero (p : Param) : p.unit ≠ 0 := by
  intro h
  exact p.pos.ne' (congrArg Subtype.val h)

def seed (p : Param) : PMF ℕ := (geometricMeasure p.unit).toPMF

lemma seed_apply (p : Param) (k : ℕ) :
    p.seed k = ENNReal.ofReal ((1 - p.value) ^ k * p.value) := by
  rw [seed, Measure.toPMF_apply, geometricMeasure_singleton p.unit_ne_zero]
  rfl

lemma seed_mass (p : Param) : mass p.seed = p.value := by
  rw [mass, seed_apply, pow_zero, one_mul, ENNReal.toReal_ofReal p.pos.le]

lemma seed_support (p : Param) (k : ℕ) : k ∈ p.seed.support := by
  rw [← PMF.apply_pos_iff, seed_apply, ENNReal.ofReal_pos]
  exact mul_pos (pow_pos (sub_pos.mpr p.lt_one) _) p.pos

open Classical in
def law (p : Param) : PMF ℕ :=
  if e : ∃ q : Param, q.F = p then sumLaw (law e.choose)
  else if f : ∃ q : Param, q.G = p then prodLaw (law f.choose)
  else p.seed
termination_by p.depth
decreasing_by
  · exact lt_of_lt_of_eq e.choose.depth_F (congrArg depth e.choose_spec)
  · exact lt_of_lt_of_eq f.choose.depth_G (congrArg depth f.choose_spec)

lemma law_F (p : Param) : p.F.law = sumLaw p.law := by
  have e : ∃ q : Param, q.F = p.F := ⟨p, rfl⟩
  rw [law, dif_pos e, F_injective e.choose_spec]

lemma law_G (p : Param) : p.G.law = prodLaw p.law := by
  have e : ¬∃ q : Param, q.F = p.G := fun ⟨q, h⟩ => q.disjoint p h
  have f : ∃ q : Param, q.G = p.G := ⟨p, rfl⟩
  rw [law, dif_neg e, dif_pos f, G_injective f.choose_spec]

theorem properties (p : Param) :
    mass p.law = p.value ∧ ∀ k, k ∈ p.law.support := by
  generalize hn : p.depth = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases e : ∃ q : Param, q.F = p
    · obtain ⟨q, rfl⟩ := e
      have hq := ih q.depth (lt_of_lt_of_eq q.depth_F hn) q rfl
      rw [law_F, value_F, sum_mass, hq.1]
      exact ⟨rfl, iid_support hq.2 Nat.zero_add⟩
    by_cases f : ∃ q : Param, q.G = p
    · obtain ⟨q, rfl⟩ := f
      have hq := ih q.depth (lt_of_lt_of_eq q.depth_G hn) q rfl
      rw [law_G, value_G, prod_mass, hq.1]
      exact ⟨rfl, iid_support hq.2 Nat.one_mul⟩
    rw [law, dif_neg e, dif_neg f]
    exact ⟨p.seed_mass, p.seed_support⟩

theorem law_injective : Function.Injective law := by
  intro p q h
  apply value_injective
  rw [← p.properties.1, ← q.properties.1, h]

end Param

def D : Set ℝ := Set.range Param.value

theorem infinite_D : D.Infinite := by
  let e (k : ℕ) : Param :=
    ⟨k + 1, 1, Nat.succ_pos _, odd_one,
      one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k)⟩
  have he : Function.Injective e := by
    intro i j h
    exact Nat.succ.inj (congrArg Param.depth h)
  exact (Set.infinite_range_of_injective (Param.value_injective.comp he)).mono
    (by rintro _ ⟨i, rfl⟩; exact ⟨e i, rfl⟩)

open Classical in
def family (t : ℝ) : PMF ℕ :=
  if h : t ∈ D then (Classical.choose h).law else PMF.pure 0

lemma family_eq (p : Param) : family p.value = p.law := by
  have e : p.value ∈ D := ⟨p, rfl⟩
  rw [family, dif_pos e, Param.value_injective (Classical.choose_spec e)]

theorem main : D.Infinite ∧ ∃ f : ℝ → PMF ℕ, ∀ p ∈ D,
    0 < p ∧ p < 1 ∧ mass (f p) = p ∧ (∀ k : ℕ, k ∈ (f p).support) ∧
    p ^ 2 ∈ D ∧ 2 * p - p ^ 2 ∈ D ∧
    sumLaw (f p) = f (p ^ 2) ∧ prodLaw (f p) = f (2 * p - p ^ 2) := by
  refine ⟨infinite_D, family, ?_⟩
  rintro _ ⟨q, rfl⟩
  have ef : q.value ^ 2 = q.F.value := by rw [pow_two, Param.value_F]
  have eg : 2 * q.value - q.value ^ 2 = q.G.value := by rw [Param.value_G]; ring
  rw [eg, ef, family_eq, family_eq, family_eq]
  exact ⟨q.pos, q.lt_one, q.properties.1, q.properties.2, ⟨q.F, rfl⟩,
    ⟨q.G, rfl⟩, q.law_F.symm, q.law_G.symm⟩

#print axioms Param.disjoint
#print axioms Param.properties
#print axioms Param.law_injective
#print axioms main

end DyadicLaws
