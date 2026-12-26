import Mathlib

/-!
# Bernoulli entropy on the Fibonacci and multinacci semigroups

Author: GPT 6.3 Astra
Credit: @TommyMaHaoKun
Source https://mathoverflow.net/questions/96347

The relation applies in every left and right context. The finite entropy
uses the total weight of the whole class of a word. The conditional theorem
at the end reduces strict unimodality to the finite increment concavity
estimate proved in the paper. The subadditivity and symmetry of the
actual quotient entropy are unconditional.
-/

noncomputable section
open Filter Set
open scoped Topology

namespace FibonacciEntropy

abbrev Word := List Bool

def step (m : ℕ) (x y : Word) : Prop :=
  ∃ l r : Word,
    x = l ++ (false :: List.replicate m true) ++ r ∧
    y = l ++ (true :: List.replicate m false) ++ r

abbrev Same (m : ℕ) := Relation.EqvGen (step m)

def swap (w : Word) : Word := w.map Bool.not

@[simp] lemma swap_swap (x : Word) : swap (swap x) = x := by
  induction x with
  | nil => rfl
  | cons h t ih => simp [swap] at ih ⊢; exact ih

lemma same_context {m : ℕ} {x y : Word} (h : Same m x y) (a b : Word) :
    Same m (a ++ x ++ b) (a ++ y ++ b) := by
  induction h with
  | rel x y e =>
    obtain ⟨l, r, rfl, rfl⟩ := e
    exact .rel _ _ ⟨a ++ l, r ++ b, by simp, by simp⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ik => exact .trans _ _ _ ih ik

lemma same_append {m : ℕ} {x y z w : Word} (h : Same m x y) (k : Same m z w) :
    Same m (x ++ z) (y ++ w) := by
  have a : Same m (x ++ z) (y ++ z) := by simpa using same_context h [] z
  have b : Same m (y ++ z) (y ++ w) := by simpa using same_context k y []
  exact .trans _ _ _ a b

lemma same_swap {m : ℕ} {x y : Word} (h : Same m x y) :
    Same m (swap x) (swap y) := by
  induction h with
  | rel x y e =>
    obtain ⟨l, r, rfl, rfl⟩ := e
    exact .symm _ _ (.rel _ _ ⟨swap l, swap r, by simp [swap], by simp [swap]⟩)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ik => exact .trans _ _ _ ih ik

@[simp] lemma same_swap_iff (m : ℕ) (x y : Word) :
    Same m (swap x) (swap y) ↔ Same m x y := by
  exact ⟨fun h => by simpa only [swap_swap] using same_swap h, same_swap⟩

/-- Expectation over all words of the given length with probability p for true. -/
def avg (p : ℝ) : ℕ → (Word → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => (1-p) * avg p n (fun w => f (false :: w)) +
                      p * avg p n (fun w => f (true :: w))

lemma avg_const (p : ℝ) (n : ℕ) (x : ℝ) : avg p n (fun _ => x) = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [avg, ih]; ring

lemma avg_add (p : ℝ) (n : ℕ) (f g : Word → ℝ) :
    avg p n (fun x => f x + g x) = avg p n f + avg p n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [avg]
    rw [ih (fun w => f (false :: w)) (fun w => g (false :: w)),
        ih (fun w => f (true :: w)) (fun w => g (true :: w))]
    ring

lemma avg_mul (p : ℝ) (n : ℕ) (f : Word → ℝ) (c : ℝ) :
    avg p n (fun x => c * f x) = c * avg p n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [avg]
    rw [ih (fun w => f (false :: w)), ih (fun w => f (true :: w))]
    ring

lemma avg_join (p : ℝ) (n r : ℕ) (f : Word → ℝ) :
    avg p (n+r) f = avg p n (fun x => avg p r (fun y => f (x ++ y))) := by
  induction n generalizing f with
  | zero => simp [avg]
  | succ n ih => simp only [Nat.succ_add, avg, ih, List.cons_append]

lemma avg_swap (p : ℝ) (n : ℕ) (f : Word → ℝ) :
    avg (1-p) n f = avg p n (fun x => f (swap x)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [avg, avg, ih (fun w => f (false :: w)), ih (fun w => f (true :: w))]
    simp [swap, add_comm]

lemma avg_mono {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ)
    {f g : Word → ℝ} (h : ∀ x : Word, x.length = n → f x ≤ g x) :
    avg p n f ≤ avg p n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [avg, avg]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih (fun x hx => h (false :: x) (by simp [hx])))
        (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left (ih (fun x hx => h (true :: x) (by simp [hx]))) hp.1)

lemma avg_nonneg {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) {f : Word → ℝ}
    (hf : ∀ w, 0 ≤ f w) : 0 ≤ avg p n f := by
  rw [← avg_const p n 0]
  exact avg_mono hp n (fun w _ => hf w)

lemma avg_pos {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (n : ℕ) {f : Word → ℝ}
    (hf : ∀ w, 0 ≤ f w) (x : Word) (hx : x.length = n) (hfx : 0 < f x) :
    0 < avg p n f := by
  have hp' : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  induction n generalizing f x with
  | zero =>
    have : x = [] := List.length_eq_zero_iff.mp hx
    subst x
    exact hfx
  | succ n ih =>
    rw [avg]
    cases x with
    | nil => simp at hx
    | cons b w =>
      have hw : w.length = n := by simpa using hx
      cases b
      · exact add_pos_of_pos_of_nonneg
          (mul_pos (sub_pos.mpr hp.2) (ih (f := fun y => f (false :: y))
            (fun y => hf _) w hw hfx))
          (mul_nonneg hp.1.le (avg_nonneg hp' n (fun y => hf _)))
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.mpr hp.2.le) (avg_nonneg hp' n (fun y => hf _)))
          (mul_pos hp.1 (ih (f := fun y => f (true :: y)) (fun y => hf _) w hw hfx))

open scoped Classical in
def indicator (m : ℕ) (x y : Word) : ℝ := if Same m x y then 1 else 0

lemma indicator_nonneg (m : ℕ) (x y : Word) : 0 ≤ indicator m x y := by
  unfold indicator
  split <;> norm_num

@[simp] lemma indicator_self (m : ℕ) (x : Word) : indicator m x x = 1 := by
  unfold indicator
  exact if_pos (.refl _)

@[simp] lemma indicator_swap (m : ℕ) (x y : Word) :
    indicator m (swap x) (swap y) = indicator m x y := by
  unfold indicator
  by_cases h : Same m x y
  · rw [if_pos h, if_pos (same_swap h)]
  · rw [if_neg h, if_neg (mt (same_swap_iff m x y).mp h)]

lemma indicator_append (m : ℕ) (x y w z : Word) :
    indicator m x w * indicator m y z ≤ indicator m (x ++ y) (w ++ z) := by
  by_cases hx : Same m x w
  · by_cases hy : Same m y z
    · simp [indicator, hx, hy, same_append hx hy]
    · have h0 : indicator m y z = 0 := by simp [indicator, hy]
      rw [h0, mul_zero]
      exact indicator_nonneg _ _ _
  · have h0 : indicator m x w = 0 := by simp [indicator, hx]
    rw [h0, zero_mul]
    exact indicator_nonneg _ _ _

def mass (m : ℕ) (p : ℝ) (n : ℕ) (x : Word) : ℝ := avg p n (indicator m x)

/-- Expected negative log mass of the product class. -/
def entropy (m : ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  avg p n (fun x => -Real.log (mass m p n x))

lemma mass_pos (m : ℕ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (n : ℕ) (x : Word) (hx : x.length = n) : 0 < mass m p n x :=
  avg_pos hp n (indicator_nonneg m x) x hx (by simp)

lemma mass_append (m : ℕ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (n r : ℕ) (x y : Word) :
    mass m p n x * mass m p r y ≤ mass m p (n+r) (x ++ y) := by
  unfold mass
  rw [avg_join, mul_comm, ← avg_mul]
  apply avg_mono hp
  intro w _
  rw [mul_comm, ← avg_mul]
  exact avg_mono hp r (fun z _ => indicator_append m x y w z)

lemma entropy_nonneg (m : ℕ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    0 ≤ entropy m p n := by
  apply avg_nonneg hp
  intro x
  apply neg_nonneg.mpr
  apply Real.log_nonpos (avg_nonneg hp n (indicator_nonneg m x))
  rw [← avg_const p n 1]
  apply avg_mono hp
  intro w _
  unfold indicator
  split <;> norm_num

@[simp] lemma entropy_nil (m : ℕ) (p : ℝ) : entropy m p 0 = 0 := by
  simp [entropy, mass, avg]

lemma avg_zero (n : ℕ) (f : Word → ℝ) :
    avg 0 n f = f (List.replicate n false) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp [avg, ih, List.replicate_succ]

@[simp] lemma entropy_zero (m n : ℕ) : entropy m 0 n = 0 := by
  simp [entropy, mass, avg_zero]

lemma mass_swap (m : ℕ) (p : ℝ) (n : ℕ) (x : Word) :
    mass m (1-p) n (swap x) = mass m p n x := by
  unfold mass
  rw [avg_swap]
  simp

lemma entropy_symm (m : ℕ) (p : ℝ) (n : ℕ) :
    entropy m (1-p) n = entropy m p n := by
  unfold entropy
  rw [avg_swap]
  simp only [mass_swap]

@[simp] lemma entropy_one (m n : ℕ) : entropy m 1 n = 0 := by
  simpa using entropy_symm m 0 n

lemma entropy_subadditive (m : ℕ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    Subadditive (entropy m p) := by
  intro n r
  rcases hp.1.eq_or_lt with h | h
  · subst p
    simp
  rcases hp.2.eq_or_lt with k | k
  · subst p
    simp
  have hp' : p ∈ Ioo (0 : ℝ) 1 := ⟨h,k⟩
  unfold entropy
  rw [avg_join]
  calc
    _ ≤ avg p n (fun x => avg p r (fun y =>
          -Real.log (mass m p n x) + -Real.log (mass m p r y))) := by
      apply avg_mono hp
      intro x hx
      apply avg_mono hp
      intro y hy
      have a := mass_pos m hp' n x hx
      have b := mass_pos m hp' r y hy
      rw [← neg_add, ← Real.log_mul a.ne' b.ne']
      exact neg_le_neg (Real.log_le_log (mul_pos a b) (mass_append m hp n r x y))
    _ = _ := by
      simp_rw [avg_add, avg_const]

def rate (m : ℕ) (p : ℝ) : ℝ :=
  sInf ((fun n : ℕ => entropy m p n / n) '' Ici 1)

theorem tendsto_rate (m : ℕ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => entropy m p n / n) atTop (𝓝 (rate m p)) := by
  have hb : BddBelow (range (fun n : ℕ => entropy m p n / n)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (entropy_nonneg m hp n) (by positivity)
  simpa only [Subadditive.lim, rate] using (entropy_subadditive m hp).tendsto_lim hb

lemma rate_symm (m : ℕ) (p : ℝ) : rate m (1-p) = rate m p := by
  simp only [rate, entropy_symm]

/-- The analytic finite increment estimate in Theorem 1 of the paper. -/
def IncrementEstimate (m : ℕ) : Prop :=
  ∀ n : ℕ, ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun p =>
    entropy m p (n+1) - entropy m p n - Real.binEntropy p / 40)

lemma total_concavity (m : ℕ) (h : IncrementEstimate m) (n : ℕ) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun p =>
      entropy m p n - (n : ℝ) * (Real.binEntropy p / 40)) := by
  induction n with
  | zero =>
    simp only [entropy_nil, Nat.cast_zero, zero_mul, sub_zero]
    exact concaveOn_const _ (convex_Icc _ _)
  | succ n ih =>
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    have h1 := ih.2 hx hy ha hb hab
    have h2 := (h n).2 hx hy ha hb hab
    simp only [smul_eq_mul, Nat.cast_succ] at h1 h2 ⊢
    linarith

lemma corrected_rate_concave (m : ℕ) (h : IncrementEstimate m) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun p => rate m p - Real.binEntropy p / 40) := by
  have hc : Convex ℝ (Icc (0 : ℝ) 1) := convex_Icc _ _
  refine ⟨hc, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz := hc hx hy ha hb hab
  simp only [smul_eq_mul] at hz ⊢
  have tx := (tendsto_rate m hx).sub (tendsto_const_nhds (x := Real.binEntropy x / 40))
  have ty := (tendsto_rate m hy).sub (tendsto_const_nhds (x := Real.binEntropy y / 40))
  have tz := (tendsto_rate m hz).sub
    (tendsto_const_nhds (x := Real.binEntropy (a*x+b*y) / 40))
  apply le_of_tendsto_of_tendsto ((tx.const_mul a).add (ty.const_mul b)) tz
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have H := (total_concavity m h n).2 hx hy ha hb hab
  simp only [smul_eq_mul] at H
  apply (mul_le_mul_iff_right₀ hn').mp
  field_simp
  linarith

theorem rate_strictConcave (m : ℕ) (h : IncrementEstimate m) :
    StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (rate m) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have h1 := (corrected_rate_concave m h).2 hx hy ha.le hb.le hab
  have h2 := Real.strictConcave_binEntropy.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  linarith

theorem rate_strictMono (m : ℕ) (h : IncrementEstimate m) :
    StrictMonoOn (rate m) (Icc (0 : ℝ) (1/2)) := by
  intro x hx y hy hxy
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
  have hv : 1-x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  let a := 1-x-y
  let b := y-x
  have ha : 0 < a := by dsimp [a]; linarith [hy.2]
  have hb : 0 < b := sub_pos.mpr hxy
  have hd := (add_pos ha hb).ne'
  have ne : x ≠ 1-x := by linarith [hy.2]
  have hs := (strictConcaveOn_iff_div.mp (rate_strictConcave m h)).2
    hx' hv ne ha hb
  simp only [smul_eq_mul, rate_symm] at hs
  have h1 : a/(a+b)*x + b/(a+b)*(1-x) = y := by
    field_simp
    dsimp [a,b]
    ring
  have h2 : a/(a+b)*rate m x + b/(a+b)*rate m x = rate m x := by
    field_simp
  rw [h1, h2] at hs
  exact hs

theorem rate_strictAnti (m : ℕ) (h : IncrementEstimate m) :
    StrictAntiOn (rate m) (Icc (1/2 : ℝ) 1) := by
  intro x hx y hy hxy
  have hx' : 1-x ∈ Icc (0 : ℝ) (1/2) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hy' : 1-y ∈ Icc (0 : ℝ) (1/2) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  simpa only [rate_symm] using rate_strictMono m h hy' hx' (by linarith)

/-- The original Fibonacci question, with strict monotonicity on both halves. -/
def FibonacciQuestion : Prop :=
  ∃ F : ℝ → ℝ,
    (∀ p ∈ Icc (0 : ℝ) 1, Tendsto (fun n : ℕ => entropy 2 p n / n) atTop (𝓝 (F p))) ∧
    StrictMonoOn F (Icc (0 : ℝ) (1/2)) ∧ StrictAntiOn F (Icc (1/2 : ℝ) 1)

theorem fibonacci_of_increment (h : IncrementEstimate 2) : FibonacciQuestion :=
  ⟨rate 2, fun _ hp => tendsto_rate 2 hp, rate_strictMono 2 h, rate_strictAnti 2 h⟩

/-- The algebraic estimate for the first table update in Lemma 4.
Here r and s are row sums, b and e are the entries of the second column. -/
lemma contraction_numerator (r s b e W U : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hW : 0 ≤ W) (hU : 0 ≤ U) :
    W*(W*(r+s)+U*(b+e))*r*s ≤ (r+s)*(W*r+U*b)*(W*s+U*e) := by
  apply sub_nonneg.mp
  have H : 0 ≤ W*U*(b*s^2+e*r^2)+U^2*(r+s)*b*e := by positivity
  convert H using 1
  ring

/-- Completion of the square for the logit derivatives in Lemma 5. -/
lemma curvature_step (p L μ n B : ℝ) (hn : 1 ≤ n)
    (hμ : -n*(p*(1-p)) - 5*B^2/4 ≤ μ) :
    -(n+5*B^2)/4 ≤ L^2 - (1-2*p)*L + μ := by
  have h1 : 0 ≤ (n-1)*(p-(1:ℝ)/2)^2 := mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg _)
  nlinarith [sq_nonneg (L - (1-2*p)/2)]

#print axioms entropy_subadditive
#print axioms tendsto_rate
#print axioms rate_strictConcave
#print axioms fibonacci_of_increment
#print axioms contraction_numerator
#print axioms curvature_step


end FibonacciEntropy
