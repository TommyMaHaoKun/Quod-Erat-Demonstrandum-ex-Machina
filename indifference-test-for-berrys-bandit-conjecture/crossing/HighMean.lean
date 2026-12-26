import OMAReductions.R_finance_berry_two_armed_bandit_R1_H1_R1

-- Posterior comparisons for the finite-horizon beta--Bernoulli bandit.
-- Author: GPT 6.3 Astra
-- Credit: @TommyMaHaoKun
-- SPDX-License-Identifier: Apache-2.0

open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R1_H1_R1

namespace BerryCrossing

noncomputable section

abbrev Arm := ℝ × ℝ

def valid (A : Arm) : Prop := 0 < A.1 ∧ 0 < A.2
def mass (A : Arm) : ℝ := A.1 + A.2
def prior (p s : ℝ) : Arm := (p * s, (1 - p) * s)
def mean (A : Arm) : ℝ := A.1 / mass A
def win (A : Arm) : Arm := (A.1 + 1, A.2)
def fail (A : Arm) : Arm := (A.1, A.2 + 1)
def gap (n : ℕ) (A B : Arm) : ℝ :=
  pullFirst n A.1 A.2 B.1 B.2 - pullSecond n A.1 A.2 B.1 B.2
def mix (p a b : ℝ) : ℝ := p * a + (1 - p) * b
def bonus (n : ℕ) (A B : Arm) : ℝ :=
  mix (mean A) (max (gap n (win A) B) 0) (max (gap n (fail A) B) 0)

lemma valid.mass_pos {A : Arm} (h : valid A) : 0 < mass A := add_pos h.1 h.2

lemma valid.mean_pos {A : Arm} (h : valid A) : 0 < mean A :=
  div_pos h.1 h.mass_pos

lemma valid.mean_lt {A : Arm} (h : valid A) : mean A < 1 :=
  (div_lt_one h.mass_pos).mpr (lt_add_of_pos_right _ h.2)

lemma valid.win_ok {A : Arm} (h : valid A) : valid (win A) :=
  ⟨add_pos h.1 one_pos, h.2⟩

lemma valid.fail_ok {A : Arm} (h : valid A) : valid (fail A) :=
  ⟨h.1, add_pos h.2 one_pos⟩

lemma prior_ok {p s : ℝ} (hp : 0 < p) (hp' : p < 1) (hs : 0 < s) : valid (prior p s) :=
  ⟨mul_pos hp hs, mul_pos (sub_pos.mpr hp') hs⟩

@[simp] lemma prior_mass (p s : ℝ) : mass (prior p s) = s := by
  unfold mass prior
  dsimp
  ring

lemma prior_mean (p : ℝ) {s : ℝ} (hs : 0 < s) : mean (prior p s) = p := by
  rw [mean, prior_mass]
  exact mul_div_cancel_right₀ p hs.ne'

lemma prior_self {A : Arm} (ha : valid A) : prior (mean A) (mass A) = A := by
  have hh : mean A * mass A = A.1 := div_mul_cancel₀ _ ha.mass_pos.ne'
  apply Prod.ext
  · exact hh
  · change (1 - mean A) * mass A = A.2
    rw [sub_mul, one_mul, hh]
    unfold mass
    ring

lemma win_mass (A : Arm) : mass (win A) = mass A + 1 := by
  change A.1 + 1 + A.2 = A.1 + A.2 + 1
  ring

lemma fail_mass (A : Arm) : mass (fail A) = mass A + 1 := by
  change A.1 + (A.2 + 1) = A.1 + A.2 + 1
  ring


lemma gap_neg (n : ℕ) (A B : Arm) : gap n B A = -gap n A B := by
  unfold gap pullFirst pullSecond
  rw [swap_value n (B.1 + 1) B.2 A.1 A.2, swap_value n B.1 (B.2 + 1) A.1 A.2,
      swap_value n B.1 B.2 (A.1 + 1) A.2, swap_value n B.1 B.2 A.1 (A.2 + 1)]
  ring

@[simp] lemma gap_zero (A B : Arm) : gap 0 A B = mean A - mean B := by
  simp [gap, pullFirst, pullSecond, value, mean, mass]

@[simp] lemma gap_self (n : ℕ) (A : Arm) : gap n A A = 0 := by
  exact sub_eq_zero.mpr (equal_actions n A.1 A.2)

lemma step (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    gap (n + 1) A B = bonus n A B - bonus n B A := by
  have rem (C : Arm) (hc : valid C) : 1 - mean C = C.2 / mass C := by
    unfold mean
    have h := hc.mass_pos
    field_simp
    unfold mass
    ring
  unfold bonus mix
  rw [gap_neg n A (win B), gap_neg n A (fail B), rem A ha, rem B hb]
  exact exchange n A.1 A.2 B.1 B.2 ha.mass_pos hb.mass_pos

lemma mix_mono {p r a b c d : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hpr : p ≤ r) (hac : a ≤ c) (hbd : b ≤ d) (hdc : d ≤ c) :
    mix p a b ≤ mix r c d := by
  unfold mix
  nlinarith only [mul_le_mul_of_nonneg_left hac hp.le,
    mul_le_mul_of_nonneg_left hbd (sub_nonneg.mpr hp'.le),
    mul_nonneg (sub_nonneg.mpr hpr) (sub_nonneg.mpr hdc)]

lemma mix_strict {p r a b c d : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hpr : p ≤ r) (hac : a < c) (hbd : b ≤ d) (hdc : d ≤ c) :
    mix p a b < mix r c d := by
  unfold mix
  nlinarith only [mul_lt_mul_of_pos_left hac hp,
    mul_le_mul_of_nonneg_left hbd (sub_nonneg.mpr hp'.le),
    mul_nonneg (sub_nonneg.mpr hpr) (sub_nonneg.mpr hdc)]

def improves (A C : Arm) : Prop :=
  A.1 ≤ C.1 ∧ C.2 ≤ A.2 ∧ (A.1 < C.1 ∨ C.2 < A.2)

lemma improves.up {A C : Arm} (h : improves A C) : improves (win A) (win C) := by
  unfold improves win
  dsimp
  exact ⟨add_le_add_left h.1 _, h.2.1,
    h.2.2.imp (fun g => add_lt_add_left g _) id⟩

lemma improves.down {A C : Arm} (h : improves A C) : improves (fail A) (fail C) := by
  unfold improves fail
  dsimp
  exact ⟨h.1, add_le_add_left h.2.1 _,
    h.2.2.imp id (fun g => add_lt_add_left g _)⟩

lemma improves.mean_lt {A C : Arm} (h : improves A C) (ha : valid A) (hc : valid C) :
    mean A < mean C := by
  apply (div_lt_div_iff₀ ha.mass_pos hc.mass_pos).mpr
  unfold mass
  have hh : A.1 * C.2 < C.1 * A.2 := by
    rcases h.2.2 with h₁ | h₂
    · exact (mul_lt_mul_of_pos_right h₁ hc.2).trans_le
        (mul_le_mul_of_nonneg_left h.2.1 hc.1.le)
    · exact (mul_lt_mul_of_pos_left h₂ ha.1).trans_le
        (mul_le_mul_of_nonneg_right h.1 ha.2.le)
  linarith

lemma won (A : Arm) : improves A (win A) :=
  ⟨(lt_add_one _).le, le_rfl, Or.inl (lt_add_one _)⟩

lemma win_fail (A : Arm) : improves (fail A) (win A) :=
  ⟨(lt_add_one _).le, (lt_add_one _).le, Or.inl (lt_add_one _)⟩

/-- At least one success branch is strictly active. This turns coordinatewise
parameter monotonicity into strict monotonicity without differentiating the maximum. -/
lemma gap_strict (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (h : improves A C) : gap n A B < gap n C B := by
  induction n generalizing A B C with
  | zero =>
    simp only [gap_zero]
    exact sub_lt_sub_right (h.mean_lt ha hc) _
  | succ n ih =>
    rw [step n ha hb, step n hc hb]
    have hwin := ih ha.win_ok hb hc.win_ok h.up
    have hfail := ih ha.fail_ok hb hc.fail_ok h.down
    have hcgood := ih hc.fail_ok hb hc.win_ok (win_fail C)
    have hbwin := ih ha hb.win_ok hc h
    rw [gap_neg n (win B) A, gap_neg n (win B) C] at hbwin
    have hbfail := ih ha hb.fail_ok hc h
    rw [gap_neg n (fail B) A, gap_neg n (fail B) C] at hbfail
    have hgood := ih hb.fail_ok ha hb.win_ok (win_fail B)
    have left : bonus n A B ≤ bonus n C B :=
      mix_mono ha.mean_pos ha.mean_lt (h.mean_lt ha hc).le
        (max_le_max_right _ hwin.le) (max_le_max_right _ hfail.le)
        (max_le_max_right _ hcgood.le)
    have right : bonus n B C ≤ bonus n B A :=
      mix_mono hb.mean_pos hb.mean_lt le_rfl
        (max_le_max_right _ (neg_lt_neg_iff.mp hbwin).le)
        (max_le_max_right _ (neg_lt_neg_iff.mp hbfail).le)
        (max_le_max_right _ hgood.le)
    by_cases ht : 0 < gap n (win C) B
    · have sl : max (gap n (win A) B) 0 < max (gap n (win C) B) 0 := by
        rw [max_eq_left ht.le]
        exact max_lt hwin ht
      have hl : bonus n A B < bonus n C B :=
        mix_strict ha.mean_pos ha.mean_lt (h.mean_lt ha hc).le sl
          (max_le_max_right _ hfail.le) (max_le_max_right _ hcgood.le)
      linarith only [hl, right]
    · have h₁ := ih ha hb ha.win_ok (won A)
      have h₂ := ih hb ha hb.win_ok (won B)
      rw [gap_neg n A B] at h₂
      have hpos : 0 < gap n (win B) A := by linarith only [hwin, ht, h₁, h₂]
      have sr : max (gap n (win B) C) 0 < max (gap n (win B) A) 0 := by
        rw [max_eq_left hpos.le]
        exact max_lt (neg_lt_neg_iff.mp hbwin) hpos
      have hr : bonus n B C < bonus n B A :=
        mix_strict hb.mean_pos hb.mean_lt le_rfl sr
          (max_le_max_right _ (neg_lt_neg_iff.mp hbfail).le)
          (max_le_max_right _ hgood.le)
      linarith only [left, hr]

lemma strict_at_mass (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (hm : mass A = mass C) (ht : mean A < mean C) : gap n A B < gap n C B := by
  apply gap_strict n ha hb hc
  unfold mean at ht
  rw [hm] at ht
  have h := (div_lt_div_iff_of_pos_right hc.mass_pos).mp ht
  unfold mass at hm
  exact ⟨h.le, by linarith, Or.inl h⟩

lemma weak_at_mass (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (hm : mass A = mass C) (ht : mean A ≤ mean C) : gap n A B ≤ gap n C B := by
  rcases ht.eq_or_lt with h | h
  · have heq : A = C := by
      calc
        A = prior (mean A) (mass A) := (prior_self ha).symm
        _ = prior (mean C) (mass C) := by rw [h, hm]
        _ = C := prior_self hc
    rw [heq]
  · exact (strict_at_mass n ha hb hc hm h).le

lemma own_bonus_order (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    max (gap n (fail A) B) 0 ≤ max (gap n (win A) B) 0 :=
  max_le_max_right _ (gap_strict n ha.fail_ok hb ha.win_ok (win_fail A)).le


lemma bonus_le {n : ℕ} {A B C D : Arm} (ha : valid A) (hc : valid C) (hd : valid D)
    (hh : mean A ≤ mean C)
    (hw : max (gap n (win A) B) 0 ≤ max (gap n (win C) D) 0)
    (hf : max (gap n (fail A) B) 0 ≤ max (gap n (fail C) D) 0) :
    bonus n A B ≤ bonus n C D :=
  mix_mono ha.mean_pos ha.mean_lt hh hw hf (own_bonus_order n hc hd)

lemma mean_complement {A : Arm} (ha : valid A) : mean A = 1 - A.2 / mass A := by
  unfold mean
  have h := ha.mass_pos
  field_simp
  unfold mass
  ring

/-- Matched observations preserve the order of the two means up to the
specified horizon if the all-success word does. -/
lemma aligned (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (hh : mass A ≤ mass B)
    (hr : B.2 * (mass A + n) ≤ A.2 * (mass B + n)) :
    gap n A C ≤ gap n B C := by
  induction n generalizing A B C with
  | zero =>
    rw [gap_zero, gap_zero, mean_complement ha, mean_complement hb]
    have h := (div_le_div_iff₀ hb.mass_pos ha.mass_pos).mpr
      (show B.2 * mass A ≤ A.2 * mass B by simpa using hr)
    linarith
  | succ n ih =>
    have hmean : mean A ≤ mean B := by
      rw [mean_complement ha, mean_complement hb]
      apply sub_le_sub_left
      apply (div_le_div_iff₀ hb.mass_pos ha.mass_pos).mpr
      by_cases hx : A.2 ≤ B.2
      · push_cast at hr
        have hk : (0:ℝ) ≤ (n:ℝ) + 1 := by positivity
        nlinarith only [hr, mul_le_mul_of_nonneg_right hx hk]
      · exact (mul_le_mul_of_nonneg_right (lt_of_not_ge hx).le ha.mass_pos.le).trans
          (mul_le_mul_of_nonneg_left hh ha.2.le)
    have hw : gap n (win A) C ≤ gap n (win B) C := by
      apply ih ha.win_ok hb.win_ok hc
      · rw [win_mass, win_mass]; linarith
      · change B.2 * (mass (win A) + n) ≤ A.2 * (mass (win B) + n)
        rw [win_mass, win_mass]
        push_cast at hr
        linarith
    have hf : gap n (fail A) C ≤ gap n (fail B) C := by
      apply ih ha.fail_ok hb.fail_ok hc
      · rw [fail_mass, fail_mass]
        linarith
      · change (B.2 + 1) * (mass (fail A) + n) ≤ (A.2 + 1) * (mass (fail B) + n)
        rw [fail_mass, fail_mass]
        push_cast at hr
        linarith
    rw [step n ha hc, step n hb hc]
    apply sub_le_sub
    · exact bonus_le ha hb hc hmean (max_le_max_right _ hw) (max_le_max_right _ hf)
    · apply bonus_le hc hc ha le_rfl
      · apply max_le_max_right
        rw [gap_neg n B (win C), gap_neg n A (win C)]
        exact neg_le_neg (ih ha hb hc.win_ok hh (by
          push_cast at hr
          by_cases h : A.2 ≤ B.2
          · linarith
          · exact mul_le_mul (lt_of_not_ge h).le (by linarith) (add_nonneg ha.mass_pos.le (Nat.cast_nonneg _)) ha.2.le))
      · apply max_le_max_right
        rw [gap_neg n B (fail C), gap_neg n A (fail C)]
        exact neg_le_neg (ih ha hb hc.fail_ok hh (by
          push_cast at hr
          by_cases h : A.2 ≤ B.2
          · linarith
          · exact mul_le_mul (lt_of_not_ge h).le (by linarith) (add_nonneg ha.mass_pos.le (Nat.cast_nonneg _)) ha.2.le))

def post (p s : ℝ) (i d : ℕ) : Arm := (p*s + i - d, (1-p)*s + d)

lemma post_ok {p s : ℝ} {i d : ℕ} (hp : 0 < p) (hp' : p < 1)
    (hs : 0 < s) (hi : d ≤ i) : valid (post p s i d) := by
  have hx : (d : ℝ) ≤ i := by exact_mod_cast hi
  refine ⟨?_, ?_⟩
  · change 0 < p*s + i - d
    linarith only [mul_pos hp hs, hx]
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hp') hs) (Nat.cast_nonneg _)

@[simp] lemma post_mass (p s : ℝ) (i d : ℕ) : mass (post p s i d) = s + i := by
  unfold mass post
  dsimp
  ring

@[simp] lemma post_win (p s : ℝ) (i d : ℕ) :
    win (post p s i d) = post p s (i+1) d := by
  apply Prod.ext <;> simp [win,post]
  ring

@[simp] lemma post_fail (p s : ℝ) (i d : ℕ) :
    fail (post p s i d) = post p s (i+1) (d+1) := by
  apply Prod.ext <;> simp [fail,post] <;> ring

lemma post_shift {p s t : ℝ} {i d : ℕ} (hs : 0 < s) (hst : s ≤ t)
    (h : (d : ℝ) ≤ i*(1-p)) : mean (post p t i d) ≤ mean (post p s i d) := by
  have ht := hs.trans_le hst
  unfold mean
  rw [post_mass, post_mass]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  dsimp [post]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr h)]

lemma prior_compare (n : ℕ) {p : ℝ} {A B : Arm} (hp : 0 < p) (hp' : p < 1)
    (ha : valid A) (hb : valid B) (hma : mean A ≤ p) (hmb : p ≤ mean B)
    (hh : mass B ≤ mass A)
    (base : ∀ s t : ℝ, 0 < s → s ≤ t → 0 ≤ gap n (prior p s) (prior p t)) :
    gap n A B ≤ 0 := by
  have hc := prior_ok hp hp' ha.mass_pos
  have hd := prior_ok hp hp' hb.mass_pos
  have h₁ := weak_at_mass n ha hb hc (prior_mass ..).symm
    (by rwa [prior_mean p ha.mass_pos])
  have h₂ := weak_at_mass n hd hc hb (prior_mass ..) (by rwa [prior_mean p hb.mass_pos])
  have h₃ := base _ _ hb.mass_pos hh
  rw [gap_neg n (prior p (mass A)) B] at h₂
  linarith



/-- If the updated arm has fallen below the reference mean while its
competitor has not, the high-concentration assignment loses. -/
def Safe (n : ℕ) (p : ℝ) : Prop :=
  ∀ h i j d e : ℕ, h+i+j ≤ n → h < n → d ≤ i → e ≤ j →
    (i:ℝ)*(1-p) < d → (e:ℝ) ≤ j*(1-p) →
    ∀ s t : ℝ, 0 < s → s ≤ t → gap h (post p t i d) (post p s j e) ≤ 0

lemma no_drop {n : ℕ} {p : ℝ} (hp : 0 < p) (hp' : p < 1) (hu : (n:ℝ)*(1-p) ≤ 3)
    (ih : ∀ h < n, ∀ s t : ℝ, 0 < s → s ≤ t → 0 ≤ gap h (prior p s) (prior p t)) :
    Safe n p := by
  intro h i j d e ht hs hd he hd' he' s t hpos hst
  have htpos := hpos.trans_le hst
  have ha := post_ok hp hp' htpos hd
  have hb := post_ok hp hp' hpos he
  have hu' := sub_pos.mpr hp'
  by_cases hr : s + (j:ℝ) ≤ t + i
  · apply prior_compare h hp hp' ha hb _ _ _ (ih h hs)
    · unfold mean
      rw [post_mass]
      apply (div_le_iff₀ (by positivity)).mpr
      dsimp [post]
      nlinarith
    · unfold mean
      rw [post_mass]
      apply (le_div_iff₀ (by positivity)).mpr
      dsimp [post]
      nlinarith
    · simpa only [post_mass] using hr
  have hlt : t + (i:ℝ) < s + j := lt_of_not_ge hr
  have hij : (i:ℝ) < j := by linarith
  have ht' : (h:ℝ) + i + j ≤ n := by exact_mod_cast ht
  have hk : (d:ℝ) * (j + (h:ℝ)) ≥ e * (i + (h:ℝ)) := by
    by_contra! bad
    have hde : (d:ℝ) < e := by
      by_contra! hge
      nlinarith only [bad, mul_le_mul hge (show (i:ℝ) + h ≤ j + (h:ℝ) by linarith)
        (by positivity) (Nat.cast_nonneg d)]
    have hd0 : (0:ℝ) < d :=
      lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) hu'.le) hd'
    have hd1 : 0 < d := by exact_mod_cast hd0
    have hdn : d < e := by exact_mod_cast hde
    have hsum : (3:ℝ) ≤ d + (e:ℝ) := by exact_mod_cast (show 3 ≤ d + e by omega)
    have hsum' : (3:ℝ) * j < e * (n:ℝ) := by
      nlinarith only [bad, mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg e),
        mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg j),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg h)]
    nlinarith only [hsum', mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg j)]
  have hsame : gap h (post p s j e) (post p s j e) = 0 := gap_self h _
  rw [← hsame]
  apply aligned h ha hb hb
  · simpa only [post_mass] using hlt.le
  · rw [post_mass, post_mass]
    dsimp [post]
    have hx : (0:ℝ) ≤ (h:ℝ)*(1-p) := by
      exact mul_nonneg (Nat.cast_nonneg _) hu'.le
    nlinarith only [hk, mul_nonneg (sub_nonneg.mpr hst) hx,
      mul_le_mul_of_nonneg_left hd'.le hpos.le,
      mul_le_mul_of_nonneg_left he' htpos.le]

/-- Compare both assignments after every pair of histories still at or
above their reference mean. At each update only a positive contribution
from the high-concentration assignment needs further comparison. -/
lemma histories {n : ℕ} {p s t : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hs : 0 < s) (hst : s ≤ t) (safe : Safe n p)
    (h i j d e : ℕ) (ht : h+i+j ≤ n) (hd : d ≤ i) (he : e ≤ j)
    (hd' : (d:ℝ) ≤ i*(1-p)) (he' : (e:ℝ) ≤ j*(1-p)) :
    gap h (post p t i d) (post p s j e) ≤ gap h (post p s i d) (post p t j e) := by
  induction h generalizing i j d e with
  | zero =>
    rw [gap_zero, gap_zero]
    exact sub_le_sub (post_shift hs hst hd') (post_shift hs hst he')
  | succ h ih =>
    have leg : ∀ a b c f : ℕ, h+1+a+b ≤ n → c ≤ a → f ≤ b →
        (c:ℝ) ≤ a*(1-p) → (f:ℝ) ≤ b*(1-p) →
        bonus h (post p t a c) (post p s b f) ≤ bonus h (post p s a c) (post p t b f) := by
      intro a b c f hab hc hf hc' hf'
      apply bonus_le (post_ok hp hp' (hs.trans_le hst) hc)
        (post_ok hp hp' hs hc) (post_ok hp hp' (hs.trans_le hst) hf) (post_shift hs hst hc')
      · rw [post_win, post_win]
        apply max_le_max_right
        apply ih _ _ _ _ (by omega) (by omega) hf _ hf'
        push_cast
        linarith
      · rw [post_fail, post_fail]
        by_cases hz : ((c+1:ℕ):ℝ) ≤ ((a+1:ℕ):ℝ)*(1-p)
        · exact max_le_max_right _ (ih _ _ _ _ (by omega) (by omega) hf hz hf')
        · have hz' := safe h (a+1) b (c+1) f (by omega) (by omega) (by omega) hf
            (lt_of_not_ge hz) hf' s t hs hst
          exact max_le (hz'.trans (le_max_right _ _)) (le_max_right _ _)
    rw [step h (post_ok hp hp' (hs.trans_le hst) hd) (post_ok hp hp' hs he),
      step h (post_ok hp hp' hs hd) (post_ok hp hp' (hs.trans_le hst) he)]
    exact sub_le_sub (leg i j d e ht hd he hd' he') (leg j i e d (by omega) he hd he' hd')

theorem high_prior (n : ℕ) (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (hu : (n:ℝ)*(1-p) ≤ 3) (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) :
    0 ≤ gap n (prior p s) (prior p t) := by
  induction n using Nat.strong_induction_on generalizing s t with
  | h n ih =>
    have hb : Safe n p := by
      apply no_drop hp hp' hu
      intro h hh s' t' hs' hst'
      apply ih h hh _ s' t' hs' hst'
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hh.le)
        (sub_nonneg.mpr hp'.le)).trans hu
    have hz := histories hp hp' hs hst hb n 0 0 0 0 (by omega) le_rfl le_rfl
      (by simp) (by simp)
    have post0 (r : ℝ) : post p r 0 0 = prior p r := by simp [post,prior]
    rw [post0, post0, gap_neg n (prior p s) (prior p t)] at hz
    linarith

/-- Berry's conclusion if the interval between the means meets the region
n (1-p) ≤ 3. The parameter n counts pulls after the first one. -/
theorem high_mean (n : ℕ) (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hinfo : a+b ≤ c+d)
    (hmean : c/(c+d) ≤ a/(a+b)) (hu : (n:ℝ)*(1-a/(a+b)) ≤ 3) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  have hx : valid (a,b) := ⟨ha,hb⟩
  have hy : valid (c,d) := ⟨hc,hd⟩
  have hz := high_prior n _ hx.mean_pos hx.mean_lt hu _ _ hx.mass_pos hinfo
  rw [prior_self hx] at hz
  have h₁ := weak_at_mass n hy hx (prior_ok hx.mean_pos hx.mean_lt hy.mass_pos)
    (prior_mass ..).symm (by rw [prior_mean _ hy.mass_pos]; exact hmean)
  rw [gap_neg n (a,b) (c,d), gap_neg n (a,b) (prior (mean (a,b)) (mass (c,d)))] at h₁
  apply sub_nonneg.mp
  change 0 ≤ gap n (a,b) (c,d)
  exact hz.trans (neg_le_neg_iff.mp h₁)

end

end BerryCrossing
#print axioms BerryCrossing.high_mean
