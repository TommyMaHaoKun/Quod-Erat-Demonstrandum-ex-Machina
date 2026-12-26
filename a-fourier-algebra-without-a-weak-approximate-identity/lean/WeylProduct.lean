import Mathlib

/-!
Author: GPT 6.3 Astra
Source: https://mathoverflow.net/questions/492172

# A lower bound for the Weyl product

In the notation of the paper, N = m - 1 and w j is the difference between
the highest weight entries numbered j and j + 1, starting at zero.
The estimate holds for arbitrary nonnegative real differences.
-/

open Finset

namespace FourierObstruction
noncomputable section

def gapSum (w : ℕ → ℝ) (N p i : ℕ) : ℝ :=
  ∑ j ∈ range N, if i ≤ j ∧ j ≤ i + p then w j else 0

def weyl (w : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∏ p ∈ range N, ∏ i ∈ range (N - p), (1 + gapSum w N p i / ((p : ℝ) + 1))

lemma gap_nonneg {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (N p i : ℕ) :
    0 ≤ gapSum w N p i :=
  sum_nonneg fun j _ => by split <;> [exact hw j; exact le_rfl]

lemma adjacent_sum_le {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i)
    {N p : ℕ} (hp : p < N) :
    ∑ j ∈ range N, w j ≤ ∑ i ∈ range (N - p), gapSum w N p i := by
  unfold gapSum
  rw [sum_comm]
  apply sum_le_sum
  intro j hj
  have hj' := mem_range.mp hj
  let k := min j (N - p - 1)
  have hk : k ∈ range (N - p) := by
    rw [mem_range]
    dsimp [k]
    omega
  have hc : k ≤ j ∧ j ≤ k + p := by
    dsimp [k]
    omega
  calc
    w j = (if k ≤ j ∧ j ≤ k + p then w j else 0) := (if_pos hc).symm
    _ ≤ _ := single_le_sum (f := fun i => if i ≤ j ∧ j ≤ i + p then w j else 0)
      (fun _ _ => by split <;> [exact hw j; exact le_rfl]) hk

lemma one_add_sum_bound (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (N : ℕ) :
    1 + ∑ i ∈ range N, f i ≤ ∏ i ∈ range N, (1 + f i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, prod_range_succ]
    have hs := sum_nonneg (s := range N) (fun i _ => hf i)
    calc
      _ ≤ (1 + ∑ i ∈ range N, f i) * (1 + f N) := by
        nlinarith [mul_nonneg hs (hf N)]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (by linarith [hf N])

lemma weyl_lower {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (N : ℕ) :
    ∏ p ∈ range N, (1 + (∑ j ∈ range N, w j) / ((p : ℝ) + 1)) ≤ weyl w N := by
  have ht := sum_nonneg (s := range N) (fun i _ => hw i)
  unfold weyl
  refine prod_le_prod (fun i _ => by positivity) ?_
  intro p hp
  refine le_trans ?_ (one_add_sum_bound (fun i => gapSum w N p i / ((p : ℝ) + 1))
    (fun i => div_nonneg (gap_nonneg hw N p i) (by positivity)) (N-p))
  rw [← Finset.sum_div]
  exact add_le_add le_rfl
    (div_le_div_of_nonneg_right (adjacent_sum_le hw (mem_range.mp hp)) (by positivity))

lemma telescope (b : ℕ) :
    ∏ k ∈ range b, (1 + (2 : ℝ) / (k + 2)) = ((b : ℝ) + 2) * (b + 3) / 6 := by
  induction b with
  | zero => norm_num
  | succ b ih =>
    rw [prod_range_succ, ih]
    push_cast
    have h : (b : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring

theorem dimension_bound {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i)
    {N n : ℕ} (hm : 6 * n ^ 2 ≤ N + 1)
    (ht : 2 ≤ ∑ i ∈ range N, w i) :
    ((N : ℝ) + 1) * (n : ℝ) ^ 2 * (∑ i ∈ range N, w i) ≤ weyl w N := by
  refine le_trans ?_ (weyl_lower hw N)
  cases N with
  | zero => norm_num at ht
  | succ b =>
    let t : ℝ := ∑ i ∈ range (b + 1), w i
    have ht' : 2 ≤ t := ht
    have htn : 0 ≤ t := by linarith
    have hmn : 6 * (n : ℝ)^2 ≤ (b : ℝ) + 1 + 1 := by exact_mod_cast hm
    change ((↑(b+1 : ℕ) : ℝ) + 1) * (n : ℝ) ^ 2 * t ≤
      ∏ k ∈ range (b + 1), (1 + t / ((k : ℝ) + 1))
    rw [prod_range_succ']
    push_cast
    calc
      _ ≤ ((b : ℝ) + 2) * (b + 3) / 6 * t := by
        apply mul_le_mul_of_nonneg_right _ htn
        nlinarith [mul_le_mul_of_nonneg_left hmn (show 0 ≤ (b : ℝ)+2 by positivity)]
      _ = (∏ k ∈ range b, (1 + (2 : ℝ) / (k + 2))) * t := by rw [telescope]
      _ ≤ _ := by
        apply mul_le_mul _ _ htn (prod_nonneg (fun _ _ => by positivity))
        · refine prod_le_prod (fun _ _ => by positivity) ?_
          intro i _
          rw [add_assoc, one_add_one_eq_two]
          exact add_le_add le_rfl (div_le_div_of_nonneg_right ht' (by positivity))
        · simp

end
end FourierObstruction

#print axioms FourierObstruction.dimension_bound
