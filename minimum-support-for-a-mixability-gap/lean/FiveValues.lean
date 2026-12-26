import Init

-- Author: GPT 6.3 Astra
-- SPDX-License-Identifier: Apache-2.0

/-!
# Arithmetic of the five-value family

The two clauses of FiveValues.family describe the obstruction. Every type
uses the greatest value either zero or r times. No list of these types has
exactly n uses. The witness identities are verified separately below.
-/

namespace FiveValues

def A (r : Int) := 2 * r + 1
def B (r : Int) := 2 * r - 1
def D (r : Int) := A r * B r

def weight (r x y z j : Int) :=
  r * B r * x + r * A r * y + (D r - 4 * r) * z + D r * j

private theorem firstMultiple (r q : Int) (hr : 3 ≤ r) (hq : 0 < q)
    (hu : q < 2 * r) (hd : r ∣ q) : q = r := by
  obtain ⟨t, ht⟩ := hd
  have hpos : 0 ≤ r := by omega
  have h1 : 1 ≤ t := by
    apply Classical.byContradiction; intro hx
    have h := Int.mul_le_mul_of_nonneg_left (by omega : t ≤ 0) hpos
    omega
  have h2 : t ≤ 1 := by
    apply Classical.byContradiction; intro hx
    have h := Int.mul_le_mul_of_nonneg_left (by omega : 2 ≤ t) hpos
    omega
  rw [show t = 1 by omega] at ht
  omega

private theorem lower (r : Int) (hr : 3 ≤ r) : 8 * r < D r := by
  have h := Int.mul_nonneg (by omega : 0 ≤ r - 3) (by omega : 0 ≤ 4 * r)
  have he : D r = (r - 3) * (4 * r) + 12 * r - 1 := by
    unfold D A B
    grind
  omega

theorem sorted (r : Int) (hr : 3 ≤ r) :
    0 < r * B r ∧ r * B r < r * A r ∧
    r * A r < D r - 4 * r ∧ D r - 4 * r < D r := by
  have h := Int.mul_nonneg (by omega : 0 ≤ r - 3) (by omega : 0 ≤ 2 * r)
  have h1 : r * A r = (r - 3) * (2 * r) + 7 * r := by unfold A; grind
  have h2 : r * B r = (r - 3) * (2 * r) + 5 * r := by unfold B; grind
  have h3 : D r = 2 * ((r - 3) * (2 * r)) + 12 * r - 1 := by
    unfold D A B
    grind
  omega

theorem largest (r x y z j : Int) (hr : 3 ≤ r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hj : 0 ≤ j)
    (hw : weight r x y z j = r * D r) : j = 0 ∨ j = r := by
  by_cases hj0 : j = 0
  · exact Or.inl hj0
  right
  have hs := sorted r hr
  have hd := lower r hr
  have hm : r ∣ z + j := by
    refine ⟨B r * x + A r * y - 4 * z + 4 * r * (z + j) - D r, ?_⟩
    unfold weight D A B at *
    grind
  have hu : z + j < 2 * r := by
    apply Classical.byContradiction; intro h
    have hx' := Int.mul_nonneg (by omega : 0 ≤ r * B r) hx
    have hy' := Int.mul_nonneg (by omega : 0 ≤ r * A r) hy
    have hj' := Int.mul_nonneg (by omega : 0 ≤ 4 * r) hj
    have h1 := Int.mul_le_mul_of_nonneg_left (by omega : 2 * r ≤ z + j)
      (by omega : 0 ≤ D r - 4 * r)
    have h2 := Int.mul_pos (by omega : 0 < r) (by omega : 0 < D r - 8 * r)
    have he : weight r x y z j =
        r * B r * x + r * A r * y + 4 * r * j +
        (D r - 4 * r) * (z + j) := by unfold weight; grind
    have he' : (D r - 4 * r) * (2 * r) = r * D r + r * (D r - 8 * r) := by grind
    omega
  have hjz := firstMultiple r (z + j) hr (by omega) hu hm
  have he : B r * x + A r * y = 4 * z := by
    apply Int.eq_of_mul_eq_mul_left (show r ≠ 0 by omega)
    unfold weight at hw
    grind
  have hxy : x + y < 3 := by
    apply Classical.byContradiction; intro h
    have h1 := Int.mul_le_mul_of_nonneg_left (by omega : 3 ≤ x + y)
      (show 0 ≤ B r by unfold B; omega)
    have h2 : B r * (x + y) = B r * x + A r * y - 2 * y := by
      unfold A B
      grind
    have h3 : 3 * B r = B r * 3 := by grind
    unfold B at *
    omega
  have hc : (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 0) ∨
      (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 1) ∨ (x = 0 ∧ y = 2) := by omega
  unfold A B at he
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

structure Row where
  x : Int
  y : Int
  z : Int
  j : Int

def valid (r : Int) (t : Row) : Prop :=
  0 ≤ t.x ∧ 0 ≤ t.y ∧ 0 ≤ t.z ∧ 0 ≤ t.j ∧
  weight r t.x t.y t.z t.j = r * D r

def topCount : List Row → Int
  | [] => 0
  | t :: ts => t.j + topCount ts

theorem divisible (r : Int) (hr : 3 ≤ r) (ts : List Row)
    (h : ∀ t ∈ ts, valid r t) : r ∣ topCount ts := by
  induction ts with
  | nil => exact ⟨0, by simp [topCount]⟩
  | cons t ts ih =>
    obtain ⟨hx,hy,hz,hj,hw⟩ := h t (by simp)
    obtain ⟨w,hw'⟩ := ih (fun u hu => h u (by simp [hu]))
    rw [topCount, hw']
    rcases largest r _ _ _ _ hr hx hy hz hj hw with hp | hp
    · exact ⟨w, by omega⟩
    · exact ⟨w+1, by rw [Int.mul_add]; omega⟩

theorem family (n : Int) (hn : 7 ≤ n) :
    let r := (n - 1) / 2
    (∀ x y z j : Int, valid r ⟨x, y, z, j⟩ → j = 0 ∨ j = r) ∧
    ¬ ∃ ts : List Row, (∀ t ∈ ts, valid r t) ∧ topCount ts = n := by
  dsimp
  let r := (n - 1) / 2
  have hr : 3 ≤ r := by unfold r; omega
  constructor
  · intro x y z j h; rcases h with ⟨hx,hy,hz,hj,hw⟩
    exact largest r x y z j hr hx hy hz hj hw
  · intro hc0; rcases hc0 with ⟨ts,h,he⟩
    have hd := divisible r hr ts h
    rw [he] at hd
    obtain ⟨w, hw⟩ := hd
    have hk : r ∣ n - 2*r := ⟨w-2, by rw [Int.mul_sub]; omega⟩
    have hq : 0 < n - 2*r := by unfold r; omega
    have ht : n - 2*r < r := by unfold r; omega
    have hc := firstMultiple r (n - 2*r) hr hq (by omega) hk
    omega

theorem witness (n : Int) (hn : 7 ≤ n) :
    let r := (n - 1) / 2
    3 ≤ r ∧ A r ≤ n ∧ B r ≤ n ∧ 2 + r ≤ n ∧ r ≤ n ∧
    0 < 2*n-3*r-1 ∧ 0 < 2*r-2 ∧ 0 < r-1 ∧
    weight r (A r) 0 0 0 = r * D r ∧
    weight r 0 (B r) 0 0 = r * D r ∧
    weight r 1 1 r 0 = r * D r ∧
    weight r 0 0 0 r = r * D r ∧
    (n-A r) + (r-1)*(n-B r) + (r-1)*(n-2-r) + (n-r) = r*(2*n-3*r-1) ∧
    A r + (r-1) = r*3 ∧
    (r-1)*B r + (r-1) = r*(2*r-2) ∧
    (r-1)*r = r*(r-1) ∧ r = r*1 := by
  dsimp
  unfold weight D A B
  repeat (first | apply And.intro | skip; done)
  all_goals first | omega | grind

end FiveValues
