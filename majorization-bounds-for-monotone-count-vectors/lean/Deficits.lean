import Init

-- GPT 6.3 Astra

/-!
# Deficit inequalities for unions of initial intervals

A list of natural heights encodes a decreasing multiplicity vector by
taking one copy of 0,...,h for every entry h. The theorem deficits proves
the family of prefix inequalities in proof.md.
-/

namespace Deficits

def layer (f : Int → Int) : Nat → Int
  | 0 => f 0
  | h+1 => layer f h + f (h+1 : Nat)

def total (f : Int → Int) : List Nat → Int
  | [] => 0
  | h :: hs => layer f h + total f hs

def tri (t : Int) := max 0 t * (max 0 t + 1)

theorem triStep (t : Int) : tri t - tri (t-1) = 2 * max 0 t := by
  unfold tri
  by_cases h : t ≤ 0
  · rw [show max 0 t = 0 by omega, show max 0 (t-1) = 0 by omega]
    decide
  · rw [show max 0 t = t by omega, show max 0 (t-1) = t-1 by omega]
    grind

theorem triLo (a : Int) (h : Nat) :
    2 * layer (fun i => max 0 (a-i)) h = tri a - tri (a-h-1) := by
  induction h with
  | zero =>
    simp only [layer, Int.ofNat_zero, Int.sub_zero]
    exact (triStep a).symm
  | succ h ih =>
    rw [layer,Int.natCast_succ]
    have ht := triStep (a-h-1)
    rw [show a-(↑h+1) = a-h-1 by omega]
    omega

theorem triHi (b : Int) (hb : 0 ≤ b) (h : Nat) :
    2 * layer (fun i => max 0 (i-b)) h = tri (h-b) := by
  induction h with
  | zero =>
    simp only [layer, Int.ofNat_zero]
    unfold tri
    rw [show max 0 (0-b) = 0 by omega]
    decide
  | succ h ih =>
    rw [layer,Int.natCast_succ]
    have ht := triStep (↑h+1-b)
    rw [show ↑h+1-b-1 = ↑h-b by omega] at ht
    omega

theorem linear (n c : Int) (h : Nat) :
    2 * layer (fun i => c-n*i) h = (↑h+1)*(2*c-n*↑h) := by
  induction h with
  | zero => simp only [layer, Int.ofNat_zero]; grind
  | succ h ih =>
    rw [layer,Int.natCast_succ]
    grind

private theorem posInt (x : Int) : 0 ≤ x*(x-1) := by
  by_cases hx : 0 < x
  · exact Int.mul_nonneg (by omega) (by omega)
  · have h := Int.mul_nonneg (by omega : 0 ≤ -x) (by omega : 0 ≤ -(x-1))
    grind

private theorem mid (n c a h : Int) (hn : 2 ≤ n)
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hh : a ≤ h) :
    (n*a+1)*(2*c-n*h)*(h+1) ≤ (a+1)*c*(c+1) := by
  by_cases hb : 0 ≤ 2*c-n*h
  · have hp := Int.mul_nonneg (by omega : 0 ≤ a+1) (posInt (c-n*h))
    have hq := Int.mul_nonneg
      (Int.mul_nonneg (by omega : 0 ≤ n-1) (by omega : 0 ≤ h-a)) hb
    have he :
        (a+1)*c*(c+1) - (n*a+1)*(2*c-n*h)*(h+1) =
        (a+1)*((c-n*h)*(c-n*h-1)) + (n-1)*(h-a)*(2*c-n*h) := by grind
    omega
  · have hp := Int.mul_nonneg (by omega : 0 ≤ n) ha
    have hq := Int.mul_nonneg
      (Int.mul_nonneg (by omega : 0 ≤ n*a+1) (by omega : 0 ≤ -(2*c-n*h)))
      (by omega : 0 ≤ h+1)
    have hz := Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ a+1) hc)
      (by omega : 0 ≤ c+1)
    grind

private theorem start (n c a h : Int) (hn : 2 ≤ n) (ha : 0 ≤ a)
    (hh : h < a) (hh0 : 0 ≤ h) (hc : n*a ≤ c) :
    a*(n*a+1)*((h+1)*(2*c-n*h)) ≤
    c*(c+1)*(a*(a+1)-(a-h-1)*(a-h)) := by
  have hna := Int.mul_nonneg (by omega : 0 ≤ n) ha
  have hac := Int.mul_nonneg ha (by omega : 0 ≤ n-1)
  have hcomm : a*n=n*a := by grind
  have hin := Int.mul_nonneg (by omega : 0 ≤ n*a+c+1) (by omega : 0 ≤ a-1-h)
  have him := Int.mul_nonneg ha (by omega : 0 ≤ c-n*a)
  have hx : 0 ≤ 2*a*c - (n*a+c+1)*h := by
    have he : 2*a*c - (n*a+c+1)*h =
        (n*a+c+1)*(a-1-h) + a*(c-n*a) + a*(n-1)+c+1 := by grind
    omega
  have hpos := Int.mul_nonneg
    (Int.mul_nonneg (by omega : 0 ≤ c-n*a) (by omega : 0 ≤ h+1)) hx
  have he :
      c*(c+1)*(a*(a+1)-(a-h-1)*(a-h)) - a*(n*a+1)*((h+1)*(2*c-n*h)) =
      (c-n*a)*(h+1)*(2*a*c - (n*a+c+1)*h) := by grind
  omega

private theorem finish (n c a h : Int) (hn : 2 ≤ n) (ha : 0 ≤ a)
    (hh : c-(n-1)*a ≤ h) (hu : h ≤ c) (hc : n*a ≤ c) :
    a*(n*a+1)*((h+1)*(2*c-n*h)) ≤
    c*(c+1)*(a*(a+1)-(h-(c-(n-1)*a))*(h-(c-(n-1)*a)+1)) := by
  have hna := Int.mul_nonneg (by omega : 0 ≤ n) ha
  have hac := Int.mul_nonneg ha (by omega : 0 ≤ n-1)
  have hcomm : a*n=n*a := by grind
  have hin := Int.mul_nonneg (by omega : 0 ≤ a*n+c+1)
    (by omega : 0 ≤ h-(c-(n-1)*a))
  have him := Int.mul_nonneg (Int.mul_nonneg ha (by omega : 0 ≤ n-1))
    (by omega : 0 ≤ c-n*a)
  have hx : 0 ≤ a*c*(n-2)+a*h*n+a*n-c*c+c*h+h+1 := by
    have he : a*c*(n-2)+a*h*n+a*n-c*c+c*h+h+1 =
        (a*n+c+1)*(h-(c-(n-1)*a)) + a*(n-1)*(c-n*a) + a+c+1 := by grind
    omega
  have hpos := Int.mul_nonneg
    (Int.mul_nonneg (by omega : 0 ≤ c-h) (by omega : 0 ≤ c-n*a)) hx
  have he :
      c*(c+1)*(a*(a+1)-(h-(c-(n-1)*a))*(h-(c-(n-1)*a)+1)) -
      a*(n*a+1)*((h+1)*(2*c-n*h)) =
      (c-h)*(c-n*a)*(a*c*(n-2)+a*h*n+a*n-c*c+c*h+h+1) := by grind
  omega

private theorem mainBound (n c a h : Int) (hn : 2 ≤ n) (ha : 0 ≤ a)
    (hh : 0 ≤ h) (hu : h ≤ c) (hc : n*a ≤ c) :
    a*(n*a+1)*((h+1)*(2*c-n*h)) ≤
    c*(c+1)*(tri a - tri (a-h-1) - tri (h-(c-(n-1)*a))) := by
  have hb : a ≤ c - (n-1)*a := by grind
  unfold tri
  rw [show max 0 a = a by omega]
  by_cases h1 : h < a
  · rw [show max 0 (a-h-1) = a-h-1 by omega,
      show max 0 (h-(c-(n-1)*a)) = 0 by omega]
    have hz := start n c a h hn ha h1 hh hc
    grind
  · rw [show max 0 (a-h-1) = 0 by omega]
    by_cases h2 : h ≤ c-(n-1)*a
    · rw [show max 0 (h-(c-(n-1)*a)) = 0 by omega]
      have hm := mid n c a h hn (by omega) ha (by omega)
      have hz := Int.mul_le_mul_of_nonneg_left hm ha
      grind
    · rw [show max 0 (h-(c-(n-1)*a)) = h-(c-(n-1)*a) by omega]
      have hz := finish n c a h hn ha (by omega) hu hc
      grind

theorem layerBound (n c a : Int) (h : Nat) (hn : 2 ≤ n) (ha : 0 ≤ a)
    (hu : (h : Int) ≤ c) (hc : n*a ≤ c) :
    a*(n*a+1)*layer (fun i => c-n*i) h ≤
    c*(c+1)*(layer (fun i => max 0 (a-i)) h -
      layer (fun i => max 0 (i-(c-(n-1)*a))) h) := by
  have hb : 0 ≤ c - (n-1)*a := by grind
  have hz := mainBound n c a h hn ha (by omega) hu hc
  rw [← linear n c h, ← triLo a h, ← triHi _ hb h] at hz
  grind

theorem totalBound (n c a : Int) (hs : List Nat) (hn : 2 ≤ n) (ha : 0 ≤ a)
    (hu : ∀ h ∈ hs, (h : Int) ≤ c) (hc : n*a ≤ c) :
    a*(n*a+1)*total (fun i => c-n*i) hs ≤
    c*(c+1)*(total (fun i => max 0 (a-i)) hs -
      total (fun i => max 0 (i-(c-(n-1)*a))) hs) := by
  induction hs with
  | nil => simp [total]
  | cons h hs ih =>
    have hz := layerBound n c a h hn ha (hu h (by simp)) hc
    have hw := ih (by intro j hj; exact hu j (by simp [hj]))
    simp only [total]
    grind

theorem deficits (n c a : Int) (hs : List Nat) (hn : 2 ≤ n) (ha : 0 ≤ a)
    (hu : ∀ h ∈ hs, (h : Int) ≤ c) (hc : n*a ≤ c)
    (hmean : total (fun i => c-n*i) hs = 0) :
    total (fun i => max 0 (i-(c-(n-1)*a))) hs ≤
    total (fun i => max 0 (a-i)) hs := by
  by_cases h0 : c = 0
  · have he : a = 0 := by
      have ht := Int.mul_le_mul_of_nonneg_right hn ha
      omega
    subst c; subst a
    clear hmean hc
    induction hs with
    | nil => simp [total]
    | cons h hs ih =>
      have hh : h = 0 := by have := hu h (by simp); omega
      subst h
      have hw := ih (by intro j hj; exact hu j (by simp [hj]))
      simp [total,layer] at hw ⊢
      exact hw
  · have hp := Int.mul_nonneg (by omega : 0 ≤ n) ha
    have hpos := Int.mul_pos (by omega : 0 < c) (by omega : 0 < c+1)
    have hz := totalBound n c a hs hn ha hu hc
    rw [hmean,Int.mul_zero] at hz
    apply Classical.byContradiction
    intro hx
    have ha' := Int.mul_pos hpos (by omega :
      0 < total (fun i => max 0 (i-(c-(n-1)*a))) hs -
          total (fun i => max 0 (a-i)) hs)
    grind

#print axioms deficits
end Deficits
