import Init

-- Author: GPT 6.3 Astra
-- SPDX-License-Identifier: Apache-2.0

/-!
# A parity certificate for Denewade's consecutive-support question

A profile counts occurrences of the twelve values. A partition consists of
triples with entries in this support and sum 15. The two finite certificates
below are checked by kernel reduction. No LP solver is needed.
-/

namespace ConsecutiveSupport

abbrev Value := Fin 12
abbrev Profile := Value → Nat
abbrev Triple := Value × Value × Value

def p (i : Value) : Nat :=
  if i = 1 then 4 else if i = 5 then 3 else if i = 11 then 2 else 1

def single (x i : Value) : Nat := if i = x then 1 else 0

def hist (t : Triple) (i : Value) : Nat :=
  single t.1 i + single t.2.1 i + single t.2.2 i

def total (t : Triple) := t.1.val + t.2.1.val + t.2.2.val

def counts : List Triple → Profile
  | [] => fun _ => 0
  | t :: ts => fun i => hist t i + counts ts i

def good : List Triple → Prop
  | [] => True
  | t :: ts => total t = 15 ∧ good ts

def possible (q : Profile) : Prop := ∃ ts : List Triple, good ts ∧ counts ts = q

def pos (q : Profile) :=
  2 * q 3 + q 4 + q 6 + q 7 + q 8 + 2 * q 9 + q 10

def neg (q : Profile) := q 0 + 2 * q 1

theorem fullSupport : ∀ i : Value, 0 < p i := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem column :
    ∀ a b c : Value, total (a,b,c) = 15 →
      neg (hist (a,b,c)) ≤ pos (hist (a,b,c)) ∧
      (neg (hist (a,b,c)) = pos (hist (a,b,c)) → hist (a,b,c) 2 % 2 = 0) := by
  decide

private theorem bound (ts : List Triple) (h : good ts) :
    neg (counts ts) ≤ pos (counts ts) ∧
    (neg (counts ts) = pos (counts ts) → counts ts 2 % 2 = 0) := by
  induction ts with
  | nil => decide
  | cons t ts ih =>
    rcases t with ⟨a,b,c⟩
    rw [good] at h
    have ht := column a b c h.1
    have hr := ih h.2
    simp only [neg, pos, counts] at ht hr ⊢
    omega

theorem parity (k : Nat) (h : possible (fun i => k * p i)) : k % 2 = 0 := by
  obtain ⟨ts, hg, he⟩ := h
  have hb := bound ts hg
  rw [he] at hb
  have hz : neg (fun i => k * p i) = pos (fun i => k * p i) := by
    change k * 1 + 2 * (k * 4) = 2 * (k * 1) + k * 1 + k * 1 + k * 1 +
      k * 1 + 2 * (k * 1) + k * 1
    omega
  have hr := hb.2 hz
  change k * 1 % 2 = 0 at hr
  omega

def witness : List Triple :=
  [(0,4,11),(1,3,11),(1,3,11),(2,2,11),(0,5,10),(1,4,10),
   (1,5,9),(1,5,9),(1,6,8),(1,6,8),(1,7,7),(5,5,5)]

theorem double : possible (fun i => 2 * p i) := by
  refine ⟨witness, ?_, ?_⟩
  · simp only [witness, good]
    decide
  · funext i
    exact (by decide : ∀ j : Value, counts witness j = 2 * p j) i

theorem tripleImpossible : ¬ possible (fun i => 3 * p i) := by
  intro h
  have hp := parity 3 h
  omega

private theorem appendGood (ts us : List Triple) (ht : good ts) (hu : good us) :
    good (ts ++ us) := by
  induction ts with
  | nil => exact hu
  | cons t ts ih =>
    rw [good] at ht
    exact ⟨ht.1, ih ht.2⟩

private theorem appendCounts (ts us : List Triple) (i : Value) :
    counts (ts ++ us) i = counts ts i + counts us i := by
  induction ts with
  | nil => simp [counts]
  | cons t ts ih =>
    simp only [List.cons_append, counts, ih, Nat.add_assoc]

private theorem evenPossible (j : Nat) : possible (fun i => (2 * j) * p i) := by
  induction j with
  | zero =>
    refine ⟨[], True.intro, ?_⟩
    funext i
    simp [counts]
  | succ j ih =>
    obtain ⟨ts, ht, et⟩ := ih
    obtain ⟨us, hu, eu⟩ := double
    refine ⟨ts ++ us, appendGood ts us ht hu, ?_⟩
    funext i
    rw [appendCounts, et, eu, Nat.mul_succ, Nat.add_mul]

theorem classification (k : Nat) :
    possible (fun i => k * p i) ↔ k % 2 = 0 := by
  refine ⟨parity k, fun hk => ?_⟩
  have eq : k = 2 * (k / 2) := by omega
  rw [eq]
  exact evenPossible _

end ConsecutiveSupport
