import SharpCostComparison
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Simultaneous extraction and divisor-count thresholds for OEIS A343087

GPT 6.3 Astra

For every positive x and finite J ⊆ {2,3,...}, this file constructs
a family of factors whose product divides x. The j-th factor has
exactly 2 ^ L j τ(x) divisors, where L counts prime factors at least j
with multiplicity. We deduce the exclusion bound D (2*n) * D n for
composite solutions with more than four divisors.

See Theorem 1 and Corollary 2 of
“Integers with a prescribed power as divisor count.”
-/

namespace A343Equality

open ArithmeticFunction OMA.R_oeis_a343087_R1_H2_R1
open scoped ArithmeticFunction.Omega

noncomputable def D (j : ℕ) : ℕ := (common_minimum j).choose

theorem D_least (j : ℕ) : IsLeast {x : ℕ | x.divisors.card = 2 ^ j} (D j) :=
  (common_minimum j).choose_spec.1

theorem D_first_costs (j : ℕ) : ∃ S : Finset ℕ, S.card = j ∧
    (∀ a ∈ S, ∃ r i : ℕ, r.Prime ∧ a = r ^ (2 ^ i)) ∧
    D j = (∏ a ∈ S, a) ∧
    (∀ a ∈ S, ∀ b : ℕ, b ∉ S → (∃ r i : ℕ, r.Prime ∧ b = r ^ (2 ^ i)) → a < b) := by
  have hmin := (common_minimum j).choose_spec.2.2
  obtain ⟨S, hcard, hcost, heq⟩ := hmin.1
  refine ⟨S, hcard, hcost, heq, ?_⟩
  intro a ha b hb hbc
  have hn : b ∉ S.erase a := fun h => hb (Finset.mem_of_mem_erase h)
  have hsize : (insert b (S.erase a)).card = j := by
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨a, ha⟩
    rw [Finset.card_insert_of_notMem hn, Finset.card_erase_of_mem ha]
    omega
  have hnew : ∀ c ∈ insert b (S.erase a), ∃ r i : ℕ, r.Prime ∧ c = r ^ (2 ^ i) := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact hbc
    · exact hcost c (Finset.mem_of_mem_erase hc)
  have hbound : D j ≤ ∏ c ∈ insert b (S.erase a), c :=
    hmin.2 ⟨_, hsize, hnew, rfl⟩
  have hold : D j = a * ∏ c ∈ S.erase a, c :=
    heq.trans (Finset.mul_prod_erase S (fun c : ℕ => c) ha).symm
  rw [hold, Finset.prod_insert hn] at hbound
  apply lt_of_le_of_ne
  · by_contra! hlt
    have hpos : 0 < ∏ c ∈ S.erase a, c := by
      apply Finset.prod_pos
      intro c hc
      obtain ⟨r, i, hr, rfl⟩ := hcost c (Finset.mem_of_mem_erase hc)
      exact Nat.pow_pos hr.pos
    exact (not_lt_of_ge hbound) (Nat.mul_lt_mul_of_pos_right hlt hpos)
  · exact fun h => hb (h ▸ ha)

theorem factorial_le_D (j : ℕ) : Nat.factorial (j + 1) ≤ D j := by
  obtain ⟨S, hcard, hcost, heq, _⟩ := D_first_costs j
  rw [heq, ← hcard]
  apply factorial_le_prod S
  intro a ha
  obtain ⟨p, i, hp, rfl⟩ := hcost a ha
  exact hp.two_le.trans (by
    simpa using Nat.pow_le_pow_right hp.pos (show 0 < 2 ^ i by positivity))

theorem composite_D_lower_bound {n m : ℕ} (hm : 2 ≤ m) (hnp : ¬m.Prime)
    (heq : (m - 1).divisors.card = m.divisors.card ^ n) : D (2 * n) ≤ m - 1 := by
  obtain ⟨y, hd, hy⟩ := composite_has_power_divisor hm hnp heq
  exact ((D_least _).2 hy).trans (Nat.le_of_dvd (by omega) hd)

theorem tail_iff_D : H2 ↔
    ∀ n p : ℕ, 512 < n →
      IsLeast {q : ℕ | q.Prime ∧ (q - 1).divisors.card = 2 ^ n} p →
      p - 1 < D (2 * n) := by
  rw [tail_iff]
  exact ⟨fun h n p hn hp => h n p hn hp _ (D_least _).1,
    fun h n p hn hp _ hx => (h n p hn hp).trans_le ((D_least _).2 hx)⟩

theorem minima_of_sharp_tail (hsmall : H1)
    (hlarge : ∀ n : ℕ, 512 < n → ∃ q : ℕ, q.Prime ∧
      (q - 1).divisors.card = 2 ^ n ∧ q - 1 < D (2 * n)) :
    type_of% @OMA.S_oeis_a343087.main := by
  apply OMA.R_oeis_a343087_R1.main
  · intro n hn
    by_cases hcut : n ≤ 512
    · obtain ⟨q, hq, he, _⟩ := hsmall n hn hcut
      exact ⟨q, hq, he⟩
    · obtain ⟨q, hq, he, _⟩ := hlarge n (by omega)
      exact ⟨q, hq, he⟩
  · apply OMA.R_oeis_a343087_R1_H2_R1.main hsmall
    apply tail_iff_D.mpr
    intro n p hn hp
    obtain ⟨q, hq, he, hbound⟩ := hlarge n hn
    have hpq : p ≤ q := hp.2 ⟨hq, he⟩
    omega

def layer (j : ℕ) (l : List ℕ) : ℕ := (l.filter (fun p => decide (j ≤ p))).length
def L (j s : ℕ) : ℕ := layer j s.primeFactorsList

lemma L_mul (j : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    L j (a * b) = L j a + L j b := by
  have h := ((Nat.perm_primeFactorsList_mul ha hb).filter (fun p => decide (j ≤ p))).length_eq
  simpa only [L, layer, List.filter_append, List.length_append] using h

lemma L_pow (j : ℕ) {a : ℕ} (ha : a ≠ 0) (n : ℕ) :
    L j (a ^ n) = n * L j a := by
  induction n with
  | zero => simp [L, layer]
  | succ n ih => rw [pow_succ, L_mul j (pow_ne_zero _ ha) ha, ih, Nat.succ_mul]

private lemma small_layers (l : List ℕ) (hl : ∀ p ∈ l, Nat.Prime p) :
    layer 2 l = l.length ∧ (layer 3 l = 0 → l.prod = 2 ^ l.length) := by
  induction l with
  | nil => simp [layer]
  | cons p l ih =>
    have hp := (hl p (List.mem_cons_self)).two_le
    have h := ih (fun r hr => hl r (List.mem_cons_of_mem _ hr))
    constructor
    · have e : layer 2 (p :: l) = layer 2 l + 1 := by simp [layer, hp]
      rw [e, h.1, List.length_cons]
    · intro hz
      by_cases h3 : 3 ≤ p
      · simp [layer, h3] at hz
      · have h2 : p = 2 := by omega
        subst p
        have hz' : layer 3 l = 0 := by simpa [layer] using hz
        rw [List.length_cons, pow_succ', List.prod_cons, h.2 hz']

lemma L_two (s : ℕ) : L 2 s = Ω s :=
  (small_layers s.primeFactorsList (fun _ h => Nat.prime_of_mem_primeFactorsList h)).1

lemma L_three_zero {s : ℕ} (hs : s ≠ 0) (h : L 3 s = 0) : s = 2 ^ Ω s := by
  have he := (small_layers s.primeFactorsList
    (fun _ hh => Nat.prime_of_mem_primeFactorsList hh)).2 h
  rw [Nat.prod_primeFactorsList hs] at he
  exact he

private lemma layer_costs (J : Finset ℕ) (hJ : ∀ j ∈ J, 2 ≤ j)
    (l : List ℕ) (hl : ∀ p ∈ l, Nat.Prime p) :
    (∑ j ∈ J, (2 ^ layer j l - 1)) + 1 ≤ l.prod ∧ 2 ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp [layer]
  | cons p l ih =>
    have hp := (hl p (List.mem_cons_self)).two_le
    obtain ⟨ih1, ih2⟩ := ih (fun r hr => hl r (List.mem_cons_of_mem _ hr))
    rw [List.prod_cons, List.length_cons, pow_succ']
    refine ⟨?_, Nat.mul_le_mul hp ih2⟩
    have hstep (j : ℕ) :
        2 ^ layer j (p :: l) - 1 =
          (2 ^ layer j l - 1) + (if j ≤ p then 2 ^ layer j l else 0) := by
      have hpos : 0 < 2 ^ layer j l := by positivity
      by_cases hj : j ≤ p
      · have he : layer j (p :: l) = layer j l + 1 := by simp [layer, hj]
        rw [he, pow_succ, if_pos hj]
        omega
      · simp [layer, hj]
    have hsub : J.filter (fun j => j ≤ p) ⊆ Finset.Icc 2 p := by
      intro j hj
      obtain ⟨hmem, hle⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_Icc.mpr ⟨hJ j hmem, hle⟩
    have hsize := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hsize
    have hsum : (∑ j ∈ J with j ≤ p, 2 ^ layer j l) ≤ (p - 1) * l.prod := by
      calc
        _ ≤ ∑ _j ∈ J.filter (fun j => j ≤ p), l.prod := by
          apply Finset.sum_le_sum
          intro j _
          have hlen : layer j l ≤ l.length := List.length_filter_le _ _
          exact (Nat.pow_le_pow_right (by decide) hlen).trans ih2
        _ ≤ (p - 1) * l.prod := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (by omega)
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter]
    have he : (p - 1) * l.prod + l.prod = p * l.prod := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ p by omega)]
    omega

theorem simultaneous_extraction (J : Finset ℕ) (hJ : ∀ j ∈ J, 2 ≤ j)
    {x : ℕ} (hx : 0 < x) :
    ∃ f : ℕ → ℕ, (∏ j ∈ J, f j) ∣ x ∧
      ∀ j ∈ J, (f j).divisors.card = 2 ^ L j x.divisors.card := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx1 : x = 1
    · subst x
      exact ⟨fun _ => 1, by simp, by simp [L, layer]⟩
    let p := x.minFac
    have hp : p.Prime := Nat.minFac_prime hx1
    have hpx : p ∣ x := Nat.minFac_dvd x
    obtain ⟨e, t, ht, hpt, heq⟩ := OMA.R_oeis_a343087_R1.extract_prime_pow hp hx
    have he : 0 < e := by
      by_contra! h
      have hz : e = 0 := by omega
      rw [hz, pow_zero, one_mul] at heq
      exact hpt (heq ▸ hpx)
    have htx : t < x := by
      have hpe : 1 < p ^ e := by
        have hle : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
        rw [pow_one] at hle
        exact lt_of_lt_of_le hp.one_lt hle
      rw [heq]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hpe ht
    have hτ : x.divisors.card = (e + 1) * t.divisors.card := by
      rw [heq, OMA.R_oeis_a343087_R1.card_divisors_mul_of_coprime
        ((hp.coprime_iff_not_dvd.mpr hpt).pow_left e),
        OMA.R_oeis_a343087_R1.card_divisors_prime_pow hp]
    have hτt : t.divisors.card ≠ 0 :=
      (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr ht.ne'⟩).ne'
    obtain ⟨f, hdiv, hf⟩ := ih t htx ht
    let a := fun j => 2 ^ L j (e + 1) - 1
    refine ⟨fun j => p ^ a j * f j, ?_, ?_⟩
    · have hcost := (layer_costs J hJ (e + 1).primeFactorsList
        (fun _ hh => Nat.prime_of_mem_primeFactorsList hh)).1
      rw [Nat.prod_primeFactorsList (Nat.succ_ne_zero e)] at hcost
      have hle : (∑ j ∈ J, a j) ≤ e := Nat.le_of_succ_le_succ hcost
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, heq]
      exact Nat.mul_dvd_mul (pow_dvd_pow _ hle) hdiv
    · intro j hj
      have hpf : ¬ p ∣ f j := fun h =>
        hpt ((h.trans (Finset.dvd_prod_of_mem f hj)).trans hdiv)
      have ha : a j + 1 = 2 ^ L j (e + 1) :=
        Nat.sub_add_cancel (show 0 < 2 ^ L j (e + 1) by positivity)
      rw [OMA.R_oeis_a343087_R1.card_divisors_mul_of_coprime
        ((hp.coprime_iff_not_dvd.mpr hpf).pow_left _),
        OMA.R_oeis_a343087_R1.card_divisors_prime_pow hp, ha,
        hf j hj, ← pow_add, hτ, L_mul j (Nat.succ_ne_zero _) hτt]

theorem layered_bound (J : Finset ℕ) (hJ : ∀ j ∈ J, 2 ≤ j)
    {x : ℕ} (hx : 0 < x) : (∏ j ∈ J, D (L j x.divisors.card)) ≤ x := by
  obtain ⟨f, hdiv, hf⟩ := simultaneous_extraction J hJ hx
  exact (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun j hj => (D_least _).2 (hf j hj))).trans
    (Nat.le_of_dvd hx hdiv)

theorem layered_power_bound (J : Finset ℕ) (hJ : ∀ j ∈ J, 2 ≤ j)
    {x k n : ℕ} (hx : 0 < x) (hk : k ≠ 0) (heq : x.divisors.card = k ^ n) :
    (∏ j ∈ J, D (n * L j k)) ≤ x := by
  have h := layered_bound J hJ hx
  simp_rw [heq, L_pow _ hk] at h
  exact h

theorem D_mono : Monotone D := by
  intro i j hij
  have hD : 0 < D j := (Nat.factorial_pos _).trans_le (factorial_le_D _)
  have hτ : (D j).divisors.card = 2 ^ j := (D_least j).1
  obtain ⟨y, hy, hyτ⟩ := divisor_of_large_omega hD (show i ≤ Ω (D j).divisors.card by
    rw [hτ, cardFactors_apply_prime_pow Nat.prime_two]; exact hij)
  exact ((D_least i).2 hyτ).trans (Nat.le_of_dvd hD hy)

theorem D_supermul (i j : ℕ) : D i * D j ≤ D (i + j) := by
  obtain ⟨S, hcard, hcost, heq, _⟩ := D_first_costs (i + j)
  obtain ⟨T, hsub, hT⟩ := Finset.exists_subset_card_eq (show i ≤ S.card by omega)
  have hU : (S \ T).card = j := by rw [Finset.card_sdiff_of_subset hsub, hcard, hT]; omega
  have hmin (k : ℕ) (U : Finset ℕ) (hUS : U ⊆ S) (hk : U.card = k) :
      D k ≤ ∏ a ∈ U, a :=
    (common_minimum k).choose_spec.2.2.2 ⟨U, hk, fun a ha => hcost a (hUS ha), rfl⟩
  rw [heq, ← Finset.prod_sdiff hsub, Nat.mul_comm (D i) (D j)]
  exact Nat.mul_le_mul (hmin j (S \ T) Finset.sdiff_subset hU) (hmin i T hsub hT)

theorem D_split_bound {x : ℕ} (hx : 0 < x) :
    D (Ω x.divisors.card) * D (L 3 x.divisors.card) ≤ x := by
  have h := layered_bound {2, 3} (by intro j hj; simp at hj; omega) hx
  simpa [L_two] using h

theorem large_divisor_count_exclusion {m n : ℕ} (hm : 2 ≤ m) (hnp : ¬m.Prime)
    (heq : (m - 1).divisors.card = m.divisors.card ^ n) (h4 : 4 < m.divisors.card) :
    D (2 * n) * D n ≤ m - 1 := by
  have hx : 0 < m - 1 := by omega
  have hτ : m.divisors.card ≠ 0 := by omega
  have h1 := composite_omega_lower_bound hm hnp heq
  have hbound := D_split_bound hx
  by_cases hz : L 3 m.divisors.card = 0
  · have he := L_three_zero hτ hz
    have h3 : 3 ≤ Ω m.divisors.card := by
      by_contra! hlt
      have h := Nat.pow_le_pow_right (show 0 < 2 by decide)
        (show Ω m.divisors.card ≤ 2 by omega)
      rw [← he] at h
      norm_num at h
      omega
    have hle : 2 * n + n ≤ Ω (m - 1).divisors.card := by
      rw [heq, cardFactors_pow]
      have := Nat.mul_le_mul_left n h3
      omega
    have hD : D (Ω (m - 1).divisors.card) ≤ m - 1 := by
      have h := layered_bound {2} (by simp) hx
      simpa [L_two] using h
    exact (D_supermul _ _).trans ((D_mono hle).trans hD)
  · have hle : n ≤ L 3 (m - 1).divisors.card := by
      rw [heq, L_pow 3 hτ]
      simpa only [mul_one] using Nat.mul_le_mul_left n (show 1 ≤ L 3 m.divisors.card by omega)
    exact (Nat.mul_le_mul (D_mono h1) (D_mono hle)).trans hbound

#print axioms D_first_costs
#print axioms factorial_le_D
#print axioms composite_D_lower_bound
#print axioms tail_iff_D
#print axioms minima_of_sharp_tail

#print axioms simultaneous_extraction
#print axioms layered_power_bound
#print axioms large_divisor_count_exclusion

end A343Equality
