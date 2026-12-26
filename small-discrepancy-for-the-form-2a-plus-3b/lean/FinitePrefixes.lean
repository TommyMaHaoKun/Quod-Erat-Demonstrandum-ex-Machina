import OMAStatements.S_mo_156813

/-!
# Arbitrarily long finite prefixes and MathOverflow 156813

Author: GPT 6.3 Astra
Source: https://mathoverflow.net/questions/156813

The finite condition is a family of inequalities about finite sets of
positive integers.  The witnesses for different final indices need not
be nested. Compactness produces one set satisfying all the inequalities.

The last theorem uses the error bound with a squared logarithm. The
construction of witnesses for all lengths is a separate hypothesis here.
-/

open Filter Asymptotics Topology Finset OMA.S_mo_156813

namespace SmallDiscrepancy

noncomputable section

def pairCount (S : Finset ℕ) (n : ℕ) : ℕ :=
  ((S ×ˢ S).filter (fun p => 2*p.1 + 3*p.2 ≤ n)).card

def err (A : Set ℕ) (C : ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ range (n+1), ((r23 A m : ℝ) - C)

def rate (n : ℕ) : ℝ :=
  (n : ℝ) ^ (1 / 4 : ℝ) / √(Real.log n)

def admitsPrefixes (C : ℝ) (b : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, ∃ S : Finset ℕ, (∀ i ∈ S, 0 < i ∧ i ≤ N) ∧
    ∀ n ≤ N, |(pairCount S n : ℝ) - ((n : ℝ) + 1)*C| ≤ b n

lemma finite_sum (S : Finset ℕ) (n : ℕ) :
    ∑ m ∈ range (n+1), r23 (S : Set ℕ) m = pairCount S n := by
  have h (m : ℕ) : r23 (S : Set ℕ) m = ∑ p ∈ S ×ˢ S,
      if 2*p.1 + 3*p.2 = m then 1 else 0 := by
    have he : {p : ℕ × ℕ | p.1 ∈ (S : Set ℕ) ∧ p.2 ∈ (S : Set ℕ) ∧
        2*p.1 + 3*p.2 = m} =
        (↑((S ×ˢ S).filter (fun p => 2*p.1 + 3*p.2 = m)) : Set (ℕ × ℕ)) := by
      ext p
      simp [and_assoc]
    rw [r23, he, Set.ncard_coe_finset]
    simp
  simp_rw [h]
  rw [sum_comm]
  simp [pairCount]

lemma finite_err (S : Finset ℕ) (C : ℝ) (n : ℕ) :
    err (S : Set ℕ) C n = (pairCount S n : ℝ) - ((n : ℝ)+1)*C := by
  rw [err, sum_sub_distrib, ← finite_sum, Nat.cast_sum, sum_const, card_range]
  simp

lemma local_err {A B : Set ℕ} {n : ℕ} (C : ℝ)
    (h : ∀ i ≤ n, i ∈ A ↔ i ∈ B) : err A C n = err B C n := by
  unfold err
  apply sum_congr rfl
  intro m hm
  have hmn := mem_range.mp hm
  have he : {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ 2*p.1 + 3*p.2 = m} =
      {p : ℕ × ℕ | p.1 ∈ B ∧ p.2 ∈ B ∧ 2*p.1 + 3*p.2 = m} := by
    ext p
    simp only [Set.mem_ofPred_eq]
    by_cases hh : 2*p.1 + 3*p.2 = m
    · rw [h p.1 (by omega), h p.2 (by omega)]
    · simp [hh]
  rw [r23, r23, he]

theorem compactness (C : ℝ) (b : ℕ → ℝ) :
    admitsPrefixes C b ↔
      ∃ A : Set ℕ, A ⊆ Set.Ioi 0 ∧ ∀ n, |err A C n| ≤ b n := by
  classical
  constructor
  · intro h
    unfold admitsPrefixes at h
    choose S hs he using h
    let x (N i : ℕ) : Bool := decide (i ∈ S N)
    obtain ⟨y, φ, hφ, hy⟩ := CompactSpace.tendsto_subseq x
    let A : Set ℕ := {i | y i = true}
    have stabilizes (i : ℕ) : ∀ᶠ j in atTop, i ∈ A ↔ i ∈ S (φ j) := by
      have ht := (tendsto_pi_nhds.mp hy) i
      rw [nhds_discrete] at ht
      have ht' := tendsto_pure.mp ht
      filter_upwards [ht'] with j hj
      change decide (i ∈ S (φ j)) = y i at hj
      change y i = true ↔ _
      rw [← hj, decide_eq_true_eq]
    refine ⟨A, ?_, ?_⟩
    · intro i hi
      obtain ⟨j,hj⟩ := (stabilizes i).exists
      exact (hs _ i (hj.mp hi)).1
    intro n
    have agree : ∀ᶠ j in atTop, ∀ i ∈ range (n+1),
        i ∈ A ↔ i ∈ S (φ j) :=
      (eventually_all_finset _).mpr fun i _ => stabilizes i
    obtain ⟨j,hj,hjn⟩ := (agree.and (eventually_ge_atTop n)).exists
    rw [local_err (A := A) (B := (S (φ j) : Set ℕ)) C
      (fun i hi => hj i (mem_range.mpr (by omega))), finite_err]
    exact he _ n (hjn.trans (hφ.id_le j))
  · rintro ⟨A,hA,h⟩ N
    let S := (range (N+1)).filter (· ∈ A)
    refine ⟨S, ?_, ?_⟩
    · intro i hi
      obtain ⟨hiN,hia⟩ := mem_filter.mp hi
      exact ⟨hA hia, Nat.lt_succ_iff.mp (mem_range.mp hiN)⟩
    intro n hn
    rw [← finite_err, local_err (B := A) C]
    · exact h n
    · intro i hi
      simp [S, hi.trans hn]


lemma rate_le_linear : ∀ᶠ n in atTop, ‖rate n‖ ≤ (n : ℝ) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), ht.eventually (eventually_ge_atTop 1)]
    with n hn hlog
  change 1 ≤ Real.log (n : ℝ) at hlog
  have hroot : 1 ≤ √(Real.log n) := by
    simpa using Real.sqrt_le_sqrt hlog
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : (n : ℝ) ^ (1/4 : ℝ) ≤ (n : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn' (show (1/4 : ℝ) ≤ 1 by norm_num)
  rw [rate, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (div_le_self (by positivity) hroot).trans hp

lemma infinite_of_err {A : Set ℕ} {C : ℝ} (hC : 0 < C)
    (h : err A C =o[atTop] rate) : A.Infinite := by
  classical
  by_contra hf
  let S := (Set.not_infinite.mp hf).toFinset
  have he : A = (S : Set ℕ) := by ext; simp [S]
  rw [he] at h
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlarge : ∀ᶠ n : ℕ in atTop, (S.card : ℝ)^2 / (C/2) < (n : ℝ) :=
    ht.eventually (eventually_gt_atTop _)
  obtain ⟨n, hn, hlin, hbig⟩ := ((isLittleO_iff.mp h (show 0 < C/2 by positivity)).and
    (rate_le_linear.and hlarge)).exists
  have hbound : (pairCount S n : ℝ) ≤ (S.card : ℝ)^2 := by
    have hx : pairCount S n ≤ S.card^2 := by
      rw [pairCount, sq, ← card_product]
      exact card_filter_le _ _
    exact_mod_cast hx
  rw [Real.norm_eq_abs, finite_err] at hn
  have h1 := (abs_le.mp hn).1
  have h2 := (div_lt_iff₀ (show 0 < C/2 by positivity)).mp hbig
  have h3 := mul_le_mul_of_nonneg_left hlin (show 0 ≤ C/2 by positivity)
  linarith

/-- A necessary and sufficient uniform finite feasibility criterion. -/
theorem disproof_iff_prefixes :
    (¬ (type_of% @OMA.S_mo_156813.main)) ↔
      ∃ (C : ℝ) (b : ℕ → ℝ), 0 < C ∧ b =o[atTop] rate ∧ admitsPrefixes C b := by
  classical
  constructor
  · intro h
    obtain ⟨A,C,hA,_,hC,hE⟩ := not_not.mp h
    change err A C =o[atTop] rate at hE
    refine ⟨C,fun n => |err A C n|,hC,?_,(compactness _ _).mpr ⟨A,hA,fun _ => le_rfl⟩⟩
    rw [isLittleO_iff] at hE ⊢
    intro ε hε
    simpa only [Real.norm_eq_abs, abs_abs] using hE hε
  · rintro ⟨C,b,hC,hb,h⟩ hn
    obtain ⟨A,hA,he⟩ := (compactness _ _).mp h
    have hE : err A C =o[atTop] rate := by
      rw [isLittleO_iff] at hb ⊢
      intro ε hε
      filter_upwards [hb hε] with n hn
      rw [Real.norm_eq_abs]
      exact (he n).trans ((le_abs_self _).trans (by rwa [Real.norm_eq_abs] at hn))
    exact hn ⟨A,C,hA,infinite_of_err hC hE,hC,hE⟩

lemma log_squared_rate (K : ℝ) (hK : 0 ≤ K) :
    (fun n : ℕ => K * (n : ℝ) ^ (1/4 : ℝ) / (Real.log n)^2) =o[atTop] rate := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (K/ε))] with n hn hk
  change 1 ≤ Real.log (n : ℝ) at hn
  change K/ε ≤ Real.log (n : ℝ) at hk
  have hl : 0 < Real.log (n : ℝ) := by linarith
  have hroot : √(Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
    exact (Real.sqrt_le_left hl.le).mpr (by nlinarith)
  have h1 : K * √(Real.log n) ≤ ε * (Real.log n)^2 := by
    calc
      _ ≤ K * Real.log n := mul_le_mul_of_nonneg_left hroot hK
      _ ≤ (Real.log n * ε) * Real.log n :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hk) hl.le
      _ = _ := by ring
  rw [rate, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), ← mul_div_assoc]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h1
    (show 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) by positivity)]

/-- The compactness step for the quantitative finite estimate in the paper. -/
theorem disproof_of_log_squared_prefixes (C K : ℝ) (hC : 0 < C) (hK : 0 ≤ K)
    (N₀ : ℕ) (h : ∀ N : ℕ, ∃ S : Finset ℕ, (∀ i ∈ S, 0 < i ∧ i ≤ N) ∧
      ∀ n ≤ N, N₀ ≤ n → |(pairCount S n : ℝ) - ((n : ℝ)+1)*C| ≤
        K * (n : ℝ) ^ (1/4 : ℝ) / (Real.log n)^2) :
    ¬ (type_of% @OMA.S_mo_156813.main) := by
  classical
  let b (n : ℕ) := if N₀ ≤ n then K * (n : ℝ) ^ (1/4 : ℝ) / (Real.log n)^2
    else ((n : ℝ)+1)^2 + ((n : ℝ)+1)*C
  have hb : b =o[atTop] rate := by
    rw [isLittleO_iff]
    intro ε hε
    filter_upwards [isLittleO_iff.mp (log_squared_rate K hK) hε, eventually_ge_atTop N₀]
      with n he hn
    simpa [b,hn] using he
  refine disproof_iff_prefixes.mpr ⟨C,b,hC,hb,?_⟩
  intro N
  obtain ⟨S,hS,he⟩ := h N
  refine ⟨S,hS,?_⟩
  intro n hn
  dsimp [b]
  split
  · exact he n hn ‹_›
  · have hcount : (pairCount S n : ℝ) ≤ ((n : ℝ)+1)^2 := by
      have hx : pairCount S n ≤ (n+1)^2 := by
        rw [pairCount, sq]
        have hsub : ((S ×ˢ S).filter (fun p => 2*p.1 + 3*p.2 ≤ n)) ⊆
            range (n+1) ×ˢ range (n+1) := by
          intro p hp
          have := (mem_filter.mp hp).2
          simp only [mem_product, mem_range]
          constructor <;> omega
        simpa using card_le_card hsub
      exact_mod_cast hx
    have h0 : 0 ≤ (pairCount S n : ℝ) := by positivity
    have h1 : 0 ≤ ((n : ℝ)+1)*C := by positivity
    rw [abs_le]
    constructor <;> linarith

end

end SmallDiscrepancy
