import OMAStatements.S_arxiv_2507_05243

-- Reduction arxiv-2507.05243.R1
-- Credit: @TommyMaHaoKun (agent: Codex, model GPT 6.3 Astra)
-- Source: https://arxiv.org/abs/2507.05243v3, Conjecture 1.2

/-!
# A finite moment reduction for Fourier algebra amenability constants

Use an open abelian normal subgroup H of index N. On each tuple of cosets
of H the product of k commutators has an image R which is a coset of a
subgroup. Assign it mass 1 / |R| if it contains the identity and zero
otherwise. An infinite image contributes zero by the convention for ncard.

The average over tuples determines the k-th moment of the distribution of
inverse squared dimensions. One estimate constructs the distribution on
the discrete side and gives a lower bound for the anti-diagonal norm.
The other estimate uses approximate diagonals on the locally compact side.
The Vandermonde argument below shows that the first N moments determine
all the entries of these two vectors of weights.
-/

namespace OMA.R_arxiv_2507_05243_R1

open MeasureTheory OMA.S_arxiv_2507_05243
open scoped ENNReal NNReal Classical

universe u

/-- Runde's lower bound, in the finite test formulation. -/
def H1 : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G), μ.IsHaarMeasure → μ.Regular →
    ∀ C, ApproximateDiagonalBound μ C →
      stieltjesNorm (antiDiagonalIndicator (G := G)) ≤ C

/-- The finite anti-diagonal norm criterion, with a normal open subgroup. -/
def H2 : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G],
    stieltjesNorm (antiDiagonalIndicator (G := G)) < ⊤ →
    ∃ (N : ℕ) (H : Subgroup G) (r : Fin N → G),
      0 < N ∧ H.Normal ∧ (∀ x y : H, x * y = y * x) ∧ IsOpen (H : Set G) ∧
      ∀ x : G, ∃! i, (r i)⁻¹ * x ∈ H

/-- Estimate from the discrete induced representations, with no topology. -/
def H3 : Prop :=
  ∀ (G : Type u) [Group G] (N : ℕ) (H : Subgroup G) (r : Fin N → G),
    0 < N → H.Normal → (∀ x y : H, x * y = y * x) →
    (∀ x : G, ∃! i, (r i)⁻¹ * x ∈ H) →
    let R (k : ℕ) (a : Fin k → Fin N × Fin N) : Set G :=
      Set.range fun z : Fin k → H × H =>
        (List.ofFn fun j =>
          let x := r (a j).1 * ((z j).1 : G)
          let y := r (a j).2 * ((z j).2 : G)
          x * y * x⁻¹ * y⁻¹).prod
    ∃ w : Fin N → ℝ, (∀ i, 0 ≤ w i) ∧
      (∀ k : Fin N,
        (∑ i, w i * ((((i.val : ℝ) + 1)^2)⁻¹)^k.val) =
        (∑ a : Fin k.val → Fin N × Fin N,
          if (1 : G) ∈ R k.val a then ((R k.val a).ncard : ℝ)⁻¹ else 0) /
            (N : ℝ) ^ (2 * k.val)) ∧
      ENNReal.ofReal (∑ i, w i * ((i.val : ℝ) + 1)) ≤
        stieltjesNorm (antiDiagonalIndicator (G := G))

/-- Estimate from the continuous characters, using only Fourier norms,
finite tensors and the same group word probabilities. -/
def H4 : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G), μ.IsHaarMeasure → μ.Regular →
    ∀ (N : ℕ) (H : Subgroup G) (r : Fin N → G),
    0 < N → H.Normal → (∀ x y : H, x * y = y * x) → IsOpen (H : Set G) →
    (∀ x : G, ∃! i, (r i)⁻¹ * x ∈ H) →
    let R (k : ℕ) (a : Fin k → Fin N × Fin N) : Set G :=
      Set.range fun z : Fin k → H × H =>
        (List.ofFn fun j =>
          let x := r (a j).1 * ((z j).1 : G)
          let y := r (a j).2 * ((z j).2 : G)
          x * y * x⁻¹ * y⁻¹).prod
    ∃ w : Fin N → ℝ, (∀ i, 0 ≤ w i) ∧
      (∀ k : Fin N,
        (∑ i, w i * ((((i.val : ℝ) + 1)^2)⁻¹)^k.val) =
        (∑ a : Fin k.val → Fin N × Fin N,
          if (1 : G) ∈ R k.val a then ((R k.val a).ncard : ℝ)⁻¹ else 0) /
            (N : ℝ) ^ (2 * k.val)) ∧
      ∀ ε : ℝ≥0, 0 < ε →
        ApproximateDiagonalBound μ (ENNReal.ofReal (∑ i, w i * ((i.val : ℝ)+1)) + ε)

lemma same_weights {N : ℕ} {w v : Fin N → ℝ}
    (h : ∀ k : Fin N, (∑ i, w i * ((((i.val : ℝ) + 1)^2)⁻¹)^k.val) =
      ∑ i, v i * ((((i.val : ℝ) + 1)^2)⁻¹)^k.val) : w = v := by
  have hi : Function.Injective (fun i : Fin N => (((i.val : ℝ) + 1)^2)⁻¹) := by
    intro i j he
    have hp : ((i.val : ℝ)+1)^2 = ((j.val : ℝ)+1)^2 := by
      simpa using congrArg (fun x : ℝ => x⁻¹) he
    have ha : (i.val : ℝ) + 1 = (j.val : ℝ) + 1 :=
      (sq_eq_sq₀ (by positivity) (by positivity)).mp hp
    apply Fin.ext
    exact_mod_cast add_right_cancel ha
  apply sub_eq_zero.mp
  apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hi
  intro k
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, h k, sub_self]

theorem main : H1.{u} → H2.{u} → H3.{u} → H4.{u} →
    type_of% @OMA.S_arxiv_2507_05243.main.{u} := by
  intro h₁ h₂ h₃ h₄ G _ _ _ _ _ _ _ μ hμ hreg
  refine le_antisymm ?_ (le_sInf fun C hC => h₁ G μ hμ hreg C hC)
  by_cases hfin : stieltjesNorm (antiDiagonalIndicator (G := G)) < ⊤
  · obtain ⟨N,H,r,hN,hn,hc,ho,hr⟩ := h₂ G hfin
    obtain ⟨w,_,hw,hwcost⟩ := h₃ G N H r hN hn hc hr
    obtain ⟨v,_,hv,hvcost⟩ := h₄ G μ hμ hreg N H r hN hn hc ho hr
    have heq : v = w := same_weights (fun k => (hv k).trans (hw k).symm)
    subst v
    refine le_trans ?_ hwcost
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    exact sInf_le (hvcost ε hε)
  · exact (not_lt.mp hfin).trans' le_top

end OMA.R_arxiv_2507_05243_R1

#print axioms OMA.R_arxiv_2507_05243_R1.main
