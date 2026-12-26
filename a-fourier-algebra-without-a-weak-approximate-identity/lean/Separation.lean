import OMAStatements.S_mo_492172

/-!
Author: GPT 6.3 Astra
Source: https://mathoverflow.net/questions/492172

# Separation of a Fourier coefficient from its multiples

The first result below transfers an infinite family of scalar cancellations
to a single separating functional on a nonunital normed algebra. Each test
from the dense subset sees only a finite set of group elements. The order
of summation for the value at the witness itself is kept separate.

The second result uses the upstream definitions for ordinary functions on
a locally compact group. The Peter--Weyl construction and the failure of
the approximation property are inputs supplied by the mathematical paper.
-/

open Finset MeasureTheory OMA.S_mo_492172
namespace FourierObstruction

universe u v w

private theorem weighted_zero {Γ : Type w} (p : ℕ → Γ → ℂ)
    (hp : ∀ s, HasSum (fun j => p j s) 0)
    (S : Finset Γ) (H : Γ → ℂ) :
    HasSum (fun j => ∑ s ∈ S, H s * p j s) 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (hasSum_zero (β := ℕ) (α := ℂ))
  | @insert s S hs ih =>
    simpa [hs] using ((hp s).mul_left (H s)).add ih

variable {E : Type v} [NonUnitalNormedCommRing E] [NormedSpace ℂ E]
    {Γ : Type w}

theorem separation (T : E →L[ℂ] ℂ) (v : ℕ → E) (f : E)
    (hv : HasSum v f) (hvalue : HasSum (fun j => T (v j)) 1)
    (p : ℕ → Γ → ℂ) (hp : ∀ s, HasSum (fun j => p j s) 0)
    (D : Set E) (hd : Dense D)
    (hterms : ∀ h ∈ D, ∃ (S : Finset Γ) (H : Γ → ℂ),
        ∀ j, T (v j * h) = ∑ s ∈ S, H s * p j s) :
    T f = 1 ∧ ∀ h, T (f * h) = 0 := by
  constructor
  · exact (hv.map T T.continuous).unique hvalue
  have hclosed : IsClosed {h : E | T (f * h) = 0} :=
    isClosed_eq (T.continuous.comp (continuous_const.mul continuous_id)) continuous_const
  have hsub : D ⊆ {h : E | T (f * h) = 0} := by
    intro h hh
    obtain ⟨S, H, hterm⟩ := hterms h hh
    have hsum : HasSum (fun j => T (v j * h)) 0 := by
      simp_rw [hterm]
      exact weighted_zero p hp S H
    exact ((hv.mul_right h).map T T.continuous).unique hsum
  exact fun h => closure_minimal hsub hclosed (hd h)

/-- The original universal claim, using the definitions in the source module. -/
def Universal : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G),
      μ.IsHaarMeasure → μ.Regular →
      ∀ (n : ℕ) (f : Fin n → G → ℂ), (∀ i, InFourierAlgebra μ (f i)) →
        ∀ ε : ℝ, 0 < ε → ∃ u : G → ℂ, InFourierAlgebra μ u ∧
          ∀ i, FourierNormLt μ (fun x ↦ u x * f i x - f i x) ε

/-- A concrete normed realization of the coefficients and block data as in
the paper suffices to refute the universal claim for a singleton family. -/
theorem refute_of_blocks {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    (hhaar : μ.IsHaarMeasure) (hreg : μ.Regular)
    (eval : E →ₗ[ℂ] (G → ℂ))
    (hmul : ∀ a b, eval (a * b) = eval a * eval b)
    (hrep : ∀ u, InFourierAlgebra μ u → ∃ b, eval b = u)
    (hbound : ∀ (b : E) (ξ η : Lp ℂ 2 μ), eval b = coefficient μ ξ η →
      ‖b‖ ≤ ‖ξ‖ * ‖η‖)
    (T : E →L[ℂ] ℂ) (hT : ‖T‖ ≤ 1)
    (v : ℕ → E) (f : E) (hf : InFourierAlgebra μ (eval f))
    (hv : HasSum v f) (hvalue : HasSum (fun j => T (v j)) 1)
    (p : ℕ → Γ → ℂ) (hp : ∀ s, HasSum (fun j => p j s) 0)
    (D : Set E) (hd : Dense D)
    (hterms : ∀ h ∈ D, ∃ (S : Finset Γ) (H : Γ → ℂ),
        ∀ j, T (v j * h) = ∑ s ∈ S, H s * p j s) :
    ¬ Universal.{u} := by
  intro hall
  obtain ⟨hf1, hzero⟩ := separation T v f hv hvalue p hp D hd hterms
  obtain ⟨u, hu, herr⟩ :=
    hall G μ hhaar hreg 1 (fun _ => eval f) (fun _ => hf) 1 one_pos
  obtain ⟨h, he⟩ := hrep u hu
  obtain ⟨ξ, η, heq, hlt⟩ := herr 0
  have hcoef : eval (f * h - f) = coefficient μ ξ η := by
    rw [map_sub, hmul, he, mul_comm (eval f)]
    exact heq
  have hlow : 1 ≤ ‖f * h - f‖ := by
    calc
      (1 : ℝ) = ‖T (f * h - f)‖ := by simp [hzero, hf1]
      _ ≤ ‖T‖ * ‖f * h - f‖ := T.le_opNorm _
      _ ≤ 1 * ‖f * h - f‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg _)
      _ = _ := one_mul _
  exact (not_lt.mpr (hlow.trans (hbound _ ξ η hcoef))) hlt

end FourierObstruction

#print axioms FourierObstruction.separation
#print axioms FourierObstruction.refute_of_blocks
