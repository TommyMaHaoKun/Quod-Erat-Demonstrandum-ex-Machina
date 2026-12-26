import Mathlib

/-!
# Sensitivity bounds in A power saving for binary linear forms

Author: GPT 6.3 Astra

The first result is the continuous scale inequality (A21).
The second bounds the sum of squared degrees on one side of a finite graph.
The hypotheses are the support counts in Section 6.1.
-/

open Finset

namespace BinaryForm

/-- A uniform estimate for the large-coordinate sensitivities at a smaller scale. -/
theorem sensitivity {H D M : ℝ} (hH : 0 < H) (hHD : H ≤ D)
    (hD : 1 ≤ D) (hDM : D ≤ M) :
    (1 + H^2 / M) * min (H^2) (1 + D^2 / H^2) ≤ 4 * D := by
  have hD0 : 0 < D := hH.trans_le hHD
  have hM : 0 < M := hD0.trans_le hDM
  have hH2 : 0 < H^2 := by positivity
  have hM2 : D^2 / M ≤ D := by
    rw [div_le_iff₀ hM]
    nlinarith
  have hH2M : H^2 / M ≤ D := by
    exact (div_le_div_of_nonneg_right (by nlinarith : H^2 ≤ D^2) hM.le).trans hM2
  have hpos : 0 ≤ 1 + H^2 / M := by positivity
  by_cases hs : H^2 ≤ D
  · have hratio : H^2 / M ≤ 1 := (div_le_one hM).mpr (hs.trans hDM)
    calc
      _ ≤ (1 + H^2 / M) * H^2 :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hpos
      _ ≤ 2 * D := mul_le_mul (by linarith) hs hH2.le (by norm_num)
      _ ≤ _ := by linarith
  · have hratio : D^2 / H^2 ≤ D := by
      rw [div_le_iff₀ hH2]
      nlinarith
    calc
      _ ≤ (1 + H^2 / M) * (1 + D^2 / H^2) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hpos
      _ = 1 + H^2 / M + D^2 / H^2 + D^2 / M := by field_simp; ring
      _ ≤ _ := by linarith

/-- The interval count and degree bounds imply a bound for the sum of squares.
The vertex set can be the set of large coordinates having at least one
possible partner at dyadic scale H. -/
theorem squaredDegrees {ι κ : Type*} (vertices : Finset ι) (neighbors : ι → Finset κ)
    {H D M C : ℝ} (hH : 0 < H) (hHD : H ≤ D) (hD : 1 ≤ D) (hDM : D ≤ M)
    (hC : 0 ≤ C)
    (hcount : (vertices.card : ℝ) ≤ C * (1 + H^2 / M))
    (hsmall : ∀ i ∈ vertices, ((neighbors i).card : ℝ) ≤ C * H)
    (hcell : ∀ i ∈ vertices, ((neighbors i).card : ℝ) ≤ C * (1 + D / H)) :
    ∑ i ∈ vertices, ((neighbors i).card : ℝ)^2 ≤ 8 * C^3 * D := by
  have hD0 : 0 < D := hH.trans_le hHD
  have hM : 0 < M := hD0.trans_le hDM
  let d := min (H^2) (1 + D^2 / H^2)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hs (i : ι) (hi : i ∈ vertices) :
      ((neighbors i).card : ℝ)^2 ≤ 2 * C^2 * d := by
    have h₁ := pow_le_pow_left₀ (by positivity) (hsmall i hi) 2
    have h₂ := pow_le_pow_left₀ (by positivity) (hcell i hi) 2
    dsimp [d]
    rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 2 * C^2)]
    apply le_min
    · apply h₁.trans
      nlinarith [sq_nonneg (C * H)]
    · apply h₂.trans
      rw [mul_pow, ← div_pow]
      have hx : (1 + D / H)^2 ≤ 2 * (1 + (D / H)^2) := by
        nlinarith [sq_nonneg (1 - D / H)]
      calc
        _ ≤ C^2 * (2 * (1 + (D/H)^2)) := by gcongr
        _ = _ := by ring
  calc
    _ ≤ ∑ _i ∈ vertices, 2 * C^2 * d := sum_le_sum hs
    _ = vertices.card * (2 * C^2 * d) := by simp
    _ ≤ C * (1 + H^2 / M) * (2 * C^2 * d) := by gcongr
    _ = 2 * C^3 * ((1 + H^2 / M) * d) := by ring
    _ ≤ 2 * C^3 * (4 * D) :=
      mul_le_mul_of_nonneg_left (sensitivity hH hHD hD hDM) (by positivity)
    _ = _ := by ring

end BinaryForm
