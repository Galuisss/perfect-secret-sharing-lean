import Sharing.RowProjection
import Mathlib.Analysis.Real.Sqrt

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Sharing

noncomputable section

variable {Ω Υ ι κ : Type*} [Fintype Ω] [Fintype κ] [Fintype ι] [DecidableEq ι]
  [DecidableEq Ω] [DecidableEq κ] [DecidableEq Υ]

/-- Convert between function-value coordinates and coordinates scaled by s. -/
def scaleMatrix (s : Ω → ℝ) (A : Matrix Ω Ω ℝ) : Matrix Ω Ω ℝ :=
  fun z y => s z * A z y / s y

omit [DecidableEq Ω] in
theorem scaleMatrix_mul {s : Ω → ℝ} (hs : ∀ z, s z ≠ 0) (A B : Matrix Ω Ω ℝ) :
    scaleMatrix s (A * B) = scaleMatrix s A * scaleMatrix s B := by
  ext z y
  simp only [scaleMatrix, Matrix.mul_apply, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  field_simp [hs k, hs y]

omit [Fintype Ω] [DecidableEq Ω] in
@[simp] theorem scaleMatrix_inv_apply {s : Ω → ℝ} (hs : ∀ z, s z ≠ 0) (A : Matrix Ω Ω ℝ) :
    scaleMatrix (fun z => (s z)⁻¹) (scaleMatrix s A) = A := by
  ext z y
  simp only [scaleMatrix]
  field_simp [hs z, hs y]

omit [Fintype Ω] [DecidableEq Ω] in
theorem scaleMatrix_injective {s : Ω → ℝ} (hs : ∀ z, s z ≠ 0) :
    Function.Injective (scaleMatrix s) := by
  intro A B h
  have := congrArg (scaleMatrix fun z => (s z)⁻¹) h
  simpa only [scaleMatrix_inv_apply hs] using this

omit [DecidableEq Ω] in
theorem scaleMatrix_unit {s : Ω → ℝ} (hs : ∀ z, s z ≠ 0) (A : Matrix Ω Ω ℝ) :
    scaleMatrix s A *ᵥ s = fun z => s z * (A *ᵥ 1) z := by
  ext z
  simp only [Matrix.mulVec, dotProduct, scaleMatrix, Pi.one_apply, mul_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  field_simp [hs y]

omit [DecidableEq Ω] in
theorem scaleMatrix_conditionalMatrix_symm {w : Ω → ℝ} (hw : ∀ x, 0 < w x) (U : Ω → Υ) :
    (scaleMatrix (fun x => Real.sqrt (w x)) (conditionalMatrix w U))ᵀ =
      scaleMatrix (fun x => Real.sqrt (w x)) (conditionalMatrix w U) := by
  ext z y
  change Real.sqrt (w y) * conditionalMatrix w U y z / Real.sqrt (w z) =
    Real.sqrt (w z) * conditionalMatrix w U z y / Real.sqrt (w y)
  rw [div_eq_div_iff (Real.sqrt_pos.2 (hw z)).ne' (Real.sqrt_pos.2 (hw y)).ne']
  rw [mul_right_comm, mul_right_comm (Real.sqrt (w z)),
    ← pow_two, ← pow_two, Real.sq_sqrt (hw y).le, Real.sq_sqrt (hw z).le]
  exact (conditionalMatrix_balance w U z y).symm

omit [Fintype Ω] [DecidableEq Ω] [DecidableEq κ] in
theorem scaleMatrix_tensorFamily (s : Ω → ℝ) (A : κ → Matrix Ω Ω ℝ) :
    scaleMatrix (fun z => ∏ j, s (z j)) (tensorFamily A) =
      tensorFamily (fun j => scaleMatrix s (A j)) := by
  ext z y
  simp only [tensorFamily, scaleMatrix, Finset.prod_div_distrib, Finset.prod_mul_distrib]

/-- The product of the one-coordinate square-root weights. -/
def wordRootWeight (w : Ω → ℝ) (m : ℕ) (z : Fin m → Ω) : ℝ :=
  ∏ j, Real.sqrt (w (z j))

omit [Fintype Ω] [DecidableEq Ω] in
theorem wordRootWeight_pos {w : Ω → ℝ} (hw : ∀ x, 0 < w x) (m : ℕ)
    (z : Fin m → Ω) : 0 < wordRootWeight w m z :=
  Finset.prod_pos fun _ _ => Real.sqrt_pos.2 (hw _)

/-- Orthogonal projection onto the sum of the observation spaces, in function-value coordinates. -/
def observationProjection (w : Ω → ℝ) (U : ι → Ω → Υ) (m : ℕ) :
    Matrix (Fin m → Ω) (Fin m → Ω) ℝ :=
  scaleMatrix (fun z => (wordRootWeight w m z)⁻¹)
    (sumProjection (fun i => scaleMatrix (wordRootWeight w m)
      (tensorMatrix m (conditionalMatrix w (U i)))) Finset.univ)

omit [DecidableEq ι] in
theorem observationProjection_idempotent {w : Ω → ℝ} (hw : ∀ x, 0 < w x) (U : ι → Ω → Υ) (m : ℕ) :
    observationProjection w U m * observationProjection w U m = observationProjection w U m := by
  rw [observationProjection, ← scaleMatrix_mul (fun z => inv_ne_zero (wordRootWeight_pos hw m z).ne'),
    sumProjection_idempotent]

omit [DecidableEq ι] in
theorem observationProjection_fix {w : Ω → ℝ} (hw : ∀ x, 0 < w x) (U : ι → Ω → Υ)
    (m : ℕ) (i : ι) : observationProjection w U m * tensorMatrix m (conditionalMatrix w (U i)) =
      tensorMatrix m (conditionalMatrix w (U i)) := by
  have hs : ∀ z, wordRootWeight w m z ≠ 0 := fun z => (wordRootWeight_pos hw m z).ne'
  unfold observationProjection
  conv_lhs => arg 2; rw [← scaleMatrix_inv_apply hs (tensorMatrix m (conditionalMatrix w (U i)))]
  rw [← scaleMatrix_mul (fun z => inv_ne_zero (hs z)), sumProjection_mul_term,
    scaleMatrix_inv_apply hs]
  exact Finset.mem_univ i

omit [DecidableEq ι] in
theorem observationProjection_preserve {w : Ω → ℝ} (hw : ∀ x, 0 < w x) (U : ι → Ω → Υ)
    (m : ℕ) (i : ι) : tensorMatrix m (conditionalMatrix w (U i)) * observationProjection w U m =
      tensorMatrix m (conditionalMatrix w (U i)) := by
  have hs : ∀ z, wordRootWeight w m z ≠ 0 := fun z => (wordRootWeight_pos hw m z).ne'
  unfold observationProjection
  conv_lhs => arg 1; rw [← scaleMatrix_inv_apply hs (tensorMatrix m (conditionalMatrix w (U i)))]
  let A (j : ι) := scaleMatrix (wordRootWeight w m) (tensorMatrix m (conditionalMatrix w (U j)))
  have hsymm : (A i)ᵀ = A i := by
    have he : A i = tensorFamily (fun _ : Fin m =>
        scaleMatrix (fun x => Real.sqrt (w x)) (conditionalMatrix w (U i))) :=
      scaleMatrix_tensorFamily (κ := Fin m) (fun x => Real.sqrt (w x)) (fun _ => conditionalMatrix w (U i))
    rw [he, tensorFamily_transpose]
    simp only [scaleMatrix_conditionalMatrix_symm hw]
  have hfix := term_mul_sumProjection A (Finset.mem_univ i) hsymm
  rw [← scaleMatrix_mul (fun z => inv_ne_zero (hs z))]
  change scaleMatrix (fun z => (wordRootWeight w m z)⁻¹) (A i * sumProjection A _) = _
  rw [hfix]
  exact scaleMatrix_inv_apply hs _

omit [DecidableEq Ω] in
theorem tensorMatrix_conditionalMatrix_unit {w : Ω → ℝ} (hw : ∀ x, 0 < w x)
    (U : Ω → Υ) (m : ℕ) : tensorMatrix m (conditionalMatrix w U) *ᵥ 1 = 1 := by
  ext z
  simp [Matrix.mulVec, dotProduct, tensorMatrix_eq_tensorFamily,
    tensorFamily_rowSum, conditionalMatrix_sum hw]

omit [DecidableEq ι] in
theorem observationProjection_unit [Nonempty ι] {w : Ω → ℝ} (hw : ∀ x, 0 < w x)
    (U : ι → Ω → Υ) (m : ℕ) : observationProjection w U m *ᵥ 1 = 1 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  conv_lhs => arg 2; rw [← tensorMatrix_conditionalMatrix_unit hw (U i) m]
  rw [Matrix.mulVec_mulVec, observationProjection_fix hw, tensorMatrix_conditionalMatrix_unit hw]

end

end Sharing
