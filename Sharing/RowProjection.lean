import Sharing.RowMatrix
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Sharing

noncomputable section

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]

local notation "CLM" => Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℝ)

/-- Range of a matrix acting on Euclidean space. -/
def matrixRange (A : Matrix Ω Ω ℝ) : Submodule ℝ (EuclideanSpace ℝ Ω) :=
  LinearMap.range ((CLM) A).toLinearMap

/-- The self-adjoint projection matrix onto a finite-dimensional subspace. -/
def orthProj (V : Submodule ℝ (EuclideanSpace ℝ Ω)) : Matrix Ω Ω ℝ :=
  (CLM).symm V.starProjection

@[simp] theorem toEuclideanCLM_orthProj (V : Submodule ℝ (EuclideanSpace ℝ Ω)) :
    CLM (orthProj V) = V.starProjection :=
  StarAlgEquiv.apply_symm_apply (CLM) _

@[simp] theorem matrixRange_orthProj (V : Submodule ℝ (EuclideanSpace ℝ Ω)) :
    matrixRange (orthProj V) = V := by
  rw [matrixRange, toEuclideanCLM_orthProj, V.range_starProjection]

theorem orthProj_norm_le (V : Submodule ℝ (EuclideanSpace ℝ Ω)) :
    ‖orthProj V‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def, toEuclideanCLM_orthProj]
  exact V.starProjection_norm_le

theorem orthProj_mul_eq_of_range_le {V : Submodule ℝ (EuclideanSpace ℝ Ω)}
    {A : Matrix Ω Ω ℝ} (h : matrixRange A ≤ V) : orthProj V * A = A := by
  apply (CLM).injective
  rw [map_mul]
  change (CLM) (orthProj V) * (CLM) A = (CLM) A
  rw [toEuclideanCLM_orthProj]
  ext1 x
  exact Submodule.starProjection_eq_self_iff.mpr (h ⟨x, rfl⟩)

theorem range_le_of_orthProj_mul_eq {V : Submodule ℝ (EuclideanSpace ℝ Ω)}
    {A : Matrix Ω Ω ℝ} (h : orthProj V * A = A) : matrixRange A ≤ V := by
  rintro v ⟨x, rfl⟩
  have h' := DFunLike.congr_fun (congrArg CLM h) x
  simp only [map_mul, toEuclideanCLM_orthProj, mul_apply_eq_comp] at h'
  exact Submodule.starProjection_eq_self_iff.mp h'

@[simp] theorem orthProj_transpose (V : Submodule ℝ (EuclideanSpace ℝ Ω)) :
    (orthProj V)ᵀ = orthProj V := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  apply (CLM).injective
  change (CLM) (star (orthProj V)) = (CLM) (orthProj V)
  rw [map_star, toEuclideanCLM_orthProj, ContinuousLinearMap.star_eq_adjoint]
  exact ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr V.inner_starProjection_left_eq_right).symm

theorem orthProj_mul_self (V : Submodule ℝ (EuclideanSpace ℝ Ω)) :
    orthProj V * orthProj V = orthProj V :=
  orthProj_mul_eq_of_range_le (by simp)

theorem orthProj_mul_orthProj_of_le {V W : Submodule ℝ (EuclideanSpace ℝ Ω)} (h : V ≤ W) :
    orthProj W * orthProj V = orthProj V :=
  orthProj_mul_eq_of_range_le (by simpa using h)

theorem orthProj_mul_orthProj_of_le' {V W : Submodule ℝ (EuclideanSpace ℝ Ω)} (h : V ≤ W) :
    orthProj V * orthProj W = orthProj V := by
  simpa [Matrix.transpose_mul] using congrArg Matrix.transpose (orthProj_mul_orthProj_of_le h)

theorem orthProj_eq_of_hermitian_idempotent {A : Matrix Ω Ω ℝ}
    (hA : Aᵀ = A) (hA' : A * A = A) : orthProj (matrixRange A) = A := by
  let L : EuclideanSpace ℝ Ω →L[ℝ] EuclideanSpace ℝ Ω := CLM A
  have hid : ∀ v, L (L v) = L v := by
    intro v
    simpa [L, map_mul, mul_apply_eq_comp] using
      DFunLike.congr_fun (congrArg CLM hA') v
  have hfix : orthProj (matrixRange A) * A = A := orthProj_mul_eq_of_range_le le_rfl
  have hfix' : A * orthProj (matrixRange A) = A := by
    simpa [Matrix.transpose_mul, hA] using congrArg Matrix.transpose hfix
  apply (CLM).injective
  change (CLM) (orthProj (matrixRange A)) = L
  rw [toEuclideanCLM_orthProj]
  ext v
  have hv : (matrixRange A).starProjection v ∈ matrixRange A := by
    rw [Submodule.starProjection_apply]
    exact Submodule.coe_mem _
  obtain ⟨x, hx⟩ := hv
  have hx' : L x = (matrixRange A).starProjection v := hx
  have h1 : L ((matrixRange A).starProjection v) = L v := by
    simpa [L, map_mul, toEuclideanCLM_orthProj, mul_apply_eq_comp] using
      DFunLike.congr_fun (congrArg CLM hfix') v
  rw [← h1, ← hx', hid]

theorem orthProj_bot : orthProj (⊥ : Submodule ℝ (EuclideanSpace ℝ Ω)) = 0 := by
  apply (CLM).injective
  change (CLM) (orthProj (⊥ : Submodule ℝ (EuclideanSpace ℝ Ω))) = (CLM) 0
  rw [toEuclideanCLM_orthProj, map_zero, Submodule.starProjection_bot]

/-- Orthogonal projection onto the sum of the ranges indexed by a finite set. -/
def sumProjection (A : ι → Matrix Ω Ω ℝ) (J : Finset ι) : Matrix Ω Ω ℝ :=
  orthProj (⨆ i ∈ J, matrixRange (A i))

theorem sumProjection_empty (A : ι → Matrix Ω Ω ℝ) : sumProjection A ∅ = 0 := by
  simp [sumProjection, orthProj_bot]

theorem sumProjection_transpose (A : ι → Matrix Ω Ω ℝ) (J : Finset ι) :
    (sumProjection A J)ᵀ = sumProjection A J := orthProj_transpose _

theorem sumProjection_idempotent (A : ι → Matrix Ω Ω ℝ) (J : Finset ι) :
    sumProjection A J * sumProjection A J = sumProjection A J := orthProj_mul_self _

theorem sumProjection_norm_le (A : ι → Matrix Ω Ω ℝ) (J : Finset ι) :
    ‖sumProjection A J‖ ≤ 1 := orthProj_norm_le _

theorem sumProjection_mul_term (A : ι → Matrix Ω Ω ℝ) {i : ι} {J : Finset ι} (hi : i ∈ J) :
    sumProjection A J * A i = A i :=
  orthProj_mul_eq_of_range_le <| le_iSup_of_le i <| le_iSup_of_le hi le_rfl

theorem term_mul_sumProjection (A : ι → Matrix Ω Ω ℝ) {i : ι} {J : Finset ι} (hi : i ∈ J)
    (hA : (A i)ᵀ = A i) : A i * sumProjection A J = A i := by
  simpa [Matrix.transpose_mul, sumProjection_transpose, hA] using
    congrArg Matrix.transpose (sumProjection_mul_term A hi)

theorem sumProjection_mul_of_subset (A : ι → Matrix Ω Ω ℝ) {J S : Finset ι}
    (h : S ⊆ J) : sumProjection A J * sumProjection A S = sumProjection A S :=
  orthProj_mul_orthProj_of_le <| iSup_mono fun _ => iSup_mono' fun hi => ⟨h hi, le_rfl⟩

theorem sumProjection_mul_of_subset' (A : ι → Matrix Ω Ω ℝ) {J S : Finset ι}
    (h : S ⊆ J) : sumProjection A S * sumProjection A J = sumProjection A S :=
  orthProj_mul_orthProj_of_le' <| iSup_mono fun _ => iSup_mono' fun hi => ⟨h hi, le_rfl⟩

end

end Sharing
