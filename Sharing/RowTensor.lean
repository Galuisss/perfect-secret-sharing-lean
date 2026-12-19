import Sharing.RowMatrix
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Logic.Equiv.Prod
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators Matrix Matrix.Norms.L2Operator Kronecker

namespace Sharing

noncomputable section

variable {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

private theorem norm_matrix_reindex_le (e : a ≃ b) (A : Matrix a a ℝ) :
    ‖Matrix.reindex e e A‖ ≤ ‖A‖ := by
  rw [Matrix.cstar_norm_def]
  refine (Matrix.toEuclideanCLM (n := b) (𝕜 := ℝ) _).opNorm_le_bound (norm_nonneg _) fun v => ?_
  let u : EuclideanSpace ℝ a := WithLp.toLp 2 (fun i => v.ofLp (e i))
  have huv : ‖u‖ = ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.real_norm_sq_eq, u]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  have hmul : ∀ i, ((Matrix.reindex e e A) *ᵥ v.ofLp) (e i) = (A *ᵥ u.ofLp) i := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    exact Fintype.sum_equiv e.symm _ _ fun j => by simp [Matrix.reindex_apply, Matrix.submatrix, u]
  have hnorm : ‖(Matrix.toEuclideanCLM (n := b) (𝕜 := ℝ) (Matrix.reindex e e A)) v‖ =
      ‖(Matrix.toEuclideanCLM (n := a) (𝕜 := ℝ) A) u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.real_norm_sq_eq, Matrix.ofLp_toEuclideanCLM]
    exact Fintype.sum_equiv e.symm _ _ fun j => by simpa using congrArg (· ^ 2) (hmul (e.symm j))
  rw [hnorm, ← huv, Matrix.cstar_norm_def]
  exact ContinuousLinearMap.le_opNorm _ _

theorem norm_matrix_reindex (e : a ≃ b) (A : Matrix a a ℝ) :
    ‖Matrix.reindex e e A‖ = ‖A‖ := by
  refine le_antisymm (norm_matrix_reindex_le e A) ?_
  have he : Matrix.reindex e.symm e.symm (Matrix.reindex e e A) = A := by
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix]
  have h := norm_matrix_reindex_le e.symm (Matrix.reindex e e A)
  rw [he] at h
  exact h

theorem norm_kronecker_one_le (A : Matrix a a ℝ) :
    ‖A ⊗ₖ (1 : Matrix b b ℝ)‖ ≤ ‖A‖ := by
  rw [Matrix.cstar_norm_def]
  refine (Matrix.toEuclideanCLM (n := a × b) (𝕜 := ℝ) _).opNorm_le_bound
    (norm_nonneg _) fun v => ?_
  let u (j : b) : EuclideanSpace ℝ a := WithLp.toLp 2 (fun i => v.ofLp (i, j))
  have hmul (i : a) (j : b) : ((A ⊗ₖ (1 : Matrix b b ℝ)) *ᵥ v.ofLp) (i, j) =
      (A *ᵥ (u j).ofLp) i := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.one_apply, u, ite_mul, mul_ite]
  have hnorm (v : EuclideanSpace ℝ (a × b)) :
      ‖v‖ ^ 2 = ∑ j : b, ∑ i : a, v.ofLp (i, j) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, hnorm, hnorm]
  simp only [Matrix.ofLp_toEuclideanCLM, hmul, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    (Matrix.l2_opNorm_mulVec A (u j))
  rw [← Finset.mul_sum]
  change ‖WithLp.toLp 2 (A *ᵥ (u j).ofLp)‖ ^ 2 ≤ _ at h
  simpa only [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.equiv, WithLp.ofLp_toLp,
    mul_pow, u] using h

theorem norm_one_kronecker_le (B : Matrix b b ℝ) :
    ‖(1 : Matrix a a ℝ) ⊗ₖ B‖ ≤ ‖B‖ := by
  have h : Matrix.reindex (Equiv.prodComm b a) (Equiv.prodComm b a)
      (B ⊗ₖ (1 : Matrix a a ℝ)) = (1 : Matrix a a ℝ) ⊗ₖ B := by
    ext i j
    exact mul_comm _ _
  rw [← h, norm_matrix_reindex]
  exact norm_kronecker_one_le B

theorem norm_kronecker_le (A : Matrix a a ℝ) (B : Matrix b b ℝ) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  have h : (A ⊗ₖ (1 : Matrix b b ℝ)) * ((1 : Matrix a a ℝ) ⊗ₖ B) = A ⊗ₖ B := by
    rw [← Matrix.mul_kronecker_mul, mul_one, one_mul]
  rw [← h]
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul
    (norm_kronecker_one_le A) (norm_one_kronecker_le B) (norm_nonneg _) (norm_nonneg _))

variable {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [Fintype Ω] [DecidableEq Ω]

/-- Separate a word into its coordinates in E and in the complement. -/
def splitWord (E : Finset κ) : (κ → Ω) ≃ (E → Ω) × ({i : κ // i ∉ E} → Ω) :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ E) (fun _ => Ω)

/-- A pair of matrices acting on disjoint sets of coordinates. -/
def blockMatrix (E : Finset κ) (A : Matrix (E → Ω) (E → Ω) ℝ)
    (B : Matrix ({i : κ // i ∉ E} → Ω) ({i : κ // i ∉ E} → Ω) ℝ) :
    Matrix (κ → Ω) (κ → Ω) ℝ :=
  Matrix.reindex (splitWord E).symm (splitWord E).symm (A ⊗ₖ B)

omit [Fintype κ] [Fintype Ω] [DecidableEq Ω] in
theorem blockMatrix_apply (E : Finset κ) (A : Matrix (E → Ω) (E → Ω) ℝ)
    (B : Matrix ({i : κ // i ∉ E} → Ω) ({i : κ // i ∉ E} → Ω) ℝ) (z y : κ → Ω) :
    blockMatrix E A B z y = A (fun j => z j) (fun j => y j) * B (fun j => z j) (fun j => y j) :=
  rfl

theorem blockMatrix_mul (E : Finset κ) (A A' : Matrix (E → Ω) (E → Ω) ℝ)
    (B B' : Matrix ({i : κ // i ∉ E} → Ω) ({i : κ // i ∉ E} → Ω) ℝ) :
    blockMatrix E A B * blockMatrix E A' B' = blockMatrix E (A * A') (B * B') := by
  unfold blockMatrix
  rw [Matrix.mul_kronecker_mul]
  exact ((Matrix.reindexAlgEquiv ℝ ℝ (splitWord E).symm).map_mul _ _).symm

theorem blockMatrix_norm_le (E : Finset κ) (A : Matrix (E → Ω) (E → Ω) ℝ)
    (B : Matrix ({i : κ // i ∉ E} → Ω) ({i : κ // i ∉ E} → Ω) ℝ) :
    ‖blockMatrix E A B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [blockMatrix, norm_matrix_reindex]
  exact norm_kronecker_le A B

omit [Fintype Ω] [DecidableEq Ω] in
theorem blockMatrix_tensorFamily (E : Finset κ) (A : κ → Matrix Ω Ω ℝ) :
    blockMatrix E (tensorFamily (fun j : E => A j)) (tensorFamily (fun j : {i : κ // i ∉ E} => A j)) =
      tensorFamily A := by
  ext z y
  rw [blockMatrix_apply]
  unfold tensorFamily
  convert Fintype.prod_subtype_mul_prod_subtype (fun j : κ => j ∈ E) (fun j => A j (z j) (y j))
    using 1
  congr
  exact Subsingleton.elim _ _

omit [DecidableEq κ] [Fintype Ω] [DecidableEq Ω] in
theorem tensorFamily_reindex {σ : Type*} [Fintype σ] (e : κ ≃ σ)
    (A : κ → Matrix Ω Ω ℝ) :
    Matrix.reindex (Equiv.piCongrLeft (fun _ : σ => Ω) e)
      (Equiv.piCongrLeft (fun _ : σ => Ω) e) (tensorFamily A) =
      tensorFamily (fun j : σ => A (e.symm j)) := by
  ext z y
  exact Fintype.prod_equiv e _ _ fun j => by simp [Equiv.piCongrLeft_symm_apply]

theorem tensorFamily_norm_le_fin (m : ℕ) (A : Fin m → Matrix Ω Ω ℝ) :
    ‖tensorFamily A‖ ≤ ∏ j, ‖A j‖ := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have he : tensorFamily A = (1 : Matrix (Fin 0 → Ω) (Fin 0 → Ω) ℝ) := by
      ext z y
      have h : z = y := Subsingleton.elim _ _
      simp [tensorFamily, Matrix.one_apply, h]
    rw [he]
    let : Nonempty (Fin 0 → Ω) := ⟨Fin.elim0⟩
    exact norm_one.le
  | succ m ih =>
    let e := Fin.consEquiv (fun _ : Fin (m+1) => Ω)
    have he : tensorFamily A = Matrix.reindex e e
        (A 0 ⊗ₖ tensorFamily (fun j : Fin m => A j.succ)) := by
      ext z y
      simp [tensorFamily, Matrix.reindex_apply, Matrix.submatrix, e, Fin.prod_univ_succ, Fin.tail]
    rw [he, norm_matrix_reindex, Fin.prod_univ_succ]
    exact (norm_kronecker_le _ _).trans (mul_le_mul_of_nonneg_left (ih _) (norm_nonneg _))

theorem tensorFamily_norm_le (A : κ → Matrix Ω Ω ℝ) :
    ‖tensorFamily A‖ ≤ ∏ j, ‖A j‖ := by
  let e := Fintype.equivFin κ
  have h := tensorFamily_norm_le_fin (Fintype.card κ) (fun j => A (e.symm j))
  rw [← tensorFamily_reindex e, norm_matrix_reindex] at h
  exact h.trans_eq (Fintype.prod_equiv e.symm _ _ fun _ => rfl)

omit [Fintype κ] [Fintype Ω] [DecidableEq Ω] in
theorem blockMatrix_add_left (E : Finset κ) (A A' : Matrix (E → Ω) (E → Ω) ℝ)
    (B : Matrix ({i : κ // i ∉ E} → Ω) ({i : κ // i ∉ E} → Ω) ℝ) :
    blockMatrix E (A + A') B = blockMatrix E A B + blockMatrix E A' B := by
  ext z y
  simp only [blockMatrix_apply, Matrix.add_apply, add_mul]

omit [Fintype κ] [Fintype Ω] [DecidableEq Ω] in
theorem blockMatrix_sum_left {τ : Type*} (S : Finset τ) (E : Finset κ)
    (A : τ → Matrix (E → Ω) (E → Ω) ℝ)
    (B : Matrix ({i : κ // i ∉ E} → Ω) ({i : κ // i ∉ E} → Ω) ℝ) :
    blockMatrix E (∑ i ∈ S, A i) B = ∑ i ∈ S, blockMatrix E (A i) B := by
  ext z y
  simp only [blockMatrix_apply, Matrix.sum_apply, Finset.sum_mul]

omit [Fintype κ] [Fintype Ω] [DecidableEq Ω] in
theorem blockMatrix_transpose (E : Finset κ) (A : Matrix (E → Ω) (E → Ω) ℝ)
    (B : Matrix ({i : κ // i ∉ E} → Ω) ({i : κ // i ∉ E} → Ω) ℝ) :
    (blockMatrix E A B)ᵀ = blockMatrix E Aᵀ Bᵀ := rfl

theorem blockMatrix_pow (E : Finset κ) (A : Matrix (E → Ω) (E → Ω) ℝ)
    (B : Matrix ({i : κ // i ∉ E} → Ω) ({i : κ // i ∉ E} → Ω) ℝ) (n : ℕ) :
    (blockMatrix E A B) ^ n = blockMatrix E (A ^ n) (B ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero, blockMatrix, Matrix.one_kronecker_one]
    exact ((Matrix.reindexAlgEquiv ℝ ℝ (splitWord (Ω := Ω) E).symm).map_one).symm
  | succ n ih => simp only [pow_succ, ih, blockMatrix_mul]

end

end Sharing
