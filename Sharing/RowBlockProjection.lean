import Sharing.RowSplit
import Sharing.RowTensor

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Sharing

noncomputable section

variable {Ω ι κ : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
/-- A symmetric projection is the sum projection if it fixes all components and splits into them. -/
theorem eq_sumProjection_of_fix_split {Q : ι → Matrix Ω Ω ℝ} {J : Finset ι} {P : Matrix Ω Ω ℝ}
    {C : ℝ} (hP : Pᵀ = P) (hPP : P * P = P) (hfix : ∀ i ∈ J, P * Q i = Q i)
    (hsplit : SplitBound Q J P C) : P = sumProjection Q J := by
  obtain ⟨L, hL, hsum, _⟩ := hsplit
  have h1 : sumProjection Q J * P = P := by
    rw [← hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    calc
      _ = sumProjection Q J * (Q i * L i) := by rw [hL i hi]
      _ = L i := by rw [← mul_assoc, sumProjection_mul_term Q hi, hL i hi]
  have h1' : P * sumProjection Q J = P := by
    simpa [Matrix.transpose_mul, sumProjection_transpose, hP] using congrArg Matrix.transpose h1
  have h2 : P * sumProjection Q J = sumProjection Q J := by
    rw [← orthProj_eq_of_hermitian_idempotent hP hPP]
    apply orthProj_mul_eq_of_range_le
    rw [sumProjection, matrixRange_orthProj]
    refine iSup_le fun i => iSup_le fun hi => ?_
    exact range_le_of_orthProj_mul_eq (by
      rw [orthProj_eq_of_hermitian_idempotent hP hPP]
      exact hfix i hi)
  exact h1'.symm.trans h2

theorem sumProjection_blockMatrix (E : Finset κ)
    (Q : ι → Matrix (E → Ω) (E → Ω) ℝ) (J : Finset ι)
    (hQ : ∀ i ∈ J, Q i * Q i = Q i)
    (B : Matrix ({i : κ // i ∉ E} → Ω) ({i : κ // i ∉ E} → Ω) ℝ)
    (hB : Bᵀ = B) (hB' : B * B = B) :
    sumProjection (fun i => blockMatrix E (Q i) B) J = blockMatrix E (sumProjection Q J) B := by
  obtain ⟨C, L, hL, hsum, _⟩ := exists_splitBound_sumProjection Q J hQ
  refine (eq_sumProjection_of_fix_split ?_ ?_ ?_ ⟨fun i => blockMatrix E (L i) B, ?_, ?_, le_rfl⟩).symm
  · rw [blockMatrix_transpose, sumProjection_transpose, hB]
  · rw [blockMatrix_mul, sumProjection_idempotent, hB']
  · intro i hi
    rw [blockMatrix_mul, sumProjection_mul_term Q hi, hB']
  · intro i hi
    rw [blockMatrix_mul, hL i hi, hB']
  · rw [← blockMatrix_sum_left, hsum]

theorem sumProjection_commutes (Q : ι → Matrix Ω Ω ℝ) (J : Finset ι)
    (hQ : ∀ i ∈ J, Q i * Q i = Q i) (B : Matrix Ω Ω ℝ) (hB : Bᵀ = B)
    (hComm : ∀ i ∈ J, Q i * B = B * Q i) :
    sumProjection Q J * B = B * sumProjection Q J := by
  obtain ⟨C, L, hL, hsum, _⟩ := exists_splitBound_sumProjection Q J hQ
  let P := sumProjection Q J
  have h : P * (B * P) = B * P := by
    have hp : (∑ i ∈ J, L i) = P := hsum
    calc
      _ = ∑ i ∈ J, P * (B * L i) := by rw [← Finset.mul_sum, ← Finset.mul_sum, hp]
      _ = ∑ i ∈ J, B * L i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        calc
          _ = P * (B * (Q i * L i)) := by rw [hL i hi]
          _ = (P * Q i) * (B * L i) := by rw [← mul_assoc B (Q i), ← hComm i hi, mul_assoc, mul_assoc]
          _ = B * L i := by rw [sumProjection_mul_term Q hi, ← mul_assoc, hComm i hi, mul_assoc, hL i hi]
      _ = B * P := by rw [← Finset.mul_sum, hp]
  have hP : Pᵀ = P := sumProjection_transpose Q J
  have h' : P * (B * P) = P * B := by
    simpa only [Matrix.transpose_mul, hP, hB, mul_assoc] using congrArg Matrix.transpose h
  exact h'.symm.trans h

theorem sumProjection_mul_commuting (Q : ι → Matrix Ω Ω ℝ) (J : Finset ι)
    (hQ : ∀ i ∈ J, Q i * Q i = Q i) (B : Matrix Ω Ω ℝ) (hB : Bᵀ = B)
    (hB' : B * B = B) (hComm : ∀ i ∈ J, Q i * B = B * Q i) :
    sumProjection (fun i => Q i * B) J = sumProjection Q J * B := by
  let P := sumProjection Q J
  have hP : P * P = P := sumProjection_idempotent Q J
  have hP' : Pᵀ = P := sumProjection_transpose Q J
  have hcomm := sumProjection_commutes Q J hQ B hB hComm
  change P * B = B * P at hcomm
  obtain ⟨C, L, hL, hsum, _⟩ := exists_splitBound_sumProjection Q J hQ
  refine (eq_sumProjection_of_fix_split ?_ ?_ ?_ ⟨fun i => B * L i, ?_, ?_, le_rfl⟩).symm
  · rw [Matrix.transpose_mul, hB, hP', ← hcomm]
  · rw [mul_assoc, ← mul_assoc B P B, ← hcomm, mul_assoc P B B, hB', ← mul_assoc, hP]
  · intro i hi
    rw [← mul_assoc (P * B), mul_assoc P B, ← hComm i hi, ← mul_assoc,
      sumProjection_mul_term Q hi, mul_assoc, hB']
  · intro i hi
    rw [mul_assoc, ← mul_assoc B, hB', ← mul_assoc (Q i), hComm i hi, mul_assoc, hL i hi]
  · rw [← Finset.mul_sum, hsum, ← hcomm]

end

end Sharing
