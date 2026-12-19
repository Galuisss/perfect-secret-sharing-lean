import Sharing.RowCompressed

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Sharing

noncomputable section

variable {Ω ι κ σ : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]

theorem matrix_power_of_idempotent {M : Type*} [Monoid M] {R : M} (hR : R * R = R)
    {L : ℕ} (hL : 0 < L) : R ^ L = R := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih (Nat.succ_pos _), hR]

omit [Nonempty Ω] in
theorem tensor_difference_power_blocks (Q : ι → Matrix Ω Ω ℝ) {J : Finset ι}
    (G W : Matrix Ω Ω ℝ) (hQ : ∀ i ∈ J, Q i * Q i = Q i)
    (hQt : ∀ i ∈ J, (Q i)ᵀ = Q i)
    (hG : Gᵀ = G) (hG' : G * G = G) (hW : Wᵀ = W) (hW' : W * W = W)
    (hComm : ∀ i ∈ J, Q i * G = G * Q i) (hFixW : ∀ i ∈ J, Q i * W = W)
    (hSum : G + W = 1)
    {L : ℕ} (hL : 0 < L) :
    (projectionDifference (tensorPower κ ∘ Q) J) ^ L =
        ∑ E : Finset κ, termMatrix E ((projectionDifference (reduceTensor E Q G) J) ^ L) W := by
  let D := projectionDifference (tensorPower κ ∘ Q) J
  have hR (E : Finset κ) : D * positionProjection E G W =
      termMatrix E (projectionDifference (reduceTensor E Q G) J) W :=
    tensor_projDifference_mul_position Q E G W hQ hQt hG hG' hW hW' hComm hFixW
  have hh (E : Finset κ) :
      D ^ L * positionProjection E G W =
        termMatrix E (projectionDifference (reduceTensor E Q G) J ^ L) W := by
    let R := positionProjection E G W
    have hRR : R * R = R := by
      dsimp [R, positionProjection]
      rw [blockMatrix_mul, tensorPower_idempotent hG', tensorPower_idempotent hW']
    have hDR : Commute D R := by
      have h := congrArg Matrix.transpose (hR E)
      rw [Matrix.transpose_mul, show Dᵀ = D from projectionDifference_transpose _ _] at h
      change Rᵀ * D = _ at h
      have ht : Rᵀ = R := by
        dsimp [R, positionProjection]
        rw [blockMatrix_transpose, tensorPower_transpose, tensorPower_transpose, hG, hW]
      rw [ht] at h
      change D * R = R * D
      rw [h]
      refine (hR E).trans ?_
      rw [termMatrix, blockMatrix_transpose, projectionDifference_transpose]
      change _ = blockMatrix E _ (tensorPower _ W)ᵀ
      rw [tensorPower_transpose, hW]
      rfl
    change D ^ L * R = _
    rw [← matrix_power_of_idempotent hRR hL, ← hDR.mul_pow, hR E]
    unfold termMatrix
    have hPow : tensorPower {i : κ // i ∉ E} W ^ L = tensorPower {i : κ // i ∉ E} W :=
      matrix_power_of_idempotent (tensorPower_idempotent hW') hL
    rw [blockMatrix_pow]
    change blockMatrix E _ (tensorPower {i : κ // i ∉ E} W ^ L) = _
    rw [hPow]
    rfl
  change D ^ L = _
  simp only [← hh]
  rw [← Finset.mul_sum, positionProjection_sum G W hSum, mul_one]

omit [DecidableEq ι] in
theorem splitBound_reindex {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (e : a ≃ b) {Q : ι → Matrix a a ℝ} {J : Finset ι} {P : Matrix a a ℝ} {C : ℝ}
    (h : SplitBound Q J P C) :
    SplitBound (fun i => Matrix.reindex e e (Q i)) J (Matrix.reindex e e P) C := by
  let f := Matrix.reindexAlgEquiv ℝ ℝ e
  obtain ⟨L, hL, hP, hC⟩ := h
  refine ⟨fun i => f (L i), ?_, ?_, ?_⟩
  · intro i hi
    change f (Q i) * f (L i) = f (L i)
    rw [← map_mul, hL i hi]
  · change (∑ i ∈ J, f (L i)) = f P
    rw [← map_sum, hP]
  · change ∑ i ∈ J, ‖Matrix.reindex e e (L i)‖ ≤ C
    simpa only [norm_matrix_reindex] using hC

theorem sumProjection_reindex {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (e : a ≃ b) (Q : ι → Matrix a a ℝ) (J : Finset ι) (hQ : ∀ i ∈ J, Q i * Q i = Q i) :
    sumProjection (fun i => Matrix.reindex e e (Q i)) J = Matrix.reindex e e (sumProjection Q J) := by
  let f := Matrix.reindexAlgEquiv ℝ ℝ e
  obtain ⟨C, hC⟩ := exists_splitBound_sumProjection Q J hQ
  refine (eq_sumProjection_of_fix_split ?_ ?_ ?_ (splitBound_reindex e hC)).symm
  · change Matrix.reindex e e (sumProjection Q J)ᵀ = Matrix.reindex e e (sumProjection Q J)
    rw [sumProjection_transpose]
  · change f (sumProjection Q J) * f (sumProjection Q J) = f (sumProjection Q J)
    rw [← map_mul, sumProjection_idempotent]
  · intro i hi
    change f (sumProjection Q J) * f (Q i) = f (Q i)
    rw [← map_mul, sumProjection_mul_term Q hi]

omit [Nonempty Ω] in
theorem splitBound_tensor_reindex (e : κ ≃ σ) (Q : ι → Matrix Ω Ω ℝ)
    (J : Finset ι) (hQ : ∀ i ∈ J, Q i * Q i = Q i) {C : ℝ}
    (h : SplitBound (tensorPower κ ∘ Q) J (sumProjection (tensorPower κ ∘ Q) J) C) :
    SplitBound (tensorPower σ ∘ Q) J (sumProjection (tensorPower σ ∘ Q) J) C := by
  let w := Equiv.piCongrLeft (fun _ : σ => Ω) e
  have he : (fun i => Matrix.reindex w w ((tensorPower κ ∘ Q) i)) = tensorPower σ ∘ Q := by
    ext1 i
    exact tensorFamily_reindex e (fun _ => Q i)
  have hf := splitBound_reindex w h
  have hId (i) (hi : i ∈ J) :
      (tensorPower κ ∘ Q) i * (tensorPower κ ∘ Q) i = (tensorPower κ ∘ Q) i :=
    tensorPower_idempotent (hQ i hi)
  have hr := sumProjection_reindex w (tensorPower κ ∘ Q) J hId
  rw [← hr, he] at hf
  exact hf

omit [Nonempty Ω] in
theorem termExpansion_tail (Q : ι → Matrix Ω Ω ℝ) {J : Finset ι}
    (G W : Matrix Ω Ω ℝ) (hQ : ∀ i ∈ J, Q i * Q i = Q i)
    (hQt : ∀ i ∈ J, (Q i)ᵀ = Q i) (hG : Gᵀ = G) (hG' : G * G = G)
    (hW : Wᵀ = W) (hW' : W * W = W)
    (hComm : ∀ i ∈ J, Q i * G = G * Q i) (hFixW : ∀ i ∈ J, Q i * W = W)
    (hSum : G + W = 1) (hWmem : W ∈ closedProducts Q J)
    {L : ℕ} (hL : 0 < L) (B : ℝ) (hB : 0 ≤ B) (C : ℕ → ℝ)
    (hC : ∀ E : Finset κ, SplitBound (reduceTensor E Q G) J
      (sumProjection (reduceTensor E Q G) J) (C E.card)) :
    HasExpansion (κ := κ) Q B (· = J) (projectionDifference (tensorPower κ ∘ Q) J ^ L)
      (∑ E : Finset κ, B ^ E.card * (C E.card *
        ‖projectionDifference (reduceTensor E Q G) J ^ L‖)) := by
  rw [tensor_difference_power_blocks Q G W hQ hQt hG hG' hW hW' hComm hFixW hSum hL]
  apply HasExpansion.sum
  intro E _
  let D := projectionDifference (reduceTensor E Q G) J
  let P := sumProjection (reduceTensor E Q G) J
  have hp : P * D ^ L = D ^ L := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
    rw [hn, pow_succ', ← mul_assoc, show P * D = D from sumProjection_mul_projectionDifference _ _]
  obtain ⟨M, hM, hD, hDcost⟩ := (hC E).mul_right (D ^ L)
  rw [show sumProjection (reduceTensor E Q G) J * D ^ L = D ^ L from hp] at hD
  conv => arg 4; rw [← hD]
  change HasExpansion Q B (· = J) (blockMatrix E (∑ i ∈ J, M i) (tensorPower _ W)) _
  rw [blockMatrix_sum_left]
  refine (HasExpansion.sum J _ (fun i => B ^ E.card * ‖M i‖) fun i hi => ?_).mono
    (fun _ h => h) ?_
  · let a : ProjectionTerm (κ := κ) Q :=
      { E := E
        exceptional := M i
        ordinary := W
        support := J
        index := i
        index_mem := hi
        ordinary_mem := hWmem
        range := by
          change tensorPower κ (Q i) * termMatrix E (M i) W = _
          have hRe : tensorPower κ (Q i) =
              termMatrix E (tensorPower E (Q i)) (Q i) :=
            (blockMatrix_tensorFamily E fun _ => Q i).symm
          rw [hRe, termMatrix_mul_same, hFixW i hi]
          have h' : tensorPower E (Q i) * M i = M i := by
            calc
              _ = tensorPower E (Q i) * (reduceTensor E Q G i * M i) := by rw [hM i hi]
              _ = reduceTensor E Q G i * M i := by
                rw [← mul_assoc, reduceTensor, ← tensorPower_mul, ← mul_assoc, hQ i hi]
              _ = _ := hM i hi
          rw [h'] }
    exact HasExpansion.single B a rfl
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hDcost (pow_nonneg hB _)

end

end Sharing
