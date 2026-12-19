import Sharing.RowBlockProjection
import Sharing.RowTerm

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Sharing

noncomputable section

variable {Ω ι κ : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- Equal factors on every coordinate of a finite word. -/
def tensorPower (κ : Type*) [Fintype κ] (A : Matrix Ω Ω ℝ) :
    Matrix (κ → Ω) (κ → Ω) ℝ :=
  tensorFamily (fun _ : κ => A)

omit [DecidableEq Ω] in
theorem tensorPower_mul (A B : Matrix Ω Ω ℝ) :
    tensorPower κ (A * B) = tensorPower κ A * tensorPower κ B :=
  (tensorFamily_mul _ _).symm

omit [Fintype Ω] [DecidableEq Ω] [DecidableEq κ] in
theorem tensorPower_transpose (A : Matrix Ω Ω ℝ) :
    (tensorPower κ A)ᵀ = tensorPower κ Aᵀ := rfl

theorem tensorPower_norm_le (A : Matrix Ω Ω ℝ) :
    ‖tensorPower κ A‖ ≤ ‖A‖ ^ Fintype.card κ := by
  refine (tensorFamily_norm_le _).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ]

theorem tensorPower_norm_le_one {A : Matrix Ω Ω ℝ} (h : ‖A‖ ≤ 1) :
    ‖tensorPower κ A‖ ≤ 1 :=
  (tensorPower_norm_le _).trans (pow_le_one₀ (norm_nonneg _) h)

omit [DecidableEq Ω] in
theorem tensorPower_idempotent {A : Matrix Ω Ω ℝ} (h : A * A = A) :
    tensorPower κ A * tensorPower κ A = tensorPower κ A := by
  rw [← tensorPower_mul, h]

theorem tensorPower_pow (A : Matrix Ω Ω ℝ) (n : ℕ) :
    tensorPower κ (A ^ n) = (tensorPower κ A) ^ n := by
  induction n with
  | zero => simpa [tensorPower] using (tensorFamily_one (κ := κ) (Ω := Ω))
  | succ n ih => simp only [pow_succ, tensorPower_mul, ih]

omit [DecidableEq ι] in
theorem projectionDifference_empty (Q : ι → Matrix Ω Ω ℝ) :
    projectionDifference Q ∅ = 0 := by
  simp [projectionDifference, sumProjection_empty]

theorem projectionDifference_singleton (Q : ι → Matrix Ω Ω ℝ) (i : ι)
    (h : (Q i)ᵀ = Q i) (h' : Q i * Q i = Q i) :
    projectionDifference Q {i} = Q i := by
  change mobiusDifference (sumProjection Q) (insert i ∅) = _
  rw [mobiusDifference_insert _ (by simp)]
  simp [sumProjection, orthProj_bot, orthProj_eq_of_hermitian_idempotent h h']

theorem projectionDifference_remainder (Q : ι → Matrix Ω Ω ℝ) (J : Finset ι) :
    sumProjection Q J - projectionDifference Q J =
      ∑ S ∈ J.powerset.erase J, projectionDifference Q S := by
  apply sub_eq_of_eq_add
  rw [Finset.sum_erase_add _ _ (Finset.mem_powerset.mpr Finset.Subset.rfl)]
  exact (sum_mobiusDifference (sumProjection Q) J).symm

theorem projectionDifference_mul_commuting (Q : ι → Matrix Ω Ω ℝ) (J : Finset ι)
    (hQ : ∀ i ∈ J, Q i * Q i = Q i) (B : Matrix Ω Ω ℝ) (hB : Bᵀ = B)
    (hB' : B * B = B) (hComm : ∀ i ∈ J, Q i * B = B * Q i) :
    projectionDifference Q J * B = projectionDifference (fun i => Q i * B) J := by
  unfold projectionDifference mobiusDifference
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSJ := Finset.mem_powerset.mp hS
  rw [smul_mul_assoc, sumProjection_mul_commuting Q S (fun i hi => hQ i (hSJ hi)) B hB hB'
    (fun i hi => hComm i (hSJ hi))]

theorem projectionDifference_blockMatrix (E : Finset κ)
    (Q : ι → Matrix (E → Ω) (E → Ω) ℝ) (J : Finset ι)
    (hQ : ∀ i ∈ J, Q i * Q i = Q i)
    (B : Matrix ({i : κ // i ∉ E} → Ω) ({i : κ // i ∉ E} → Ω) ℝ)
    (hB : Bᵀ = B) (hB' : B * B = B) :
    projectionDifference (fun i => blockMatrix E (Q i) B) J =
      blockMatrix E (projectionDifference Q J) B := by
  let L : Matrix (E → Ω) (E → Ω) ℝ →+ Matrix (κ → Ω) (κ → Ω) ℝ :=
    { toFun := fun A => blockMatrix E A B
      map_zero' := by ext z y; simp [blockMatrix_apply]
      map_add' := fun A A' => blockMatrix_add_left E A A' B }
  unfold projectionDifference mobiusDifference
  change _ = L _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [map_zsmul]
  congr 1
  exact sumProjection_blockMatrix E Q S (fun i hi => hQ i (Finset.mem_powerset.mp hS hi)) B hB hB'

/-- Projection onto the block with G on positions in E and W on its complement. -/
def positionProjection (E : Finset κ) (G W : Matrix Ω Ω ℝ) :
    Matrix (κ → Ω) (κ → Ω) ℝ :=
  blockMatrix E (tensorPower E G) (tensorPower {i : κ // i ∉ E} W)

omit [Fintype Ω] in
theorem positionProjection_sum (G W : Matrix Ω Ω ℝ) (h : G + W = 1) :
    ∑ E : Finset κ, positionProjection E G W = (1 : Matrix (κ → Ω) (κ → Ω) ℝ) := by
  calc
    _ = tensorPower κ (G + W) := by
      ext z y
      rw [Matrix.sum_apply]
      change _ = ∏ j, (G (z j) (y j) + W (z j) (y j))
      rw [Fintype.prod_add]
      refine Finset.sum_congr rfl fun E _ => ?_
      rw [positionProjection, blockMatrix_apply]
      unfold tensorPower tensorFamily
      congr 1
      · exact Finset.prod_coe_sort E (fun j => G (z j) (y j))
      · rw [← Finset.prod_coe_sort (Eᶜ) (fun j => W (z j) (y j))]
        refine Fintype.prod_equiv
          (Equiv.subtypeEquivRight fun j => (Finset.mem_compl : j ∈ Eᶜ ↔ j ∉ E).symm) _ _ ?_
        intro j
        rfl
    _ = _ := by rw [h]; exact tensorFamily_one

/-- The tensor family restricted to positions all in a fixed complementary subspace. -/
def reduceTensor (κ : Type*) [Fintype κ] (Q : ι → Matrix Ω Ω ℝ) (G : Matrix Ω Ω ℝ) :
    ι → Matrix (κ → Ω) (κ → Ω) ℝ :=
  fun i => tensorPower κ (Q i * G)

set_option maxHeartbeats 1000000 in
theorem tensor_projDifference_mul_position (Q : ι → Matrix Ω Ω ℝ) {J : Finset ι}
    (E : Finset κ) (G W : Matrix Ω Ω ℝ) (hQ : ∀ i ∈ J, Q i * Q i = Q i)
    (hQt : ∀ i ∈ J, (Q i)ᵀ = Q i)
    (hG : Gᵀ = G) (hG' : G * G = G) (hW : Wᵀ = W) (hW' : W * W = W)
    (hComm : ∀ i ∈ J, Q i * G = G * Q i) (hFixW : ∀ i ∈ J, Q i * W = W) :
    projectionDifference (tensorPower κ ∘ Q) J * positionProjection E G W =
      termMatrix E (projectionDifference (reduceTensor E Q G) J) W := by
  have hR : (positionProjection E G W)ᵀ = positionProjection E G W := by
    rw [positionProjection, blockMatrix_transpose, tensorPower_transpose, tensorPower_transpose, hG, hW]
  have hR' : positionProjection E G W * positionProjection E G W = positionProjection E G W := by
    rw [positionProjection, blockMatrix_mul, tensorPower_idempotent hG', tensorPower_idempotent hW']
  have hB (i) (hi : i ∈ J) : (tensorPower κ ∘ Q) i * positionProjection E G W =
      blockMatrix E (reduceTensor E Q G i) (tensorPower {j : κ // j ∉ E} W) := by
    rw [positionProjection]
    change tensorPower κ (Q i) * _ = _
    conv_lhs => arg 1; rw [tensorPower, ← blockMatrix_tensorFamily E]
    rw [blockMatrix_mul]
    change blockMatrix E (tensorPower E (Q i) * tensorPower E G)
      (tensorPower {j : κ // j ∉ E} (Q i) * tensorPower {j : κ // j ∉ E} W) = _
    rw [← tensorPower_mul, ← tensorPower_mul, hFixW i hi]
    rfl
  have hC (i) (hi : i ∈ J) :
      (tensorPower κ ∘ Q) i * positionProjection E G W =
        positionProjection E G W * (tensorPower κ ∘ Q) i := by
    change tensorPower κ (Q i) * _ = _ * tensorPower κ (Q i)
    rw [positionProjection]
    conv_lhs => arg 1; rw [tensorPower, ← blockMatrix_tensorFamily E]
    conv_rhs => arg 2; rw [tensorPower, ← blockMatrix_tensorFamily E]
    simp only [blockMatrix_mul]
    change blockMatrix E (tensorPower E (Q i) * tensorPower E G)
      (tensorPower {j : κ // j ∉ E} (Q i) * tensorPower {j : κ // j ∉ E} W) = _
    rw [← tensorPower_mul, ← tensorPower_mul, hComm i hi, hFixW i hi]
    have hWQ : W * Q i = W := by
      simpa [Matrix.transpose_mul, hW, hQt i hi] using congrArg Matrix.transpose (hFixW i hi)
    change _ = blockMatrix E (tensorPower E G * tensorPower E (Q i))
      (tensorPower {j : κ // j ∉ E} W * tensorPower {j : κ // j ∉ E} (Q i))
    rw [← tensorPower_mul, ← tensorPower_mul, hWQ]
  change projectionDifference (fun i => tensorPower κ (Q i)) J * positionProjection E G W = _
  rw [projectionDifference_mul_commuting _ J (fun i hi => tensorPower_idempotent (hQ i hi))
    _ hR hR' hC]
  unfold projectionDifference
  rw [mobiusDifference_congr (g := sumProjection
    (fun i => blockMatrix E (reduceTensor E Q G i) (tensorPower {j : κ // j ∉ E} W)))]
  · change projectionDifference _ _ = _
    refine projectionDifference_blockMatrix E _ _ ?_ _ ?_ ?_
    · intro i hi
      apply tensorPower_idempotent
      calc
        (Q i * G) * (Q i * G) = (Q i * (G * Q i)) * G := by simp only [mul_assoc]
        _ = ((Q i * Q i) * G) * G := by rw [← hComm i hi, ← mul_assoc (Q i) (Q i)]
        _ = Q i * G := by rw [hQ i hi, mul_assoc, hG']
    · rw [tensorPower_transpose, hW]
    · exact tensorPower_idempotent hW'
  · intro S hSJ
    unfold sumProjection
    apply congrArg orthProj
    apply iSup_congr
    intro i
    apply iSup_congr
    intro hi
    exact congrArg matrixRange (hB i (hSJ hi))

end

end Sharing
