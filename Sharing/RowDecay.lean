import Sharing.RowInductionSupport

open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology
open Filter

namespace Sharing

noncomputable section

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [DecidableEq ι]

omit [DecidableEq Ω] [Nonempty Ω] in
theorem reduceMatrix_idempotent {A G : Matrix Ω Ω ℝ}
    (hA : A * A = A) (hG : G * G = G) (hc : A * G = G * A) :
    (A * G) * (A * G) = A * G := calc
  _ = (A * (G * A)) * G := by simp only [mul_assoc]
  _ = ((A * A) * G) * G := by rw [← hc, ← mul_assoc A A]
  _ = _ := by rw [hA, mul_assoc, hG]

omit [Nonempty Ω] in
theorem compress_mul_reduced {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Q : ι → Matrix Ω Ω ℝ} {J : Finset ι} {G : Matrix Ω Ω ℝ}
    (hQ : ∀ i ∈ J, Q i * Q i = Q i) (hG : Gᵀ = G) (hG' : G * G = G)
    (hComm : ∀ i ∈ J, Q i * G = G * Q i) {i : ι} (hi : i ∈ J) :
    tensorPower κ G * (projectionDifference (tensorPower κ ∘ Q) J * tensorPower κ (Q i)) *
      tensorPower κ G = projectionDifference (reduceTensor κ Q G) J * reduceTensor κ Q G i := by
  rw [← projectionDifference_reduced_compress hQ hG hG' hComm]
  let D := projectionDifference (tensorPower κ ∘ Q) J
  let R := tensorPower κ G
  let A := tensorPower κ (Q i)
  have hR : R * R = R := tensorPower_idempotent hG'
  have hComm' : A * R = R * A := by change tensorPower κ (Q i) * tensorPower κ G = _; rw [
      ← tensorPower_mul, ← tensorPower_mul, hComm i hi]
  have hAG : reduceTensor κ Q G i = A * R := tensorPower_mul _ _
  rw [hAG]
  change R * (D * A) * R = (R * D * R) * (A * R)
  calc
    _ = (R * D) * ((A * R) * R) := by rw [mul_assoc A R R, hR]; simp only [mul_assoc]
    _ = (R * D) * ((R * A) * R) := by rw [hComm']
    _ = _ := by simp only [mul_assoc]

theorem reduced_difference_norm (Q : ι → Matrix Ω Ω ℝ) {J : Finset ι}
    (hQ : ∀ i, Q i * Q i = Q i) (hn : ∀ i, ‖Q i‖ ≤ 1) (hJ : 1 < J.card)
    {G : Matrix Ω Ω ℝ} (hG : Gᵀ = G) (hG' : G * G = G) (hnG : ‖G‖ ≤ 1)
    (hComm : ∀ i ∈ J, Q i * G = G * Q i)
    {B ρ b K : ℝ} (hB : 1 ≤ B) (hρ : 0 ≤ ρ) (hB' : 1 ≤ ρ * B)
    (hb : 0 ≤ b) (hK : 0 ≤ K)
    (hgap : ∀ T ∈ closedProducts Q J, ‖T * G‖ ≤ ρ)
    (h : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], ∀ S ⊂ J,
      HasExpansion Q B (· = S) (projectionDifference (tensorPower κ ∘ Q) S) (K * b ^ Fintype.card κ))
    (κ : Type) [Fintype κ] [DecidableEq κ] :
    ‖projectionDifference (reduceTensor κ Q G) J‖ ≤ K * (ρ * b) ^ Fintype.card κ := by
  let N := Fintype.card κ
  have hE (i) (hi : i ∈ J) := difference_mul_letter_expansion hB hn hQ hJ
    (fun i hi => h κ (J.erase i) (Finset.erase_ssubset hi)) hi (mul_nonneg hK (pow_nonneg hb N))
  have hsplit (i) (hi : i ∈ J) :
      SplitBound (reduceTensor κ Q G) J
        (projectionDifference (reduceTensor κ Q G) J * reduceTensor κ Q G i)
        (K * (ρ * b) ^ N) := by
    have hh := (hE i hi).compress_split (by rintro _ rfl; exact Finset.Subset.rfl)
      hnG hG' hComm hρ hB' (fun S e T hT => hgap T (e ▸ hT))
    rw [compress_mul_reduced (fun i _ => hQ i) hG hG' hComm hi] at hh
    convert hh using 1
    rw [mul_pow]
    ring
  have hQ' (i) (hi : i ∈ J) : reduceTensor κ Q G i * reduceTensor κ Q G i =
      reduceTensor κ Q G i :=
    tensorPower_idempotent (reduceMatrix_idempotent (hQ i) hG' (hComm i hi))
  obtain ⟨C, hC⟩ := exists_splitBound_sumProjection (reduceTensor κ Q G) J hQ'
  refine norm_le_of_splitBound_mul (by positivity) hC (projectionDifference_mul_sumProjection _ _) ?_ hsplit
  change (projectionDifference (reduceTensor κ Q G) J)ᴴ = _
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, projectionDifference_transpose]

theorem split_reduced_remainder (Q : ι → Matrix Ω Ω ℝ) {J : Finset ι}
    (hQ : ∀ i, Q i * Q i = Q i) (hn : ∀ i, ‖Q i‖ ≤ 1)
    {G : Matrix Ω Ω ℝ} (hG : Gᵀ = G) (hG' : G * G = G) (hnG : ‖G‖ ≤ 1)
    (hComm : ∀ i ∈ J, Q i * G = G * Q i)
    {B b K : ℝ} (hB : 1 ≤ B) (hb : 0 ≤ b) (hK : 0 ≤ K)
    (h : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], ∀ S ⊂ J,
      HasExpansion Q B (· = S) (projectionDifference (tensorPower κ ∘ Q) S) (K * b ^ Fintype.card κ))
    (κ : Type) [Fintype κ] [DecidableEq κ] :
    SplitBound (reduceTensor κ Q G) J
      (sumProjection (reduceTensor κ Q G) J - projectionDifference (reduceTensor κ Q G) J)
      ((2 : ℝ) ^ J.card * (K * b ^ Fintype.card κ)) := by
  have hh := expanded_remainder (mul_nonneg hK (pow_nonneg hb (Fintype.card κ))) (h κ)
  have h' := hh.compress_split (fun _ e => e) hnG hG' hComm (ρ := 1)
    zero_le_one (by rwa [one_mul]) fun S _ T hT =>
      (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (closedProducts_norm_le_one Q hn S hT)).trans hnG)
  simp only [one_pow, one_mul, projectionDifference_remainder] at h' ⊢
  rw [Finset.mul_sum, Finset.sum_mul] at h'
  convert h' using 1
  apply Finset.sum_congr rfl
  intro S hS
  have hSJ := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)
  exact (projectionDifference_reduced_compress (fun i _ => hQ i) hG hG'
    (fun i hi => hComm i (hSJ hi))).symm

theorem split_reduced_projection_uniform (Q : ι → Matrix Ω Ω ℝ) {J : Finset ι}
    (hQ : ∀ i, Q i * Q i = Q i) (hn : ∀ i, ‖Q i‖ ≤ 1)
    {G : Matrix Ω Ω ℝ} (hG : Gᵀ = G) (hG' : G * G = G) (hnG : ‖G‖ ≤ 1)
    (hComm : ∀ i ∈ J, Q i * G = G * Q i)
    {B b K r : ℝ} (hB : 1 ≤ B) (hb : 1 < b) (hK : 0 ≤ K) (hr : 0 ≤ r) (hr' : r < 1)
    (h : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], ∀ S ⊂ J,
      HasExpansion Q B (· = S) (projectionDifference (tensorPower κ ∘ Q) S) (K * b ^ Fintype.card κ))
    (hNorm : ∀ (κ : Type) [Fintype κ] [DecidableEq κ],
      ‖projectionDifference (reduceTensor κ Q G) J‖ ≤ K * r ^ Fintype.card κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ],
      SplitBound (reduceTensor κ Q G) J (sumProjection (reduceTensor κ Q G) J)
        (C * b ^ Fintype.card κ) := by
  have hlim : Tendsto (fun n : ℕ => K * r ^ n) atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul K
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.mp (hlim.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))
  have hQ' (i) (hi : i ∈ J) : (Q i * G) * (Q i * G) = (Q i * G) :=
    reduceMatrix_idempotent (hQ i) hG' (hComm i hi)
  have hSmall (d : ℕ) : ∃ C,
      SplitBound (reduceTensor (Fin d) Q G) J (sumProjection (reduceTensor (Fin d) Q G) J) C :=
    exists_splitBound_sumProjection _ J fun i hi => tensorPower_idempotent (hQ' i hi)
  let c (d : ℕ) := Classical.choose (hSmall d)
  have hc (d : ℕ) := Classical.choose_spec (hSmall d)
  have hc' (d : ℕ) : 0 ≤ c d := (norm_nonneg _).trans (hc d).norm_le
  let C := 2 * ((2 : ℝ) ^ J.card * K) + ∑ d ∈ Finset.range d₀, c d
  have hC : 0 ≤ C := add_nonneg (by positivity) (Finset.sum_nonneg fun d _ => hc' d)
  refine ⟨C, hC, ?_⟩
  intro κ _ _
  let d := Fintype.card κ
  by_cases hd : d₀ ≤ d
  · have hD : ‖projectionDifference (reduceTensor κ Q G) J‖ ≤ 1 / 2 :=
      (hNorm κ).trans (hd₀ d hd)
    have hf := split_reduced_remainder Q hQ hn hG hG' hnG hComm hB (zero_le_one.trans hb.le) hK h κ
    refine (splitBound_of_sub (sumProjection_mul_projectionDifference _ _) hD hf).mono ?_
    have hC' : 2 * (2 ^ J.card * K) ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun d _ => hc' d)
    calc
      _ = (2 * ((2 : ℝ) ^ J.card * K)) * b ^ d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC' (pow_nonneg (zero_le_one.trans hb.le) _)
  · have hd' : d ∈ Finset.range d₀ := Finset.mem_range.mpr (lt_of_not_ge hd)
    have hh := splitBound_tensor_reindex (Fintype.equivFin κ).symm (fun i => Q i * G) J hQ' (hc d)
    refine hh.mono ((Finset.single_le_sum (s := Finset.range d₀) (f := c) (fun d _ => hc' d) hd').trans ?_)
    exact (le_add_of_nonneg_left (show 0 ≤ 2 * ((2 : ℝ) ^ J.card * K) by positivity)).trans
      (le_mul_of_one_le_right hC (one_le_pow₀ hb.le))

end

end Sharing
