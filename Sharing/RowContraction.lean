import Sharing.RowProjection
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Sharing

noncomputable section

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H]

private theorem norm_lt_one_of_on_unit_ball (A : H →L[ℝ] H)
    (h : ∀ v, ‖v‖ ≤ 1 → ‖A v‖ < 1) : ‖A‖ < 1 := by
  let B := Metric.closedBall (0 : H) 1
  have hc : IsCompact B := isCompact_closedBall _ _
  have hz : (0 : H) ∈ B := by simp [B, Metric.mem_closedBall]
  obtain ⟨x, hx, hmax⟩ := hc.exists_isMaxOn ⟨0, hz⟩ A.continuous.norm.continuousOn
  have hx' : ‖x‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hx
  refine lt_of_le_of_lt (A.opNorm_le_bound (norm_nonneg _) ?_) (h x hx')
  intro v
  by_cases hv : v = 0
  · simp [hv]
  let u := ‖v‖⁻¹ • v
  have hu : u ∈ B := by
    simp [B, Metric.mem_closedBall, dist_zero_right, u, norm_smul,
      hv]
  have huv : ‖v‖ • u = v := by
    simp [u, smul_smul, hv]
  have hh : ‖A u‖ ≤ ‖A x‖ := hmax hu
  conv_lhs => rw [← huv]
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)

/-- Adding a projection for a new index strictly contracts off the smaller intersection. -/
theorem norm_clip_mul_lt_one (U V : Submodule ℝ H) (A : H →L[ℝ] H) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hnA : ‖A‖ ≤ 1)
    (hAL : A * U.starProjection = U.starProjection)
    (hAR : U.starProjection * A = U.starProjection)
    (hG : ‖A * Uᗮ.starProjection‖ ≤ ρ) :
    ‖V.starProjection * A * (U ⊓ V)ᗮ.starProjection‖ < 1 := by
  apply norm_lt_one_of_on_unit_ball
  intro x hx
  let W := U ⊓ V
  let y := Wᗮ.starProjection x
  let p := U.starProjection y
  let q := Uᗮ.starProjection y
  change ‖V.starProjection (A y)‖ < 1
  have hy : ‖y‖ ≤ 1 := (Wᗮ.norm_starProjection_apply_le x).trans hx
  have hAy : ‖A y‖ ≤ ‖y‖ := by simpa using A.le_of_opNorm_le hnA y
  have hVA : ‖V.starProjection (A y)‖ ≤ ‖A y‖ := V.norm_starProjection_apply_le (A y)
  by_contra! hh
  have hy1 : ‖y‖ = 1 := le_antisymm hy (hh.trans (hVA.trans hAy))
  have hAy1 : ‖A y‖ = 1 := le_antisymm (hAy.trans hy) (hh.trans hVA)
  have hV1 : ‖V.starProjection (A y)‖ = 1 := le_antisymm (hVA.trans (hAy.trans hy)) hh
  have hqA : ‖A q‖ ≤ ρ * ‖q‖ := by
    have hpq : Uᗮ.starProjection q = q :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.coe_mem (Uᗮ.orthogonalProjectionOnto y))
    simpa only [mul_apply_eq_comp, hpq] using
      (A * Uᗮ.starProjection).le_of_opNorm_le hG q
  have hp : U.starProjection (A y) = p := DFunLike.congr_fun hAR y
  have hq : Uᗮ.starProjection (A y) = A q := by
    have h1 := U.starProjection_add_starProjection_orthogonal (A y)
    have h2 := congrArg A (U.starProjection_add_starProjection_orthogonal y)
    rw [hp] at h1
    change A (p + q) = A y at h2
    rw [map_add, show A p = p from DFunLike.congr_fun hAL y] at h2
    exact add_left_cancel (h1.trans h2.symm)
  have hyS := U.norm_sq_eq_add_norm_sq_starProjection y
  have hAyS := U.norm_sq_eq_add_norm_sq_starProjection (A y)
  change ‖y‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 at hyS
  rw [hp, hq, hAy1] at hAyS
  rw [hy1] at hyS
  have hqN : ‖A q‖ ^ 2 ≤ ρ ^ 2 * ‖q‖ ^ 2 := by
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hρ (norm_nonneg _))).mpr hqA
  have hq0 : q = 0 := by
    by_contra! hNZ
    have hlt : ρ ^ 2 < 1 := by nlinarith
    have hlt' := mul_lt_mul_of_pos_right hlt (sq_pos_of_ne_zero ((norm_pos_iff.mpr hNZ).ne'))
    nlinarith
  have hpy : p = y := by
    have h := U.starProjection_add_starProjection_orthogonal y
    change p + q = y at h
    rwa [hq0, add_zero] at h
  have hAU : A y = y := by
    have hpA : A p = p := DFunLike.congr_fun hAL y
    rwa [hpy] at hpA
  have hU : y ∈ U := Submodule.starProjection_eq_self_iff.mp hpy
  have hV : y ∈ V := (V.mem_iff_norm_starProjection y).mpr (by rwa [hy1, ← hAU])
  have hW : y ∈ W := ⟨hU, hV⟩
  have hWo : y ∈ Wᗮ := Submodule.coe_mem (Wᗮ.orthogonalProjectionOnto x)
  have hy0 : y = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp
    ((Submodule.mem_orthogonal W y).mp hWo y hW)
  simp [hy0] at hy1

end Hilbert

section Matrix

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]

/-- The intersection of all ranges indexed by J. -/
def intersectionRange (Q : ι → Matrix Ω Ω ℝ) (J : Finset ι) :
    Submodule ℝ (EuclideanSpace ℝ Ω) :=
  ⨅ i ∈ J, matrixRange (Q i)

theorem intersectionRange_insert (Q : ι → Matrix Ω Ω ℝ) (J : Finset ι) (i : ι) :
    intersectionRange Q (insert i J) = intersectionRange Q J ⊓ matrixRange (Q i) := by
  unfold intersectionRange
  apply le_antisymm
  · refine le_inf (le_iInf fun j => le_iInf fun hj => ?_) ?_
    · exact iInf_le_of_le j (iInf_le_of_le (Finset.mem_insert_of_mem hj) le_rfl)
    · exact iInf_le_of_le i (iInf_le_of_le (Finset.mem_insert_self _ _) le_rfl)
  · refine le_iInf fun j => le_iInf fun hj => ?_
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact inf_le_right
    · exact inf_le_left.trans (iInf_le_of_le j (iInf_le_of_le hj' le_rfl))

theorem orthProj_compl (U : Submodule ℝ (EuclideanSpace ℝ Ω)) :
    orthProj Uᗮ = 1 - orthProj U := by
  let CLM := Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℝ)
  apply CLM.injective
  change CLM (orthProj Uᗮ) = CLM (1 - orthProj U)
  rw [map_sub, map_one, toEuclideanCLM_orthProj, toEuclideanCLM_orthProj, eq_sub_iff_add_eq]
  rw [add_comm]
  exact U.id_eq_sum_starProjection_self_orthogonalComplement.symm

theorem norm_clip_matrix_mul_lt_one (U V : Submodule ℝ (EuclideanSpace ℝ Ω))
    (A : Matrix Ω Ω ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hnA : ‖A‖ ≤ 1)
    (hAL : A * orthProj U = orthProj U) (hAR : orthProj U * A = orthProj U)
    (hG : ‖A * orthProj Uᗮ‖ ≤ ρ) : ‖orthProj V * A * orthProj (U ⊓ V)ᗮ‖ < 1 := by
  let CLM := Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℝ)
  have hU : CLM (orthProj U) = U.starProjection := toEuclideanCLM_orthProj _
  have hAL' : CLM A * U.starProjection = U.starProjection := by
    simpa only [map_mul, hU] using congrArg (fun a => CLM a) hAL
  have hAR' : U.starProjection * CLM A = U.starProjection := by
    simpa only [map_mul, hU] using congrArg (fun a => CLM a) hAR
  rw [Matrix.cstar_norm_def, map_mul, map_mul]
  change ‖CLM (orthProj V) * CLM A * CLM (orthProj (U ⊓ V)ᗮ)‖ < 1
  rw [toEuclideanCLM_orthProj, toEuclideanCLM_orthProj]
  refine norm_clip_mul_lt_one U V (CLM A) hρ hρ' hnA hAL' hAR' ?_
  simpa only [Matrix.cstar_norm_def, map_mul, toEuclideanCLM_orthProj] using hG

end Matrix

end

end Sharing
