import Sharing.RowDifference
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Pi

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Sharing

noncomputable section

variable {ι M : Type*} [DecidableEq ι] [NormedRing M]

/-- A decomposition into matrices whose ranges lie in the indicated summands. -/
def SplitBound (Q : ι → M) (J : Finset ι) (D : M) (C : ℝ) : Prop :=
  ∃ L : ι → M, (∀ i ∈ J, Q i * L i = L i) ∧ ∑ i ∈ J, L i = D ∧ ∑ i ∈ J, ‖L i‖ ≤ C

omit [DecidableEq ι] in
theorem SplitBound.norm_le {Q : ι → M} {J : Finset ι} {D : M} {C : ℝ}
    (h : SplitBound Q J D C) : ‖D‖ ≤ C := by
  obtain ⟨L, _, hL, hC⟩ := h
  rw [← hL]
  exact (norm_sum_le _ _).trans hC

omit [DecidableEq ι] in
theorem SplitBound.mono {Q : ι → M} {J : Finset ι} {D : M} {C C' : ℝ}
    (h : SplitBound Q J D C) (hC : C ≤ C') : SplitBound Q J D C' := by
  obtain ⟨L, hL, hD, hCL⟩ := h
  exact ⟨L, hL, hD, hCL.trans hC⟩

omit [DecidableEq ι] in
theorem SplitBound.zero (Q : ι → M) (J : Finset ι) : SplitBound Q J 0 0 :=
  ⟨fun _ => 0, by simp, by simp, by simp⟩

omit [DecidableEq ι] in
theorem SplitBound.add {Q : ι → M} {J : Finset ι} {D D' : M} {C C' : ℝ}
    (h : SplitBound Q J D C) (h' : SplitBound Q J D' C') : SplitBound Q J (D + D') (C + C') := by
  obtain ⟨L, hL, hD, hC⟩ := h
  obtain ⟨L', hL', hD', hC'⟩ := h'
  refine ⟨fun i => L i + L' i, ?_, by rw [Finset.sum_add_distrib, hD, hD'], ?_⟩
  · intro i hi
    rw [mul_add, hL i hi, hL' i hi]
  · exact (Finset.sum_le_sum fun i _ => norm_add_le (L i) (L' i)).trans <|
      by rw [Finset.sum_add_distrib]; exact add_le_add hC hC'

omit [DecidableEq ι] in
theorem SplitBound.sum {κ : Type*} {Q : ι → M} {J : Finset ι} (S : Finset κ)
    (D : κ → M) (C : κ → ℝ) (h : ∀ i ∈ S, SplitBound Q J (D i) (C i)) :
    SplitBound Q J (∑ i ∈ S, D i) (∑ i ∈ S, C i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [SplitBound.zero]
  | @insert i S hi hS =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (hS fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [DecidableEq ι] in
theorem SplitBound.mul_right {Q : ι → M} {J : Finset ι} {D : M} {C : ℝ}
    (h : SplitBound Q J D C) (B : M) : SplitBound Q J (D * B) (C * ‖B‖) := by
  obtain ⟨L, hL, hD, hC⟩ := h
  refine ⟨fun i => L i * B, ?_, by rw [← Finset.sum_mul, hD], ?_⟩
  · intro i hi
    rw [← mul_assoc, hL i hi]
  · exact (Finset.sum_le_sum fun i _ => norm_mul_le (L i) B).trans <|
      by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hC (norm_nonneg _)

omit [DecidableEq ι] in
theorem SplitBound.left_mul {Q : ι → M} {J : Finset ι} {D B : M} {a C : ℝ}
    (ha : 0 ≤ a) (h : SplitBound Q J B C) (hD : ∀ i ∈ J, SplitBound Q J (D * Q i) a) :
    SplitBound Q J (D * B) (a * C) := by
  obtain ⟨L, hL, hB, hC⟩ := h
  have h' (i) (hi : i ∈ J) : SplitBound Q J (D * L i) (a * ‖L i‖) := by
    simpa only [mul_assoc, hL i hi] using (hD i hi).mul_right (L i)
  have hsum := SplitBound.sum J (fun i => D * L i) (fun i => a * ‖L i‖) h'
  rw [← Finset.mul_sum, hB, ← Finset.mul_sum] at hsum
  exact hsum.mono (mul_le_mul_of_nonneg_left hC ha)

omit [DecidableEq ι] in
theorem SplitBound.pow_mul {Q : ι → M} {J : Finset ι} {D B : M} {a C : ℝ}
    (ha : 0 ≤ a) (h : SplitBound Q J B C) (hD : ∀ i ∈ J, SplitBound Q J (D * Q i) a)
    (j : ℕ) : SplitBound Q J (D ^ j * B) (a ^ j * C) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    exact ih.left_mul ha hD

section Star

variable [StarRing M] [CStarRing M]

omit [DecidableEq ι] in
/-- A bound on the split norm on each summand bounds the norm of a self-adjoint operator. -/
theorem norm_le_of_splitBound_mul {Q : ι → M} {J : Finset ι} {P D : M} {a C : ℝ}
    (ha : 0 ≤ a) (h : SplitBound Q J P C) (hP : D * P = D) (hstar : IsSelfAdjoint D)
    (hD : ∀ i ∈ J, SplitBound Q J (D * Q i) a) : ‖D‖ ≤ a := by
  by_contra! hn
  have hd : 0 < ‖D‖ := ha.trans_lt hn
  have hC : 0 ≤ C := (norm_nonneg _).trans h.norm_le
  have hb : a / ‖D‖ < 1 := (div_lt_one hd).mpr hn
  have hb' : 0 ≤ a / ‖D‖ := div_nonneg ha hd.le
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (x := 1 / (C + 1)) (by positivity) hb
  have hkj : j ≤ 2 ^ j := Nat.le_of_lt Nat.lt_two_pow_self
  have hj' : (a / ‖D‖) ^ (2 ^ j) < 1 / (C + 1) :=
    (pow_le_pow_of_le_one hb' hb.le hkj).trans_lt hj
  have hh := (h.pow_mul ha hD (2 ^ j)).norm_le
  have he : D ^ (2 ^ j) * P = D ^ (2 ^ j) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by positivity : (2 : ℕ) ^ j ≠ 0)
    rw [hk, pow_succ, mul_assoc, hP]
  rw [he, hstar.norm_pow_two_pow] at hh
  have hh' : 1 ≤ (a / ‖D‖) ^ (2 ^ j) * C := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hd _), one_mul]
    exact hh
  have hu : (a / ‖D‖) ^ (2 ^ j) * C < 1 := by
    calc
      _ ≤ (1 / (C + 1)) * C := mul_le_mul_of_nonneg_right hj'.le hC
      _ < 1 := by rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith
  exact (not_lt_of_ge hh') hu

end Star

omit [DecidableEq ι] in
/-- A small self-adjoint correction can be removed by an inverse geometric series. -/
theorem splitBound_of_sub {Q : ι → M} {J : Finset ι} [CompleteSpace M] [NormOneClass M]
    {D P : M} {C : ℝ} (hD : P * D = D) (hn : ‖D‖ ≤ 1 / 2)
    (h : SplitBound Q J (P - D) C) : SplitBound Q J P (2 * C) := by
  have hz : ‖D‖ < 1 := hn.trans_lt (by norm_num)
  let T : M := ∑' n : ℕ, D ^ n
  have hT : (1 - D) * T = 1 := mul_neg_geom_series D hz
  have hnorm : ‖T‖ ≤ 2 := by
    calc
      ‖T‖ ≤ ∑' n : ℕ, ‖D ^ n‖ := norm_tsum_le_tsum_norm (summable_norm_geometric_of_norm_lt_one hz)
      _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n :=
        Summable.tsum_le_tsum
          (fun n => (norm_pow_le D n).trans (pow_le_pow_left₀ (norm_nonneg _) hn _))
          (summable_norm_geometric_of_norm_lt_one hz)
          (summable_geometric_of_lt_one (by norm_num) (by norm_num))
      _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hp : (P - D) * T = P := calc
    _ = (P * (1 - D)) * T := by rw [mul_sub, mul_one, hD]
    _ = P := by rw [mul_assoc, hT, mul_one]
  have hh := h.mul_right T
  rw [hp] at hh
  refine hh.mono ?_
  rw [mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left hnorm ((norm_nonneg _).trans h.norm_le)

section Matrix

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Every finite-dimensional sum projection has a finite-cost decomposition. -/
theorem exists_splitBound_sumProjection (Q : ι → Matrix Ω Ω ℝ) (J : Finset ι)
    (hQ : ∀ i ∈ J, Q i * Q i = Q i) :
    ∃ C : ℝ, SplitBound Q J (sumProjection Q J) C := by
  let E := EuclideanSpace ℝ Ω
  let CLM := Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℝ)
  let V (i : J) := matrixRange (Q i)
  let S : (∀ i : J, V i) →ₗ[ℝ] E :=
    ∑ i : J, (V i).subtype ∘ₗ LinearMap.proj i
  have hS (v : ∀ i : J, V i) : S v = ∑ i : J, (v i : E) := by
    simp [S, LinearMap.sum_apply]
  have hSR (i : ι) (hi : i ∈ J) : matrixRange (Q i) ≤ LinearMap.range S := by
    intro v hv
    let i' : J := ⟨i, hi⟩
    refine ⟨Pi.single i' ⟨v, hv⟩, ?_⟩
    rw [hS, Finset.sum_eq_single i']
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  have hPR : matrixRange (sumProjection Q J) ≤ LinearMap.range S := by
    simp only [sumProjection, matrixRange_orthProj]
    exact iSup_le fun i => iSup_le fun hi => hSR i hi
  let P : E →ₗ[ℝ] E := (CLM (sumProjection Q J)).toLinearMap
  let P' : E →ₗ[ℝ] LinearMap.range S :=
    P.codRestrict (LinearMap.range S) fun x => hPR ⟨x, rfl⟩
  obtain ⟨R, hR⟩ :=
    S.rangeRestrict.exists_rightInverse_of_surjective S.range_rangeRestrict
  have hR' (x : E) : S (R (P' x)) = P x :=
    congrArg Subtype.val (LinearMap.congr_fun hR (P' x))
  let B (i : J) : Matrix Ω Ω ℝ :=
    CLM.symm (LinearMap.toContinuousLinearMap ((V i).subtype ∘ₗ LinearMap.proj i ∘ₗ R ∘ₗ P'))
  have hB (i : J) : CLM (B i) = LinearMap.toContinuousLinearMap
      ((V i).subtype ∘ₗ LinearMap.proj i ∘ₗ R ∘ₗ P') :=
    StarAlgEquiv.apply_symm_apply CLM _
  have hBQ (i : J) : Q i * B i = B i := by
    apply CLM.injective
    rw [map_mul]
    change CLM (Q i) * CLM (B i) = CLM (B i)
    rw [hB]
    ext1 x
    obtain ⟨y, hy⟩ := (R (P' x) i).property
    change CLM (Q i) (R (P' x) i : E) = (R (P' x) i : E)
    rw [← hy]
    change CLM (Q i) (CLM (Q i) y) = CLM (Q i) y
    simpa only [map_mul, mul_apply_eq_comp] using
      DFunLike.congr_fun (congrArg (fun A => CLM A) (hQ i i.property)) y
  have hsum : (∑ i : J, B i) = sumProjection Q J := by
    apply CLM.injective
    change CLM (∑ i : J, B i) = CLM (sumProjection Q J)
    rw [map_sum]
    ext1 x
    rw [sum_apply]
    change (∑ i : J, (CLM (B i)) x) = P x
    rw [← hR' x, hS]
    apply Finset.sum_congr rfl
    intro i _
    rw [hB]
    rfl
  let L (i : ι) : Matrix Ω Ω ℝ := if hi : i ∈ J then B ⟨i, hi⟩ else 0
  refine ⟨∑ i ∈ J, ‖L i‖, L, ?_, ?_, le_rfl⟩
  · intro i hi
    simpa [L, hi] using hBQ ⟨i, hi⟩
  · rw [← Finset.sum_attach]
    simpa [L] using hsum

end Matrix

end

end Sharing
