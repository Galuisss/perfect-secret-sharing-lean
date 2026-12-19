import Sharing.RowContraction
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.SpecificLimits.Normed

open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology
open Filter

namespace Sharing

noncomputable section

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [DecidableEq ι]

/-- Products of the specified finite family with exactly the given support. -/
def wordProducts (Q : ι → Matrix Ω Ω ℝ) (J : Finset ι) : Set (Matrix Ω Ω ℝ) :=
  {T | ∃ l : List ι, l.toFinset = J ∧ (l.map Q).prod = T}

/-- The norm closure of complete products of the projections in J. -/
def closedProducts (Q : ι → Matrix Ω Ω ℝ) (J : Finset ι) : Set (Matrix Ω Ω ℝ) :=
  closure (wordProducts Q J)

omit [Nonempty Ω] in
theorem wordProducts_nonempty (Q : ι → Matrix Ω Ω ℝ) (J : Finset ι) :
    (wordProducts Q J).Nonempty :=
  ⟨_, J.toList, Finset.toList_toFinset J, rfl⟩

omit [Nonempty Ω] in
theorem closedProducts_mul (Q : ι → Matrix Ω Ω ℝ) {J K : Finset ι}
    {A B : Matrix Ω Ω ℝ} (hA : A ∈ closedProducts Q J) (hB : B ∈ closedProducts Q K) :
    A * B ∈ closedProducts Q (J ∪ K) := by
  refine map_mem_closure₂ continuous_mul hA hB ?_
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact ⟨a ++ b, by simp [ha, hb], by simp⟩

omit [Nonempty Ω] in
theorem closedProducts_singleton (Q : ι → Matrix Ω Ω ℝ) (i : ι) :
    Q i ∈ closedProducts Q {i} :=
  subset_closure ⟨[i], by simp, by simp⟩

omit [DecidableEq ι] in
private theorem word_norm_le_one (Q : ι → Matrix Ω Ω ℝ) (hQ : ∀ i, ‖Q i‖ ≤ 1)
    (l : List ι) : ‖(l.map Q).prod‖ ≤ 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hQ i)).trans ih)

theorem closedProducts_norm_le_one (Q : ι → Matrix Ω Ω ℝ) (hQ : ∀ i, ‖Q i‖ ≤ 1)
    (J : Finset ι) {T : Matrix Ω Ω ℝ} (hT : T ∈ closedProducts Q J) : ‖T‖ ≤ 1 := by
  refine (closure_minimal ?_ (isClosed_le continuous_norm continuous_const)) hT
  rintro _ ⟨l, _, rfl⟩
  exact word_norm_le_one Q hQ l

theorem closedProducts_isCompact (Q : ι → Matrix Ω Ω ℝ) (hQ : ∀ i, ‖Q i‖ ≤ 1) (J : Finset ι) :
    IsCompact (closedProducts Q J) := by
  refine (isCompact_closedBall (0 : Matrix Ω Ω ℝ) 1).of_isClosed_subset isClosed_closure ?_
  intro T hT
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact closedProducts_norm_le_one Q hQ J hT

omit [Nonempty Ω] [DecidableEq ι] in
private theorem matrixRange_le_of_mem (Q : ι → Matrix Ω Ω ℝ)
    (J : Finset ι) {i : ι} (hi : i ∈ J) :
    intersectionRange Q J ≤ matrixRange (Q i) :=
  iInf_le_of_le i (iInf_le_of_le hi le_rfl)

omit [Nonempty Ω] in
theorem closedProducts_absorb (Q : ι → Matrix Ω Ω ℝ) (hQ : ∀ i, (Q i)ᵀ = Q i)
    (hQ' : ∀ i, Q i * Q i = Q i) (J : Finset ι) {T : Matrix Ω Ω ℝ}
    (hT : T ∈ closedProducts Q J) :
    T * orthProj (intersectionRange Q J) = orthProj (intersectionRange Q J) ∧
      orthProj (intersectionRange Q J) * T = orthProj (intersectionRange Q J) := by
  let W := orthProj (intersectionRange Q J)
  have hL (i) (hi : i ∈ J) : Q i * W = W := by
    have h := orthProj_mul_orthProj_of_le (matrixRange_le_of_mem Q J hi)
    rw [orthProj_eq_of_hermitian_idempotent (hQ i) (hQ' i)] at h
    exact h
  have hR (i) (hi : i ∈ J) : W * Q i = W := by
    simpa [Matrix.transpose_mul, hQ i, W] using congrArg Matrix.transpose (hL i hi)
  have hw (l : List ι) (hl : l.toFinset ⊆ J) :
      (l.map Q).prod * W = W ∧ W * (l.map Q).prod = W := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have hi : i ∈ J := hl (by simp)
      have hs : l.toFinset ⊆ J := fun j hj => hl (by simp [hj])
      simp only [List.map_cons, List.prod_cons]
      exact ⟨by rw [mul_assoc, (ih hs).1, hL i hi], by rw [← mul_assoc, hR i hi, (ih hs).2]⟩
  have hClosed : IsClosed {T | T * W = W ∧ W * T = W} :=
    (isClosed_eq (by fun_prop : Continuous fun T => T * W) continuous_const).inter
      (isClosed_eq (by fun_prop : Continuous fun T => W * T) continuous_const)
  refine (closure_minimal ?_ hClosed) hT
  rintro _ ⟨l, hl, rfl⟩
  exact hw l hl.le

private theorem list_last_new (l : List ι) (hl : l ≠ []) :
    ∃ (a b : List ι) (i : ι), l = a ++ i :: b ∧ i ∈ l.toFinset ∧
      b.toFinset = l.toFinset.erase i := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    by_cases hj : j ∈ l.toFinset
    · have hln : l ≠ [] := by rintro rfl; simp at hj
      obtain ⟨a, b, i, h, hi, hb⟩ := ih hln
      have hset : (j :: l).toFinset = l.toFinset := by simpa using hj
      refine ⟨j :: a, b, i, ?_, hset ▸ hi, ?_⟩
      · exact congrArg (List.cons j) h
      · rwa [hset]
    · refine ⟨[], l, j, rfl, by simp, ?_⟩
      simp [Finset.erase_insert hj]

theorem closedProducts_uniform_contraction (Q : ι → Matrix Ω Ω ℝ)
    (hQ : ∀ i, (Q i)ᵀ = Q i) (hQ' : ∀ i, Q i * Q i = Q i) (J : Finset ι) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ T ∈ closedProducts Q J, ‖T * orthProj (intersectionRange Q J)ᗮ‖ ≤ ρ := by
  have hn (i) : ‖Q i‖ ≤ 1 := by
    rw [← orthProj_eq_of_hermitian_idempotent (hQ i) (hQ' i)]
    exact orthProj_norm_le _
  induction J using Finset.strongInduction with
  | H J ih =>
    by_cases hJ : J.Nonempty
    · have hi (i) (hi : i ∈ J) : ∃ ρi : ℝ, 0 ≤ ρi ∧ ρi < 1 ∧
          ∀ T ∈ closedProducts Q (J.erase i), ‖Q i * T * orthProj (intersectionRange Q J)ᗮ‖ ≤ ρi := by
        obtain ⟨ρ, hρ, hρ', hsmall⟩ := ih (J.erase i) (Finset.erase_ssubset hi)
        let G := orthProj (intersectionRange Q J)ᗮ
        have hc : Continuous fun T => ‖Q i * T * G‖ := by fun_prop
        obtain ⟨T, hT, hmax⟩ := (closedProducts_isCompact Q hn _).exists_isMaxOn
          ((wordProducts_nonempty Q _).mono subset_closure) hc.continuousOn
        refine ⟨‖Q i * T * G‖, norm_nonneg _, ?_, fun S hS => hmax hS⟩
        have hW : intersectionRange Q J = intersectionRange Q (J.erase i) ⊓ matrixRange (Q i) := by
          conv_lhs => arg 2; rw [← Finset.insert_erase hi]
          exact intersectionRange_insert Q _ _
        have hAbs := closedProducts_absorb Q hQ hQ' (J.erase i) hT
        change ‖Q i * T * orthProj (intersectionRange Q J)ᗮ‖ < 1
        rw [← orthProj_eq_of_hermitian_idempotent (hQ i) (hQ' i), hW]
        exact norm_clip_matrix_mul_lt_one _ _ T hρ.le hρ' (closedProducts_norm_le_one Q hn _ hT)
          hAbs.1 hAbs.2 (hsmall T hT)
      let ρ (i : J) : ℝ := Classical.choose (hi i i.property)
      have hρ (i : J) := Classical.choose_spec (hi i i.property)
      obtain ⟨i, _, hiMax⟩ := Finset.exists_max_image (Finset.univ : Finset J) ρ
        (Finset.univ_nonempty_iff.mpr (Finset.nonempty_coe_sort.mpr hJ))
      let r := max (1/2 : ℝ) (ρ i)
      refine ⟨r, lt_max_of_lt_left (by norm_num), max_lt (by norm_num) (hρ i).2.1, ?_⟩
      intro T hT
      let G := orthProj (intersectionRange Q J)ᗮ
      have hClosed : IsClosed {T | ‖T * G‖ ≤ r} := isClosed_le (by fun_prop) continuous_const
      refine (closure_minimal ?_ hClosed) hT
      rintro _ ⟨l, hl, rfl⟩
      have hln : l ≠ [] := by rintro rfl; simp at hl; simp [← hl] at hJ
      obtain ⟨a, b, k, hl', hk, hb⟩ := list_last_new l hln
      have hb' : (b.map Q).prod ∈ closedProducts Q (J.erase k) :=
        subset_closure ⟨b, hb.trans (congrArg (fun x => x.erase k) hl), rfl⟩
      let k' : J := ⟨k, hl ▸ hk⟩
      change ‖(l.map Q).prod * G‖ ≤ r
      rw [hl']
      simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons, mul_assoc]
      rw [← mul_assoc (Q k)]
      calc
        _ ≤ ‖(a.map Q).prod‖ * ‖Q k * (b.map Q).prod * G‖ := norm_mul_le _ _
        _ ≤ 1 * ρ k' := mul_le_mul (word_norm_le_one Q hn a)
          ((hρ k').2.2 _ hb') (norm_nonneg _) zero_le_one
        _ ≤ r := by rw [one_mul]; exact (hiMax k' (Finset.mem_univ _)).trans (le_max_right _ _)
    · have he : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
      subst J
      refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      simp [intersectionRange, orthProj_bot]

/-- Alternating products converge to the projection onto their common range. -/
theorem intersectionProjection_mem_closedProducts (Q : ι → Matrix Ω Ω ℝ)
    (hQ : ∀ i, (Q i)ᵀ = Q i) (hQ' : ∀ i, Q i * Q i = Q i) (J : Finset ι) :
    orthProj (intersectionRange Q J) ∈ closedProducts Q J := by
  obtain ⟨T, hT⟩ := wordProducts_nonempty Q J
  have hT' : T ∈ closedProducts Q J := subset_closure hT
  let W := orthProj (intersectionRange Q J)
  let G := orthProj (intersectionRange Q J)ᗮ
  let S := T * G
  obtain ⟨ρ, _, hρ, hc⟩ := closedProducts_uniform_contraction Q hQ hQ' J
  have hS : ‖S‖ < 1 := (hc T hT').trans_lt hρ
  obtain ⟨habL, habR⟩ := closedProducts_absorb Q hQ hQ' J hT'
  have hG : G = 1 - W := orthProj_compl _
  have hdecomp : T = W + S := by
    rw [show S = T * G from rfl, hG, mul_sub, mul_one]
    change T = W + (T - T * W)
    rw [habL]
    abel
  have hWS : W * S = 0 := by
    rw [show S = T * G from rfl, ← mul_assoc, show W * T = W from habR, hG,
      mul_sub, mul_one, orthProj_mul_self, sub_self]
  have hp : ∀ n : ℕ, T ^ (n + 1) = W + S ^ (n + 1) := by
    intro n
    induction n with
    | zero => simpa using hdecomp
    | succ n ih =>
      have hh : T * S ^ (n + 1) = S ^ (n + 1 + 1) := calc
        _ = (W + S) * (S * S ^ n) := by rw [← hdecomp, ← pow_succ']
        _ = S * (S * S ^ n) := by rw [add_mul, ← mul_assoc W S, hWS, zero_mul, zero_add]
        _ = _ := by rw [← pow_succ', ← pow_succ']
      rw [pow_succ' T (n + 1), ih, mul_add, show T * W = W from habL, hh]
  have hlim : Tendsto (fun n : ℕ => T ^ (n + 1)) atTop (𝓝 W) := by
    simp only [hp]
    have hs := (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hS)
    simpa using hs.const_add W
  refine isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  change T ^ (n + 1) ∈ closedProducts Q J
  induction n with
  | zero => simpa using hT'
  | succ n ih => simpa only [pow_succ, Finset.union_idempotent] using closedProducts_mul Q ih hT'

end

end Sharing
