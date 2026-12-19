import Sharing.RowTail

open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology
open Filter

namespace Sharing

noncomputable section

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [DecidableEq ι]

omit [Nonempty Ω] in
theorem singleton_tensor_expansion {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Q : ι → Matrix Ω Ω ℝ) (i : ι) (hQ : Q i * Q i = Q i) (B : ℝ) :
    HasExpansion Q B (· = {i}) (tensorPower κ (Q i)) 1 := by
  have hm : termMatrix (∅ : Finset κ) (tensorPower (∅ : Finset κ) (Q i)) (Q i) =
      tensorPower κ (Q i) :=
    blockMatrix_tensorFamily (∅ : Finset κ) (fun _ => Q i)
  let a : ProjectionTerm (κ := κ) Q :=
    { E := ∅
      exceptional := tensorPower (∅ : Finset κ) (Q i)
      ordinary := Q i
      support := {i}
      index := i
      index_mem := Finset.mem_singleton_self _
      ordinary_mem := closedProducts_singleton Q i
      range := by rw [hm]; exact tensorPower_idempotent hQ }
  have h := HasExpansion.single B (allowed := (· = {i})) a (by rfl)
  have ha : a.matrix = tensorPower κ (Q i) := hm
  have hc : a.cost B = ‖tensorPower (∅ : Finset κ) (Q i)‖ := by
    simp [ProjectionTerm.cost, a]
  rw [ha, hc] at h
  refine h.mono (fun _ h => h) ?_
  simpa using tensorPower_norm_le (κ := (∅ : Finset κ)) (Q i)

theorem exp_mul_tensor_term {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Q : ι → Matrix Ω Ω ℝ} {B : ℝ} {J : Finset ι}
    (hB : 1 ≤ B) (hQ : ∀ i, ‖Q i‖ ≤ 1)
    (hJ : 1 < J.card) (h : ∀ i ∈ J,
      HasExpansion Q B (· = J.erase i) (projectionDifference (tensorPower κ ∘ Q) (J.erase i)) C)
    (a : ProjectionTerm (κ := κ) Q) (ha : a.support ⊆ J) :
    HasExpansion Q B (· = J) (projectionDifference (tensorPower κ ∘ Q) J * a.matrix)
      (C * a.cost B) := by
  have hm := h a.index (ha a.index_mem)
  have hu : J.erase a.index ∪ a.support = J := by
    apply Finset.Subset.antisymm (Finset.union_subset (Finset.erase_subset _ _) ha)
    intro i hi
    by_cases e : i = a.index
    · exact Finset.mem_union_right _ (by simpa only [e] using a.index_mem)
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e, hi⟩)
  have h' := hm.mul_term hB hQ a (allowed' := (· = J)) (fun S e => e.symm ▸ hu)
  have hx : (tensorPower κ ∘ Q) a.index * a.matrix = a.matrix := a.range
  have he : projectionDifference (tensorPower κ ∘ Q) J * a.matrix =
      -(projectionDifference (tensorPower κ ∘ Q) (J.erase a.index) * a.matrix) := by
    calc
      _ = projectionDifference (tensorPower κ ∘ Q) J *
          ((tensorPower κ ∘ Q) a.index * a.matrix) := by rw [hx]
      _ = _ := by rw [← mul_assoc, projectionDifference_cancel _ (ha a.index_mem) hJ,
        neg_mul, mul_assoc, hx]
  rw [he]
  exact h'.neg

theorem difference_mul_letter_expansion {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Q : ι → Matrix Ω Ω ℝ} {B C : ℝ} {J : Finset ι}
    (hB : 1 ≤ B) (hn : ∀ i, ‖Q i‖ ≤ 1) (hQ : ∀ i, Q i * Q i = Q i)
    (hJ : 1 < J.card) (h : ∀ i ∈ J,
      HasExpansion Q B (· = J.erase i) (projectionDifference (tensorPower κ ∘ Q) (J.erase i)) C)
    {i : ι} (hi : i ∈ J) (hC : 0 ≤ C) :
    HasExpansion Q B (· = J) (projectionDifference (tensorPower κ ∘ Q) J * tensorPower κ (Q i)) C := by
  have ht := singleton_tensor_expansion (κ := κ) Q i (hQ i) B
  let D := projectionDifference (tensorPower κ ∘ Q) J
  let S : Matrix (κ → Ω) (κ → Ω) ℝ →+ Matrix (κ → Ω) (κ → Ω) ℝ :=
    { toFun := fun A => D * A, map_zero' := mul_zero _, map_add' := fun A A' => mul_add _ _ _ }
  have hq := ht.linear S hC fun a ha => exp_mul_tensor_term hB hn hJ h a
    (fun j hj => by
      have e := Finset.mem_singleton.mp (ha ▸ hj)
      simpa [e] using hi)
  simpa only [S, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mul_one, D] using hq

omit [Nonempty Ω] in
theorem expanded_remainder {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Q : ι → Matrix Ω Ω ℝ} {B C : ℝ} {J : Finset ι} (hC : 0 ≤ C)
    (h : ∀ S ⊂ J,
      HasExpansion Q B (· = S) (projectionDifference (tensorPower κ ∘ Q) S) C) :
    HasExpansion Q B (· ⊆ J)
      (sumProjection (tensorPower κ ∘ Q) J - projectionDifference (tensorPower κ ∘ Q) J)
      ((2 : ℝ) ^ J.card * C) := by
  rw [projectionDifference_remainder]
  refine (HasExpansion.sum (J.powerset.erase J) _ (fun _ => C) fun S hS => ?_).mono (fun _ h => h) ?_
  · have hSJ : S ⊆ J := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)
    have hS' : S ⊂ J := Finset.ssubset_iff_subset_ne.mpr ⟨hSJ, Finset.ne_of_mem_erase hS⟩
    exact (h S hS').mono (by rintro _ rfl; exact hSJ) le_rfl
  · rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hC
    have h : (J.powerset.erase J).card ≤ 2 ^ J.card := by
      rw [← Finset.card_powerset]
      exact Finset.card_erase_le
    exact_mod_cast h

theorem expanded_remainder_power {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Q : ι → Matrix Ω Ω ℝ} {B C C' : ℝ} {J : Finset ι}
    (hB : 1 ≤ B) (hn : ∀ i, ‖Q i‖ ≤ 1) (hJ : 1 < J.card)
    (h : ∀ i ∈ J,
      HasExpansion Q B (· = J.erase i) (projectionDifference (tensorPower κ ∘ Q) (J.erase i)) C)
    (hC : 0 ≤ C)
    (F : Matrix (κ → Ω) (κ → Ω) ℝ)
    (hF : HasExpansion Q B (· ⊆ J) F C') (k : ℕ) :
    HasExpansion Q B (· = J) (projectionDifference (tensorPower κ ∘ Q) J ^ (k+1) * F)
      (C ^ (k+1) * C') := by
  let D := projectionDifference (tensorPower κ ∘ Q) J
  let S : Matrix (κ → Ω) (κ → Ω) ℝ →+ Matrix (κ → Ω) (κ → Ω) ℝ :=
    { toFun := fun A => D * A, map_zero' := mul_zero _, map_add' := fun A A' => mul_add _ _ _ }
  induction k with
  | zero =>
    simp only [zero_add, pow_one]
    exact hF.linear S hC fun a ha => exp_mul_tensor_term hB hn hJ h a ha
  | succ k ih =>
    change HasExpansion Q B (· = J) (D ^ (k + 1 + 1) * F) (C ^ (k + 1 + 1) * C')
    rw [pow_succ' D (k + 1), mul_assoc, pow_succ' C (k + 1), mul_assoc]
    exact ih.linear S hC fun a ha => exp_mul_tensor_term hB hn hJ h a (ha ▸ Finset.Subset.rfl)

omit [Nonempty Ω] in
/-- Finite choices of constants for the proper subsets can be made uniform. -/
theorem proper_expansion_uniform
    {Q : ι → Matrix Ω Ω ℝ} {B b : ℝ} (hb : 0 ≤ b) (J : Finset ι)
    (h : ∀ S ⊂ J, ∃ K : ℝ, 0 < K ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ],
      HasExpansion Q B (· = S) (projectionDifference (tensorPower κ ∘ Q) S) (K * b ^ Fintype.card κ)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ], ∀ S ⊂ J,
      HasExpansion Q B (· = S) (projectionDifference (tensorPower κ ∘ Q) S) (K * b ^ Fintype.card κ) := by
  let W := J.powerset.erase J
  have hS (S : W) : (S : Finset ι) ⊂ J :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.mem_powerset.mp (Finset.mem_of_mem_erase S.property), Finset.ne_of_mem_erase S.property⟩
  let C (S : W) := Classical.choose (h S (hS S))
  have hC (S : W) := Classical.choose_spec (h S (hS S))
  let K := 1 + ∑ S : W, C S
  have hK : 1 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun S _ => (hC S).1.le)
  refine ⟨K, hK, ?_⟩
  intro κ _ _ S hSJ
  let S' : W := ⟨S, Finset.mem_erase.mpr ⟨hSJ.ne, Finset.mem_powerset.mpr hSJ.le⟩⟩
  refine ((hC S').2 κ).mono (fun _ h => h) (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hb _))
  exact (Finset.single_le_sum (s := Finset.univ) (f := C)
    (fun T _ => (hC T).1.le) (Finset.mem_univ S')).trans (le_add_of_nonneg_left zero_le_one)

end

end Sharing
