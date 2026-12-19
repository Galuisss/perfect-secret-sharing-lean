import Sharing.RowProjection
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Sharing

noncomputable section

variable {ι E : Type*} [DecidableEq ι] [AddCommGroup E]

/-- Alternating difference on the Boolean lattice of index sets. -/
def mobiusDifference (f : Finset ι → E) (J : Finset ι) : E :=
  ∑ S ∈ J.powerset, ((-1 : ℤ) ^ (J.card - S.card)) • f S

omit [DecidableEq ι] in
@[simp] theorem mobiusDifference_empty (f : Finset ι → E) : mobiusDifference f ∅ = f ∅ := by
  simp [mobiusDifference]

theorem mobiusDifference_insert (f : Finset ι → E) {J : Finset ι} {i : ι} (hi : i ∉ J) :
    mobiusDifference f (insert i J) =
      mobiusDifference (fun S => f (insert i S) - f S) J := by
  have hiS : ∀ S ∈ J.powerset, i ∉ S := fun _ hS h => hi (Finset.mem_powerset.mp hS h)
  have hc : ∀ S ∈ J.powerset, S.card ≤ J.card :=
    fun _ hS => Finset.card_le_card (Finset.mem_powerset.mp hS)
  rw [mobiusDifference, Finset.sum_powerset_insert hi, mobiusDifference]
  simp only [zsmul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ S ∈ J.powerset, (-1 : ℤ) ^ ((insert i J).card - S.card) • f S) =
      -∑ S ∈ J.powerset, (-1 : ℤ) ^ (J.card - S.card) • f S := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.card_insert_of_notMem hi, show J.card + 1 - S.card = J.card - S.card + 1 by have := hc S hS; omega,
      pow_succ, mul_neg_one, neg_zsmul]
  have h2 : (∑ S ∈ J.powerset, (-1 : ℤ) ^ ((insert i J).card - (insert i S).card) • f (insert i S)) =
      ∑ S ∈ J.powerset, (-1 : ℤ) ^ (J.card - S.card) • f (insert i S) := by
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem (hiS S hS), Nat.add_sub_add_right]
  rw [h1, h2, sub_eq_add_neg, add_comm]

theorem sum_mobiusDifference (f : Finset ι → E) (J : Finset ι) :
    ∑ S ∈ J.powerset, mobiusDifference f S = f J := by
  induction J using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i J hi ih =>
    rw [Finset.sum_powerset_insert hi, ih f]
    calc
      _ = f J + ∑ S ∈ J.powerset, mobiusDifference (fun T => f (insert i T) - f T) S := by
        congr 1
        refine Finset.sum_congr rfl fun S hS => ?_
        exact mobiusDifference_insert _ (fun h => hi (Finset.mem_powerset.mp hS h))
      _ = f (insert i J) := by rw [ih]; abel

omit [DecidableEq ι] in
theorem mobiusDifference_congr {f g : Finset ι → E} {J : Finset ι}
    (h : ∀ S ⊆ J, f S = g S) : mobiusDifference f J = mobiusDifference g J :=
  Finset.sum_congr rfl fun S hS => by rw [h S (Finset.mem_powerset.mp hS)]

theorem mobiusDifference_const {c : E} {J : Finset ι} (h : J.Nonempty) :
    mobiusDifference (fun _ => c) J = 0 := by
  obtain ⟨i, hi⟩ := h
  conv_lhs => arg 2; rw [← Finset.insert_erase hi]
  rw [mobiusDifference_insert _ (Finset.notMem_erase _ _)]
  simp [mobiusDifference]

section Matrix

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The alternating difference of projections onto sums of the specified ranges. -/
def projectionDifference (A : ι → Matrix Ω Ω ℝ) (J : Finset ι) : Matrix Ω Ω ℝ :=
  mobiusDifference (sumProjection A) J

omit [DecidableEq ι] in
theorem projectionDifference_transpose (A : ι → Matrix Ω Ω ℝ) (J : Finset ι) :
    (projectionDifference A J)ᵀ = projectionDifference A J := by
  change Matrix.transposeAddEquiv Ω Ω ℝ (projectionDifference A J) = _
  simp only [projectionDifference, mobiusDifference, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1
  exact sumProjection_transpose A S

omit [DecidableEq ι] in
theorem projectionDifference_mul_sumProjection (A : ι → Matrix Ω Ω ℝ)
    (J : Finset ι) : projectionDifference A J * sumProjection A J = projectionDifference A J := by
  unfold projectionDifference mobiusDifference
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun S hS => by
    rw [smul_mul_assoc, sumProjection_mul_of_subset' A (Finset.mem_powerset.mp hS)]

omit [DecidableEq ι] in
theorem sumProjection_mul_projectionDifference (A : ι → Matrix Ω Ω ℝ)
    (J : Finset ι) : sumProjection A J * projectionDifference A J = projectionDifference A J := by
  simpa [Matrix.transpose_mul, projectionDifference_transpose, sumProjection_transpose] using
    congrArg Matrix.transpose (projectionDifference_mul_sumProjection A J)

theorem projectionDifference_insert_mul (A : ι → Matrix Ω Ω ℝ) {J : Finset ι}
    {i : ι} (hi : i ∉ J) (hJ : J.Nonempty) :
    projectionDifference A (insert i J) * A i = -(projectionDifference A J * A i) := by
  have h : ∀ S : Finset ι, sumProjection A (insert i S) * A i = A i :=
    fun S => sumProjection_mul_term A (Finset.mem_insert_self _ _)
  unfold projectionDifference
  rw [mobiusDifference_insert _ hi]
  have hmul (f : Finset ι → Matrix Ω Ω ℝ) :
      mobiusDifference f J * A i = mobiusDifference (fun S => f S * A i) J := by
    simp only [mobiusDifference, Finset.sum_mul, smul_mul_assoc]
  rw [hmul, hmul]
  simp only [sub_mul, h]
  simp only [mobiusDifference, zsmul_sub, Finset.sum_sub_distrib]
  rw [show (∑ S ∈ J.powerset, (-1 : ℤ) ^ (J.card - S.card) • A i) = 0 from
    mobiusDifference_const hJ, zero_sub]

theorem projectionDifference_cancel (A : ι → Matrix Ω Ω ℝ) {J : Finset ι}
    {i : ι} (hi : i ∈ J) (hJ : 1 < J.card) :
    projectionDifference A J * A i = -(projectionDifference A (J.erase i) * A i) := by
  conv_lhs => arg 1; arg 2; rw [← Finset.insert_erase hi]
  exact projectionDifference_insert_mul A (Finset.notMem_erase _ _) <|
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi]; omega)

omit [DecidableEq ι] in
theorem projectionDifference_telescoping (A : ι → Matrix Ω Ω ℝ)
    (J : Finset ι) (L : ℕ) :
    projectionDifference A J =
      (∑ j ∈ Finset.range L, projectionDifference A J ^ (j + 1) *
        (sumProjection A J - projectionDifference A J)) + projectionDifference A J ^ (L + 1) := by
  let D := projectionDifference A J
  let P := sumProjection A J
  have h : ∀ j : ℕ, D ^ (j + 1) * P = D ^ (j + 1) := by
    intro j
    rw [pow_succ, mul_assoc, projectionDifference_mul_sumProjection]
  induction L with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_assoc, mul_sub, h, ← pow_succ, sub_add_cancel]
    exact ih

end Matrix

end

end Sharing
