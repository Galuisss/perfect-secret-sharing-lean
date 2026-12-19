import Sharing.RowSpec
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Hermitian

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Sharing

noncomputable section

variable {Ω Υ 𝒳 κ : Type*} [Fintype Ω] [Fintype κ]
variable [DecidableEq κ] [DecidableEq Ω] [DecidableEq Υ] [DecidableEq 𝒳]

/-- Row mass on a prescribed observation fiber. -/
def fiberMass (X : Ω → 𝒳) (A : Matrix Ω Ω ℝ) (z : Ω) (x : 𝒳) : ℝ :=
  ∑ y, if X y = x then A z y else 0

/-- The stochastic matrices whose rows assign at most α to each X-fiber. -/
def GoodRows (X : Ω → 𝒳) (α : ℝ) (A : Matrix Ω Ω ℝ) : Prop :=
  (∀ z y, 0 ≤ A z y) ∧ (∀ z, ∑ y, A z y = 1) ∧ ∀ z x, fiberMass X A z x ≤ α

omit [DecidableEq Ω] in
theorem GoodRows.mul {X : Ω → 𝒳} {α : ℝ} {A B : Matrix Ω Ω ℝ}
    (hA : GoodRows X α A) (hB : GoodRows X α B) :
    GoodRows X α (A * B) := by
  have h : ∀ z (f : Ω → ℝ),
      ∑ y, (A * B) z y * f y = ∑ k, A z k * (∑ y, B k y * f y) := by
    intro z f
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  refine ⟨fun z y => Finset.sum_nonneg fun k _ => mul_nonneg (hA.1 z k) (hB.1 k y), ?_, ?_⟩
  · intro z
    simpa [hB.2.1, hA.2.1] using h z (fun _ => 1)
  · intro z x
    have h' : fiberMass X (A * B) z x = ∑ k, A z k * fiberMass X B k x := by
      simp only [fiberMass]
      simpa only [mul_ite, mul_one, mul_zero] using h z (fun y => if X y = x then 1 else 0)
    rw [h']
    calc
      _ ≤ ∑ k, A z k * α := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hB.2.2 k x) (hA.1 z k)
      _ = α := by rw [← Finset.sum_mul, hA.2.1, one_mul]

/-- The sum of the weights of the observation fiber through z. -/
def fiberWeight (w : Ω → ℝ) (U : Ω → Υ) (z : Ω) : ℝ :=
  ∑ x, if U z = U x then w x else 0

omit [DecidableEq Ω] in
theorem fiberWeight_pos {w : Ω → ℝ} (hw : ∀ x, 0 < w x) (U : Ω → Υ) (z : Ω) :
    0 < fiberWeight w U z := by
  unfold fiberWeight
  calc
    0 < w z := hw z
    _ = (if U z = U z then w z else 0) := by simp
    _ ≤ _ := Finset.single_le_sum (s := Finset.univ) (f := fun x => if U z = U x then w x else 0) (fun i _ => by split <;> have := hw i <;> positivity)
      (Finset.mem_univ z)

omit [DecidableEq Ω] in
theorem fiberWeight_eq {w : Ω → ℝ} {U : Ω → Υ} {z k : Ω} (h : U z = U k) :
    fiberWeight w U z = fiberWeight w U k := by simp [fiberWeight, h]

omit [DecidableEq Ω] in
theorem conditionalMatrix_eq (w : Ω → ℝ) (U : Ω → Υ) (z y : Ω) :
    conditionalMatrix w U z y = (if U z = U y then w y else 0) / fiberWeight w U z := by
  by_cases h : U z = U y <;> simp [conditionalMatrix, fiberWeight, h]

omit [DecidableEq Ω] in
theorem conditionalMatrix_nonneg {w : Ω → ℝ} (hw : ∀ x, 0 < w x) (U : Ω → Υ) (z y : Ω) :
    0 ≤ conditionalMatrix w U z y := by
  rw [conditionalMatrix_eq]
  exact div_nonneg (by split <;> have := hw y <;> positivity) (fiberWeight_pos hw U z).le

omit [DecidableEq Ω] in
theorem conditionalMatrix_sum {w : Ω → ℝ} (hw : ∀ x, 0 < w x) (U : Ω → Υ) (z : Ω) :
    ∑ y, conditionalMatrix w U z y = 1 := by
  simp only [conditionalMatrix_eq, ← Finset.sum_div]
  exact div_self (fiberWeight_pos hw U z).ne'

omit [DecidableEq Ω] in
theorem goodRows_conditionalMatrix {w : Ω → ℝ} (hw : ∀ x, 0 < w x) (U : Ω → Υ)
    (X : Ω → 𝒳) (α : ℝ)
    (h : ∀ z x, fiberMass X (conditionalMatrix w U) z x ≤ α) :
    GoodRows X α (conditionalMatrix w U) :=
  ⟨conditionalMatrix_nonneg hw U, conditionalMatrix_sum hw U, h⟩

omit [DecidableEq Ω] in
theorem conditionalMatrix_idempotent {w : Ω → ℝ} (hw : ∀ x, 0 < w x) (U : Ω → Υ) :
    conditionalMatrix w U * conditionalMatrix w U = conditionalMatrix w U := by
  ext z y
  rw [Matrix.mul_apply]
  calc
    ∑ k, conditionalMatrix w U z k * conditionalMatrix w U k y
      = ∑ k, conditionalMatrix w U z k * conditionalMatrix w U z y := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases h : U z = U k
        · simp [conditionalMatrix, h]
        · simp [conditionalMatrix, h]
    _ = _ := by rw [← Finset.sum_mul, conditionalMatrix_sum hw U, one_mul]

omit [DecidableEq Ω] in
theorem conditionalMatrix_balance (w : Ω → ℝ) (U : Ω → Υ) (z y : Ω) :
    w z * conditionalMatrix w U z y = w y * conditionalMatrix w U y z := by
  by_cases h : U z = U y
  · simp only [conditionalMatrix_eq, h, ite_true, ← fiberWeight_eq (w := w) h]
    ring
  · simp [conditionalMatrix, h, Ne.symm h]

/-- The product matrix with possibly different factors on each coordinate. -/
def tensorFamily (A : κ → Matrix Ω Ω ℝ) : Matrix (κ → Ω) (κ → Ω) ℝ :=
  fun z y => ∏ j, A j (z j) (y j)

omit [Fintype Ω] [DecidableEq Ω] in
theorem tensorMatrix_eq_tensorFamily (m : ℕ) (A : Matrix Ω Ω ℝ) :
    tensorMatrix m A = tensorFamily (fun _ : Fin m => A) := rfl

omit [DecidableEq Ω] in
theorem tensorFamily_mul (A B : κ → Matrix Ω Ω ℝ) :
    tensorFamily A * tensorFamily B = tensorFamily (fun j => A j * B j) := by
  classical
  ext z y
  simp only [Matrix.mul_apply, tensorFamily, ← Finset.prod_mul_distrib, Fintype.prod_sum]

omit [Fintype Ω] [DecidableEq κ] in
theorem tensorFamily_one :
    tensorFamily (fun _ : κ => (1 : Matrix Ω Ω ℝ)) = 1 := by
  classical
  ext z y
  have hz : z = y ↔ ∀ j, z j = y j := funext_iff
  simp only [tensorFamily, Matrix.one_apply]
  split_ifs with h
  · subst y
    simp
  · obtain ⟨j, hj⟩ := not_forall.mp (mt hz.mpr h)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

omit [Fintype Ω] [DecidableEq κ] [DecidableEq Ω] in
theorem tensorFamily_transpose (A : κ → Matrix Ω Ω ℝ) :
    (tensorFamily A)ᵀ = tensorFamily (fun j => (A j)ᵀ) := rfl

omit [DecidableEq Ω] in
theorem tensorFamily_rowSum (A : κ → Matrix Ω Ω ℝ) (z : κ → Ω) :
    ∑ y, tensorFamily A z y = ∏ j, ∑ y, A j (z j) y :=
  (Fintype.prod_sum _).symm

omit [DecidableEq Ω] in
theorem tensorFamily_fiberMass (X : Ω → 𝒳) (A : κ → Matrix Ω Ω ℝ)
    (z : κ → Ω) (x : κ → 𝒳) :
    fiberMass (fun y j => X (y j)) (tensorFamily A) z x = ∏ j, fiberMass X (A j) (z j) (x j) := by
  classical
  simp only [fiberMass, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : (fun j => X (y j)) = x
  · simp [tensorFamily, congrFun h]
  · obtain ⟨j,hj⟩ := not_forall.mp (mt funext h)
    rw [ite_eq_right h]
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm

omit [DecidableEq Ω] in
theorem goodRows_tensorFamily {A : κ → Matrix Ω Ω ℝ} {X : Ω → 𝒳} {α : ℝ}
    (hA : ∀ j, GoodRows X α (A j)) :
    GoodRows (fun (z : κ → Ω) j => X (z j)) (α ^ Fintype.card κ) (tensorFamily A) := by
  classical
  refine ⟨fun z y => Finset.prod_nonneg fun j _ => (hA j).1 _ _, ?_, ?_⟩
  · intro z
    simp only [tensorFamily_rowSum, fun j => (hA j).2.1 (z j), Finset.prod_const_one]
  · intro z x
    rw [tensorFamily_fiberMass, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun y _ => by
      split <;> first | exact (hA j).1 _ _ | exact le_rfl) (fun j _ => (hA j).2.2 _ _)

end

end Sharing
