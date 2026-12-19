import Sharing.RowTensor
import Sharing.RowProducts
import Sharing.RowWeighted

open scoped BigOperators Matrix Matrix.Norms.L2Operator Kronecker

namespace Sharing

noncomputable section

variable {Ω ι κ : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A common matrix on all nonexceptional positions. -/
def termMatrix (E : Finset κ) (A : Matrix (E → Ω) (E → Ω) ℝ)
    (T : Matrix Ω Ω ℝ) : Matrix (κ → Ω) (κ → Ω) ℝ :=
  blockMatrix E A (tensorFamily fun _ => T)

private def includedIndex {E F : Finset κ} (h : E ⊆ F) :
    {j : F // (j : κ) ∈ E} ≃ E where
  toFun j := ⟨j.val.val, j.property⟩
  invFun j := ⟨⟨j.val, h j.property⟩, j.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Separate the positions in E from the other positions in a word indexed by F. -/
private def splitIncluded {E F : Finset κ} (h : E ⊆ F) :
    (F → Ω) ≃ (E → Ω) × ({j : F // (j : κ) ∉ E} → Ω) :=
  (Equiv.piEquivPiSubtypeProd (fun j : F => (j : κ) ∈ E) (fun _ => Ω)).trans
    (Equiv.prodCongr (Equiv.piCongrLeft (fun _ : E => Ω) (includedIndex h)) (Equiv.refl _))

/-- Treat additional coordinates as exceptional by tensoring their usual factors into A. -/
def enlargeExceptional {E F : Finset κ} (h : E ⊆ F)
    (A : Matrix (E → Ω) (E → Ω) ℝ) (T : Matrix Ω Ω ℝ) : Matrix (F → Ω) (F → Ω) ℝ :=
  Matrix.reindex (splitIncluded h).symm (splitIncluded h).symm
    (A ⊗ₖ tensorFamily (fun _ : {j : F // (j : κ) ∉ E} => T))

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [Fintype κ] in
theorem enlargeExceptional_apply {E F : Finset κ} (h : E ⊆ F)
    (A : Matrix (E → Ω) (E → Ω) ℝ) (T : Matrix Ω Ω ℝ) (z y : F → Ω) :
    enlargeExceptional h A T z y =
      A (fun j => z ⟨j.val, h j.property⟩) (fun j => y ⟨j.val, h j.property⟩) *
        ∏ j : {j : F // (j : κ) ∉ E}, T (z j.val) (y j.val) := by
  rfl

omit [Nonempty Ω] [Fintype κ] in
theorem enlargeExceptional_norm_le {E F : Finset κ} (h : E ⊆ F)
    (A : Matrix (E → Ω) (E → Ω) ℝ) {T : Matrix Ω Ω ℝ} (hT : ‖T‖ ≤ 1) :
    ‖enlargeExceptional h A T‖ ≤ ‖A‖ := by
  rw [enlargeExceptional, norm_matrix_reindex]
  refine (norm_kronecker_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left ((tensorFamily_norm_le _).trans ?_) (norm_nonneg _)).trans_eq
    (mul_one _)
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg T) fun _ _ => hT

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] in
theorem termMatrix_enlargeExceptional {E F : Finset κ} (h : E ⊆ F)
    (A : Matrix (E → Ω) (E → Ω) ℝ) (T : Matrix Ω Ω ℝ) :
    termMatrix F (enlargeExceptional h A T) T = termMatrix E A T := by
  ext z y
  simp only [termMatrix, blockMatrix_apply, enlargeExceptional_apply, tensorFamily, mul_assoc]
  congr 1
  let e₁ : {j : F // (j : κ) ∉ E} ≃ {j : {i : κ // i ∉ E} // (j : κ) ∈ F} :=
    ⟨fun j => ⟨⟨j.val.val, j.property⟩, j.val.property⟩,
     fun j => ⟨⟨j.val.val, j.property⟩, j.val.property⟩, fun _ => rfl, fun _ => rfl⟩
  let e₂ : {j : κ // j ∉ F} ≃ {j : {i : κ // i ∉ E} // (j : κ) ∉ F} :=
    ⟨fun j => ⟨⟨j.val, fun hj => j.property (h hj)⟩, j.property⟩,
     fun j => ⟨j.val.val, j.property⟩, fun _ => rfl, fun _ => rfl⟩
  have he₁ := Fintype.prod_equiv e₁ (fun j => T (z j.val.val) (y j.val.val))
    (fun j => T (z j.val.val) (y j.val.val)) fun _ => rfl
  have he₂ := Fintype.prod_equiv e₂ (fun j => T (z j.val) (y j.val))
    (fun j => T (z j.val.val) (y j.val.val)) fun _ => rfl
  rw [he₁, he₂]
  exact Fintype.prod_subtype_mul_prod_subtype (fun j : {i : κ // i ∉ E} => (j : κ) ∈ F)
    (fun j => T (z j.val) (y j.val))

omit [Nonempty Ω] in
theorem termMatrix_mul_same (E : Finset κ) (A B : Matrix (E → Ω) (E → Ω) ℝ)
    (T S : Matrix Ω Ω ℝ) :
    termMatrix E A T * termMatrix E B S = termMatrix E (A * B) (T * S) := by
  simp only [termMatrix, blockMatrix_mul, tensorFamily_mul]

omit [Nonempty Ω] in
theorem termMatrix_mul (E F : Finset κ) (A : Matrix (E → Ω) (E → Ω) ℝ)
    (B : Matrix (F → Ω) (F → Ω) ℝ) (T S : Matrix Ω Ω ℝ) :
    termMatrix E A T * termMatrix F B S =
      termMatrix (E ∪ F)
        (enlargeExceptional Finset.subset_union_left A T *
          enlargeExceptional Finset.subset_union_right B S) (T * S) := by
  conv_lhs =>
    arg 1
    rw [← termMatrix_enlargeExceptional (F := E ∪ F) Finset.subset_union_left]
  conv_lhs =>
    arg 2
    rw [← termMatrix_enlargeExceptional (F := E ∪ F) Finset.subset_union_right]
  exact termMatrix_mul_same _ _ _ _ _

omit [Nonempty Ω] in
theorem termMatrix_norm_le (E : Finset κ) (A : Matrix (E → Ω) (E → Ω) ℝ) (T : Matrix Ω Ω ℝ) :
    ‖termMatrix E A T‖ ≤ ‖A‖ * ‖T‖ ^ (Fintype.card κ - E.card) := by
  have hCard : Fintype.card {i : κ // i ∉ E} = Fintype.card κ - E.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  refine (blockMatrix_norm_le E A _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (tensorFamily_norm_le _).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, hCard]

/-- A term with a specified observation range for its output. -/
structure ProjectionTerm (Q : ι → Matrix Ω Ω ℝ) where
  E : Finset κ
  exceptional : Matrix (E → Ω) (E → Ω) ℝ
  ordinary : Matrix Ω Ω ℝ
  support : Finset ι
  index : ι
  index_mem : index ∈ support
  ordinary_mem : ordinary ∈ closedProducts Q support
  range : tensorFamily (fun _ : κ => Q index) * termMatrix E exceptional ordinary =
    termMatrix E exceptional ordinary

def ProjectionTerm.matrix {Q : ι → Matrix Ω Ω ℝ} (a : ProjectionTerm (κ := κ) Q) :
    Matrix (κ → Ω) (κ → Ω) ℝ :=
  termMatrix a.E a.exceptional a.ordinary

def ProjectionTerm.cost {Q : ι → Matrix Ω Ω ℝ} (B : ℝ) (a : ProjectionTerm (κ := κ) Q) : ℝ :=
  B ^ a.E.card * ‖a.exceptional‖

def ProjectionTerm.mul {Q : ι → Matrix Ω Ω ℝ}
    (a b : ProjectionTerm (κ := κ) Q) : ProjectionTerm (κ := κ) Q where
  E := a.E ∪ b.E
  exceptional := enlargeExceptional Finset.subset_union_left a.exceptional a.ordinary *
    enlargeExceptional Finset.subset_union_right b.exceptional b.ordinary
  ordinary := a.ordinary * b.ordinary
  support := a.support ∪ b.support
  index := a.index
  index_mem := Finset.mem_union_left _ a.index_mem
  ordinary_mem := closedProducts_mul Q a.ordinary_mem b.ordinary_mem
  range := by rw [← termMatrix_mul, ← mul_assoc, a.range]

omit [Nonempty Ω] in
theorem ProjectionTerm.matrix_mul {Q : ι → Matrix Ω Ω ℝ} (a b : ProjectionTerm (κ := κ) Q) :
    (a.mul b).matrix = a.matrix * b.matrix :=
  (termMatrix_mul _ _ _ _ _ _).symm

theorem ProjectionTerm.cost_mul_le {Q : ι → Matrix Ω Ω ℝ} {B : ℝ} (hB : 1 ≤ B)
    (hQ : ∀ i, ‖Q i‖ ≤ 1) (a b : ProjectionTerm (κ := κ) Q) :
    (a.mul b).cost B ≤ a.cost B * b.cost B := by
  have hBa : 0 ≤ B := zero_le_one.trans hB
  have ha := closedProducts_norm_le_one Q hQ a.support a.ordinary_mem
  have hb := closedProducts_norm_le_one Q hQ b.support b.ordinary_mem
  rw [ProjectionTerm.cost, ProjectionTerm.cost, ProjectionTerm.cost]
  change B ^ (a.E ∪ b.E).card * ‖_ * _‖ ≤ _
  calc
    _ ≤ B ^ (a.E.card + b.E.card) * (‖a.exceptional‖ * ‖b.exceptional‖) := by
      refine mul_le_mul (pow_le_pow_right₀ hB (Finset.card_union_le _ _)) ?_ (norm_nonneg _) (by positivity)
      exact (norm_mul_le _ _).trans (mul_le_mul (enlargeExceptional_norm_le _ _ ha)
        (enlargeExceptional_norm_le _ _ hb) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by rw [pow_add]; ring

end

end Sharing
