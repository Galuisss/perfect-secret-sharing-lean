import Sharing.RowMass
import Sharing.RowExpansionOps

open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

namespace Sharing

noncomputable section

variable {Ω 𝒳 ι κ : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
  [DecidableEq 𝒳] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq Ω] [Nonempty Ω] in
theorem GoodRows.abs_eq {X : Ω → 𝒳} {α : ℝ} {A : Matrix Ω Ω ℝ} (h : GoodRows X α A) :
    absMatrix A = A := by
  ext z y
  exact abs_of_nonneg (h.1 z y)

omit [Nonempty Ω] in
theorem goodRows_closedProducts_of_scaled {X : Ω → 𝒳} {α : ℝ}
    (s : Ω → ℝ) (hs : ∀ i, s i ≠ 0) (Q : ι → Matrix Ω Ω ℝ)
    (hQ : ∀ i, GoodRows X α (scaleMatrix s (Q i)))
    {J : Finset ι} (hJ : J.Nonempty) {T : Matrix Ω Ω ℝ} (hT : T ∈ closedProducts Q J) :
    GoodRows X α (scaleMatrix s T) := by
  let f (z y : Ω) := fun A : Matrix Ω Ω ℝ => scaleMatrix s A z y
  have hf (z y : Ω) : Continuous (f z y) := by
    unfold f scaleMatrix
    fun_prop
  have hnonneg : IsClosed {A : Matrix Ω Ω ℝ | ∀ z y, 0 ≤ f z y A} := by
    simpa only [Set.iInter_ofPred] using isClosed_iInter fun z : Ω => isClosed_iInter fun y : Ω =>
      isClosed_le (continuous_const (y := (0 : ℝ))) (hf z y)
  have hsum : IsClosed {A : Matrix Ω Ω ℝ | ∀ z, ∑ y, f z y A = 1} := by
    simpa only [Set.iInter_ofPred] using isClosed_iInter fun z : Ω =>
      isClosed_eq (continuous_finsetSum Finset.univ fun y _ => hf z y) (continuous_const (y := (1 : ℝ)))
  have hfib : IsClosed {A : Matrix Ω Ω ℝ | ∀ z x, fiberMass X (scaleMatrix s A) z x ≤ α} := by
    have hf' (z : Ω) (x : 𝒳) : Continuous fun A : Matrix Ω Ω ℝ => fiberMass X (scaleMatrix s A) z x :=
      continuous_finsetSum _ fun y _ => (hf z y).if_const (X y = x) continuous_const
    simpa only [Set.iInter_ofPred] using isClosed_iInter fun z : Ω => isClosed_iInter fun x : 𝒳 =>
      isClosed_le (hf' z x) (continuous_const (y := α))
  have hclosed : IsClosed {A : Matrix Ω Ω ℝ | GoodRows X α (scaleMatrix s A)} :=
    hnonneg.inter (hsum.inter hfib)
  refine (closure_minimal ?_ hclosed) hT
  rintro _ ⟨l, hl, rfl⟩
  have hl' : l ≠ [] := by rintro rfl; simp at hl; simp [← hl] at hJ
  clear hl hT hJ
  induction l with
  | nil => contradiction
  | cons i l ih =>
    by_cases he : l = []
    · subst l
      simpa using hQ i
    · change GoodRows X α (scaleMatrix s (Q i * (l.map Q).prod))
      rw [scaleMatrix_mul hs]
      exact (hQ i).mul (ih he)

omit [Nonempty Ω] in
theorem scaleMatrix_inverse_term_bounds {s : Ω → ℝ} (hs : ∀ y, 0 < s y)
    (hS : ∑ y, (s y) ^ 2 = 1) {c α B : ℝ} (hc : 0 < c) (hsc : ∀ y, c ≤ s y)
    (hα : 0 < α) (hα' : α ≤ 1) (hB : 1 / (c * α) ≤ B) (X : Ω → 𝒳)
    (E : Finset κ) (A : Matrix (E → Ω) (E → Ω) ℝ) (T : Matrix Ω Ω ℝ)
    (hT : GoodRows X α (scaleMatrix (fun y => (s y)⁻¹) T)) (z : κ → Ω) (x : κ → 𝒳) :
    let M := scaleMatrix (fun z => (∏ j : κ, s (z j))⁻¹) (termMatrix E A T)
    (∑ y, |M z y| ≤ B ^ E.card * ‖A‖) ∧
      fiberMass (fun y j => X (y j)) (absMatrix M) z x ≤ B ^ E.card * ‖A‖ * α ^ Fintype.card κ := by
  let γ := {i : κ // i ∉ E}
  let cE (u : E → Ω) := ∏ j : E, s (u j)
  let A' := scaleMatrix (fun u => (cE u)⁻¹) A
  let T' := scaleMatrix (fun y => (s y)⁻¹) T
  have he :
      scaleMatrix (fun z => (∏ j : κ, s (z j))⁻¹) (termMatrix E A T) =
        blockMatrix E A' (tensorPower γ T') := by
    have hh := scaleMatrix_blockMatrix (fun y => (s y)⁻¹) E A (tensorPower γ T)
    simp only [Finset.prod_inv_distrib] at hh
    refine hh.trans ?_
    change blockMatrix E A' (scaleMatrix (fun z : γ → Ω => (∏ j, s (z j))⁻¹)
      (tensorPower γ T)) = blockMatrix E A' (tensorPower γ T')
    apply congrArg (blockMatrix E A')
    simp only [← Finset.prod_inv_distrib, tensorPower]
    exact scaleMatrix_tensorFamily (fun y => (s y)⁻¹) (fun _ => T)
  simp only [he, blockMatrix_rowSum_abs, blockMatrix_fiberMass_abs]
  let zE : E → Ω := fun j => z j
  have hE : (∑ y, |A' zE y|) ≤ (1 / c) ^ E.card * ‖A‖ := by
    have hp (u : E → Ω) : 0 < cE u := Finset.prod_pos fun j _ => hs (u j)
    have hcard : c ^ E.card ≤ cE zE := by
      rw [← Fintype.card_coe, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => hc.le) fun j _ => hsc (zE j)
    calc
      _ ≤ ‖A‖ / cE zE := scaleMatrix_inverse_row_le hp (rootWeight_prod_sq hS) A zE
      _ ≤ ‖A‖ / c ^ E.card := div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hc _) hcard
      _ = _ := by rw [div_pow, div_eq_mul_inv, one_pow, one_div, mul_comm]
  have hBa : 1 / c ≤ B :=
    (one_div_le_one_div_of_le (mul_pos hc hα) (mul_le_of_le_one_right hc.le hα')).trans hB
  have hGood : GoodRows (fun (u : γ → Ω) j => X (u j)) (α ^ Fintype.card γ)
      (tensorPower γ T') := goodRows_tensorFamily (fun _ => hT)
  have hCard : Fintype.card γ + E.card = Fintype.card κ := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Nat.sub_add_cancel (Finset.card_le_univ E)]
  constructor
  · change (∑ y, |A' zE y|) * ∑ y, absMatrix (tensorPower γ T') (fun j => z j) y ≤ _
    rw [hGood.abs_eq, hGood.2.1, mul_one]
    exact hE.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hBa _) (norm_nonneg _))
  · have hEF : fiberMass (fun y (j : E) => X (y j)) (absMatrix A') zE (fun j => x j) ≤
        (1 / c) ^ E.card * ‖A‖ :=
      (Finset.sum_le_sum fun y _ => by
        change (if _ then |A' zE y| else 0) ≤ |A' zE y|
        split <;> first | exact le_rfl | exact abs_nonneg _).trans hE
    rw [hGood.abs_eq]
    calc
      _ ≤ ((1 / c) ^ E.card * ‖A‖) * α ^ Fintype.card γ :=
        mul_le_mul hEF (hGood.2.2 _ _)
          (Finset.sum_nonneg fun y _ => by
            split <;> first | exact hGood.1 _ _ | exact le_rfl)
          (mul_nonneg (pow_nonneg (by positivity) _) (norm_nonneg _))
      _ = (1 / (c * α)) ^ E.card * ‖A‖ * α ^ Fintype.card κ := by
        have hn : (1 / (c * α)) ^ E.card * α ^ E.card = (1 / c) ^ E.card := by
          rw [← mul_pow]
          congr 1
          field_simp [hc.ne', hα.ne']
        rw [← hCard, pow_add]
        calc
          _ = (1 / (c * α)) ^ E.card * α ^ E.card * ‖A‖ * α ^ Fintype.card γ := by rw [hn]
          _ = _ := by ring
      _ ≤ _ := by gcongr

end

end Sharing
