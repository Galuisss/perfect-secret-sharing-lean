import Sharing.RowTerm

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Sharing

noncomputable section

variable {Ω 𝒳 κ : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq 𝒳]
  [Fintype κ] [DecidableEq κ]

theorem scaleMatrix_inverse_row_le {s : Ω → ℝ} (hs : ∀ y, 0 < s y)
    (hS : ∑ y, (s y) ^ 2 = 1) (A : Matrix Ω Ω ℝ) (z : Ω) :
    ∑ y, |scaleMatrix (fun y => (s y)⁻¹) A z y| ≤ ‖A‖ / s z := by
  let v : EuclideanSpace ℝ Ω :=
    WithLp.toLp 2 (fun y => s y * (if 0 ≤ A z y then 1 else -1))
  have hv : ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq, one_pow, ← hS]
    refine Finset.sum_congr rfl fun y _ => ?_
    change (s y * (if 0 ≤ A z y then 1 else -1)) ^ 2 = (s y) ^ 2
    split <;> simp
  have hmul : (A *ᵥ v.ofLp) z = ∑ y, s y * |A z y| := by
    simp only [Matrix.mulVec, dotProduct, v]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : 0 ≤ A z y
    · rw [ite_eq_left h, abs_of_nonneg h, mul_one, mul_comm]
    · rw [ite_eq_right h, abs_of_neg (lt_of_not_ge h)]
      ring
  have hz : 0 ≤ ∑ y, s y * |A z y| :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hs y).le (abs_nonneg _)
  have h : ∑ y, s y * |A z y| ≤ ‖A‖ := calc
    _ = ‖(A *ᵥ v.ofLp) z‖ := by rw [hmul, Real.norm_eq_abs, abs_of_nonneg hz]
    _ ≤ ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ := PiLp.norm_apply_le (WithLp.toLp 2 (A *ᵥ v.ofLp) : EuclideanSpace ℝ Ω) z
    _ ≤ ‖A‖ := by
      have h' := Matrix.l2_opNorm_mulVec A v
      change ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ ‖A‖ * ‖v‖ at h'
      simpa only [hv, mul_one] using h'
  have hEq : (∑ y, |scaleMatrix (fun y => (s y)⁻¹) A z y|) =
      (∑ y, s y * |A z y|) / s z := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [scaleMatrix, abs_mul, abs_inv, abs_of_pos (hs z), abs_of_pos (hs y),
      div_inv_eq_mul]
    ring
  rw [hEq]
  exact div_le_div_of_nonneg_right h (hs z).le

/-- Entrywise absolute values of a matrix. -/
def absMatrix (A : Matrix Ω Ω ℝ) : Matrix Ω Ω ℝ := fun z y => |A z y|

omit [DecidableEq Ω] in
theorem blockMatrix_rowSum_abs (E : Finset κ) (A : Matrix (E → Ω) (E → Ω) ℝ)
    (T : Matrix ({i : κ // i ∉ E} → Ω) ({i : κ // i ∉ E} → Ω) ℝ) (z : κ → Ω) :
    ∑ y, |blockMatrix E A T z y| =
      (∑ y, |A (fun j => z j) y|) * ∑ y, |T (fun j => z j) y| := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [← Fintype.sum_prod_type (f := fun p : (E → Ω) × ({i : κ // i ∉ E} → Ω) =>
    |A (fun j => z j) p.1| * |T (fun j => z j) p.2|)]
  refine Fintype.sum_equiv (splitWord E) _ _ fun y => ?_
  simp only [blockMatrix_apply, abs_mul]
  rfl

omit [DecidableEq Ω] in
theorem blockMatrix_fiberMass_abs (E : Finset κ) (A : Matrix (E → Ω) (E → Ω) ℝ)
    (T : Matrix ({i : κ // i ∉ E} → Ω) ({i : κ // i ∉ E} → Ω) ℝ) (X : Ω → 𝒳)
    (z : κ → Ω) (x : κ → 𝒳) :
    fiberMass (fun y j => X (y j)) (absMatrix (blockMatrix E A T)) z x =
      fiberMass (fun y (j : E) => X (y j)) (absMatrix A) (fun j => z j) (fun j => x j) *
      fiberMass (fun y (j : {i : κ // i ∉ E}) => X (y j)) (absMatrix T)
        (fun j => z j) (fun j => x j) := by
  simp only [fiberMass, absMatrix, Finset.sum_mul, Finset.mul_sum]
  let f : (E → Ω) × ({i : κ // i ∉ E} → Ω) → ℝ := fun p =>
    (if (fun j : E => X (p.1 j)) = (fun j : E => x j) then |A (fun j => z j) p.1| else 0) *
      (if (fun j : {i : κ // i ∉ E} => X (p.2 j)) = (fun j : {i : κ // i ∉ E} => x j)
        then |T (fun j => z j) p.2| else 0)
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  change _ = ∑ y₁, ∑ y₂, f (y₁, y₂)
  rw [← Fintype.sum_prod_type]
  refine Fintype.sum_equiv (splitWord E) _ _ fun y => ?_
  have h : (fun j => X (y j)) = x ↔
      (fun j : E => X (y j)) = (fun j : E => x j) ∧
        (fun j : {i : κ // i ∉ E} => X (y j)) = (fun j : {i : κ // i ∉ E} => x j) := by
    refine ⟨fun h => ⟨funext fun j => congrFun h j, funext fun j => congrFun h j⟩, ?_⟩
    rintro ⟨h1, h2⟩
    ext j
    by_cases hj : j ∈ E
    · exact congrFun h1 ⟨j, hj⟩
    · exact congrFun h2 ⟨j, hj⟩
  change (if (fun j => X (y j)) = x then |blockMatrix E A T z y| else 0) =
    (if (fun j : E => X (y j)) = (fun j : E => x j) then |A _ _| else 0) *
      (if (fun j : {i : κ // i ∉ E} => X (y j)) = (fun j : {i : κ // i ∉ E} => x j)
        then |T _ _| else 0)
  rw [blockMatrix_apply, abs_mul]
  by_cases h1 : (fun j : E => X (y j)) = (fun j : E => x j) <;>
    by_cases h2 : (fun j : {i : κ // i ∉ E} => X (y j)) = (fun j : {i : κ // i ∉ E} => x j) <;>
    simp [h1, h2, show ((fun j => X (y j)) = x) ↔ _ from h]
  rfl

omit [Fintype Ω] [DecidableEq Ω] in
theorem scaleMatrix_blockMatrix (s : Ω → ℝ) (E : Finset κ)
    (A : Matrix (E → Ω) (E → Ω) ℝ)
    (T : Matrix ({i : κ // i ∉ E} → Ω) ({i : κ // i ∉ E} → Ω) ℝ) :
    scaleMatrix (fun z => ∏ j : κ, s (z j)) (blockMatrix E A T) =
      blockMatrix E (scaleMatrix (fun z => ∏ j : E, s (z j)) A)
        (scaleMatrix (fun z => ∏ j : {i : κ // i ∉ E}, s (z j)) T) := by
  ext z y
  have hs (v : κ → Ω) : (∏ j : E, s (v j)) * (∏ j : {i : κ // i ∉ E}, s (v j)) =
      ∏ j : κ, s (v j) := by
    convert Fintype.prod_subtype_mul_prod_subtype (fun j : κ => j ∈ E) (fun j => s (v j))
      using 1
    congr
    exact Subsingleton.elim _ _
  simp only [scaleMatrix, blockMatrix_apply]
  rw [← hs z, ← hs y, div_mul_div_comm]
  congr 1
  ring

omit [DecidableEq Ω] in
theorem rootWeight_prod_sq {s : Ω → ℝ} (hS : ∑ y, (s y) ^ 2 = 1) :
    ∑ y : κ → Ω, (∏ j, s (y j)) ^ 2 = 1 := by
  calc
    _ = ∑ y : κ → Ω, ∏ j, (s (y j)) ^ 2 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [pow_two, ← Finset.prod_mul_distrib]
      simp only [pow_two]
    _ = ∏ j : κ, ∑ u : Ω, (s u) ^ 2 :=
      (Fintype.prod_sum (fun (_ : κ) (u : Ω) => (s u) ^ 2)).symm
    _ = _ := by simp [hS]

end

end Sharing
