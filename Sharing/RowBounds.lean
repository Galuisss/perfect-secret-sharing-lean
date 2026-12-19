import Sharing.RowExpansion
import Sharing.RowMassBound

open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology
open Filter

namespace Sharing

noncomputable section

variable {Ω ι 𝒳 Υ : Type} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [Nonempty ι]
  [DecidableEq 𝒳] [DecidableEq Υ]

section Matrix

variable [Nonempty Ω] [DecidableEq ι]

omit [Nonempty ι] in
theorem closedProducts_uniform_contraction_all (Q : ι → Matrix Ω Ω ℝ)
    (hQ : ∀ i, Q i * Q i = Q i) (hQt : ∀ i, (Q i)ᵀ = Q i) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ J : Finset ι, ∀ T ∈ closedProducts Q J, ‖T * orthProj (intersectionRange Q J)ᗮ‖ ≤ ρ := by
  let u (J : Finset ι) := Classical.choose (closedProducts_uniform_contraction Q hQt hQ J)
  have hu (J : Finset ι) := Classical.choose_spec (closedProducts_uniform_contraction Q hQt hQ J)
  obtain ⟨J, _, hJ⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset ι)) u Finset.univ_nonempty
  exact ⟨u J, (hu J).1, (hu J).2.1, fun S T hT => ((hu S).2.2 T hT).trans (hJ S (Finset.mem_univ S))⟩

omit [Nonempty ι] in
theorem sumProjection_expansions (Q : ι → Matrix Ω Ω ℝ) (hQ : ∀ i, Q i * Q i = Q i)
    (hQt : ∀ i, (Q i)ᵀ = Q i) {B ρ : ℝ}
    (hB : 1 ≤ B) (hρ : 0 < ρ) (hρ' : ρ < 1) (hB' : 1 ≤ ρ * B)
    (hgap : ∀ J : Finset ι, ∀ T ∈ closedProducts Q J, ‖T * orthProj (intersectionRange Q J)ᗮ‖ ≤ ρ)
    (J : Finset ι) {b : ℝ} (hb : 1 < b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ],
      HasExpansion Q B (· ⊆ J) (sumProjection (tensorPower κ ∘ Q) J) (K * b ^ Fintype.card κ) := by
  let W := J.powerset
  have hi (S : Finset ι) := projectionDifference_expansions Q hQ hQt hB hρ hρ' hB' hgap S b hb
  let c (S : W) := Classical.choose (hi S)
  have hc (S : W) := Classical.choose_spec (hi S)
  refine ⟨∑ S : W, c S, Finset.sum_nonneg fun S _ => (hc S).1.le, ?_⟩
  intro κ _ _
  let D := projectionDifference (tensorPower κ ∘ Q)
  have h (S : W) : HasExpansion Q B (· ⊆ J) (D S) (c S * b ^ Fintype.card κ) :=
    ((hc S).2 κ).mono (by rintro _ rfl; exact Finset.mem_powerset.mp S.property) le_rfl
  have h' := HasExpansion.sum Finset.univ (fun S : W => D S) (fun S : W => c S * b ^ Fintype.card κ)
    (fun S _ => h S)
  rw [← Finset.sum_mul] at h'
  have he : (∑ S : W, D S) = sumProjection (tensorPower κ ∘ Q) J := by
    rw [Finset.sum_coe_sort]
    exact sum_mobiusDifference _ _
  rwa [he] at h'

omit [DecidableEq Ω] [Nonempty Ω] in
theorem rowMassBound_sum {κ : Type} [Fintype κ] [DecidableEq κ]
    (s : Ω → ℝ) (X : Ω → 𝒳) (α : ℝ) (z : κ → Ω) (x : κ → 𝒳)
    {A B : Matrix (κ → Ω) (κ → Ω) ℝ} {a b : ℝ}
    (hA : let M := scaleMatrix (fun z : κ → Ω => (∏ j, s (z j))⁻¹) A
      (∑ y, |M z y| ≤ a) ∧ fiberMass (fun y j => X (y j)) (absMatrix M) z x ≤ a * α ^ Fintype.card κ)
    (hB : let M := scaleMatrix (fun z : κ → Ω => (∏ j, s (z j))⁻¹) B
      (∑ y, |M z y| ≤ b) ∧ fiberMass (fun y j => X (y j)) (absMatrix M) z x ≤ b * α ^ Fintype.card κ) :
    let M := scaleMatrix (fun z : κ → Ω => (∏ j, s (z j))⁻¹) (A + B)
    (∑ y, |M z y| ≤ a + b) ∧
      fiberMass (fun y j => X (y j)) (absMatrix M) z x ≤ (a + b) * α ^ Fintype.card κ := by
  let t (z : κ → Ω) := (∏ j, s (z j))⁻¹
  let M₁ := scaleMatrix t A
  let M₂ := scaleMatrix t B
  have hEq : scaleMatrix t (A + B) = M₁ + M₂ := by
    ext v y
    simp [M₁, M₂, scaleMatrix, mul_add, add_div]
  change (∑ y, |scaleMatrix t (A + B) z y| ≤ a + b) ∧
    fiberMass (fun y j => X (y j)) (absMatrix (scaleMatrix t (A + B))) z x ≤ _
  rw [hEq]
  constructor
  · calc
      _ ≤ ∑ y, (|M₁ z y| + |M₂ z y|) := Finset.sum_le_sum fun y _ => abs_add_le _ _
      _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add hA.1 hB.1
  · have hf : ∀ y : κ → Ω, (if (fun j => X (y j)) = x then |(M₁ + M₂) z y| else 0) ≤
        (if (fun j => X (y j)) = x then |M₁ z y| else 0) +
        (if (fun j => X (y j)) = x then |M₂ z y| else 0) := by
      intro y
      by_cases hy : (fun j => X (y j)) = x
      · simpa only [ite_eq_left hy, Matrix.add_apply] using abs_add_le (M₁ z y) (M₂ z y)
      · simp [hy]
    unfold fiberMass absMatrix
    refine (Finset.sum_le_sum fun y _ => hf y).trans ?_
    rw [Finset.sum_add_distrib, add_mul]
    exact add_le_add hA.2 hB.2

omit [Fintype ι] [Nonempty ι] [Nonempty Ω] in
theorem HasExpansion.row_bounds {κ : Type} [Fintype κ] [DecidableEq κ]
    {Q : ι → Matrix Ω Ω ℝ} (s : Ω → ℝ) (hs : ∀ y, 0 < s y) (hS : ∑ y, (s y) ^ 2 = 1)
    {c α B : ℝ} (hc : 0 < c) (hsc : ∀ y, c ≤ s y) (hα : 0 < α) (hα' : α ≤ 1)
    (hB : 1 / (c * α) ≤ B) (X : Ω → 𝒳)
    (hQ : ∀ i, GoodRows X α (scaleMatrix (fun y => (s y)⁻¹) (Q i)))
    {allowed : Finset ι → Prop} {P : Matrix (κ → Ω) (κ → Ω) ℝ} {C : ℝ}
    (h : HasExpansion Q B allowed P C) (z : κ → Ω) (x : κ → 𝒳) :
    let M := scaleMatrix (fun z : κ → Ω => (∏ j, s (z j))⁻¹) P
    (∑ y, |M z y| ≤ C) ∧
      fiberMass (fun y j => X (y j)) (absMatrix M) z x ≤ C * α ^ Fintype.card κ := by
  obtain ⟨l, _, hP, hC⟩ := h
  let t (z : κ → Ω) := (∏ j, s (z j))⁻¹
  have hL (l : List (ProjectionTerm (κ := κ) Q)) :
      let C' := (l.map (ProjectionTerm.cost B)).sum
      let M := scaleMatrix t (l.map ProjectionTerm.matrix).sum
      (∑ y, |M z y| ≤ C') ∧
        fiberMass (fun y j => X (y j)) (absMatrix M) z x ≤ C' * α ^ Fintype.card κ := by
    induction l with
    | nil => simp [scaleMatrix, fiberMass, absMatrix]
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      refine rowMassBound_sum s X α z x ?_ ih
      have hGood := goodRows_closedProducts_of_scaled (fun y => (s y)⁻¹)
        (fun y => inv_ne_zero (hs y).ne') Q hQ ⟨a.index, a.index_mem⟩ a.ordinary_mem
      exact scaleMatrix_inverse_term_bounds hs hS hc hsc hα hα' hB X _ _ _ hGood z x
  rw [← hP]
  exact ⟨(hL l).1.trans hC, (hL l).2.trans
    (mul_le_mul_of_nonneg_right hC (pow_nonneg hα.le _))⟩

end Matrix

/-- The projection on observation marginals with eventual exponential row bounds of any rate. -/
theorem eventual_fiberProjection (w : Ω → ℝ) (U : ι → Ω → Υ) (X : Ω → 𝒳) (α : ℝ)
    (hw : ∀ y, 0 < w y) (hSum : ∑ y, w y = 1) (hα : 0 < α) (hα' : α ≤ 1)
    (hCond : ∀ i z x, fiberMass X (conditionalMatrix w (U i)) z x ≤ α)
    (b : ℝ) (hb : 1 < b) :
    ∀ᶠ m : ℕ in atTop, Nonempty (FiberProjection w U X α m (b ^ m)) := by
  classical
  have : Nonempty Ω := by
    by_contra! h
    have : IsEmpty Ω := h
    simp at hSum
  let s (y : Ω) := Real.sqrt (w y)
  have hs (y) : 0 < s y := Real.sqrt_pos.mpr (hw y)
  have hS : ∑ y, (s y) ^ 2 = 1 := by simpa only [s, Real.sq_sqrt (hw _).le] using hSum
  let Q (i : ι) := scaleMatrix s (conditionalMatrix w (U i))
  have hQ (i) : Q i * Q i = Q i := by
    change scaleMatrix s (conditionalMatrix w (U i)) * scaleMatrix s (conditionalMatrix w (U i)) =
      scaleMatrix s (conditionalMatrix w (U i))
    rw [← scaleMatrix_mul (fun y => (hs y).ne'), conditionalMatrix_idempotent hw]
  have hQt (i) : (Q i)ᵀ = Q i := scaleMatrix_conditionalMatrix_symm hw (U i)
  have hGood (i) : GoodRows X α (scaleMatrix (fun y => (s y)⁻¹) (Q i)) := by
    rw [show Q i = scaleMatrix s (conditionalMatrix w (U i)) from rfl,
      scaleMatrix_inv_apply (fun y => (hs y).ne')]
    exact goodRows_conditionalMatrix hw (U i) X α (hCond i)
  obtain ⟨v, _, hv⟩ := Finset.exists_min_image (Finset.univ : Finset Ω) s Finset.univ_nonempty
  let c := s v
  have hc : 0 < c := hs v
  have hsc (y) : c ≤ s y := hv y (Finset.mem_univ y)
  obtain ⟨ρ, hρ, hρ', hgap⟩ := closedProducts_uniform_contraction_all Q hQ hQt
  let B := max (1 / ρ) (1 / (c * α))
  have hB : 1 ≤ B := ((one_lt_inv₀ hρ).mpr hρ').le.trans (by
    change ρ⁻¹ ≤ max (1 / ρ) _
    rw [one_div]
    exact le_max_left _ _)
  have hB' : 1 ≤ ρ * B := by
    have h := mul_le_mul_of_nonneg_left (le_max_left (1 / ρ) (1 / (c * α))) hρ.le
    rwa [mul_one_div_cancel hρ.ne'] at h
  have hBc : 1 / (c * α) ≤ B := le_max_right _ _
  obtain ⟨a, ha, hab⟩ := exists_between hb
  obtain ⟨C, hC, hExp⟩ := sumProjection_expansions Q hQ hQt hB hρ hρ' hB' hgap Finset.univ ha
  have hlim : Tendsto (fun m : ℕ => C * (a / b) ^ m) atTop (𝓝 (0 : ℝ)) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ a / b by positivity)
      ((div_lt_one (zero_lt_one.trans hb)).mpr hab)
    simpa using h.const_mul C
  filter_upwards [hlim.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with m hm
  have hCb : C * a ^ m ≤ b ^ m := by
    rwa [div_pow, ← mul_div_assoc, div_le_one (pow_pos (zero_lt_one.trans hb) _)] at hm
  let P := observationProjection w U m
  have hP : P = scaleMatrix (fun z : Fin m → Ω => (∏ j, s (z j))⁻¹)
      (sumProjection (tensorPower (Fin m) ∘ Q) Finset.univ) := by
    unfold P observationProjection wordRootWeight
    congr 2
    funext i
    exact scaleMatrix_tensorFamily s (fun _ : Fin m => conditionalMatrix w (U i))
  refine ⟨⟨P, observationProjection_idempotent hw U m, observationProjection_unit hw U m,
    observationProjection_preserve hw U m, observationProjection_fix hw U m, ?_, ?_⟩⟩
  · intro z
    let x := wordMap m X z
    have h := (hExp (Fin m)).row_bounds s hs hS hc hsc hα hα' hBc X hGood z x
    rw [hP]
    exact h.1.trans (by simpa using hCb)
  · intro z x
    have h := (hExp (Fin m)).row_bounds s hs hS hc hsc hα hα' hBc X hGood z x
    rw [hP]
    have h' := h.2
    rw [Fintype.card_fin] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right hCb (pow_nonneg hα.le m))

end

end Sharing
