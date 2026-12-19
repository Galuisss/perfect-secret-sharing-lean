import Sharing.RowExpansionOps

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Sharing

noncomputable section

variable {Ω ι κ : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Nonempty Ω] in
theorem SplitBound.single_term {Q : ι → Matrix (κ → Ω) (κ → Ω) ℝ} {J : Finset ι}
    {i : ι} (hi : i ∈ J) (A : Matrix (κ → Ω) (κ → Ω) ℝ) (hA : Q i * A = A) :
    SplitBound Q J A ‖A‖ := by
  classical
  let L (j : ι) := if j = i then A else 0
  refine ⟨L, ?_, ?_, ?_⟩
  · intro j _
    by_cases h : j = i
    · subst j; simp [L, hA]
    · simp [L, h]
  · rw [Finset.sum_eq_single_of_mem i hi]
    · simp [L]
    · intro j _ hj
      simp [L, hj]
  · rw [Finset.sum_eq_single_of_mem i hi]
    · simp [L]
    · intro j _ hj
      simp [L, hj]

omit [Nonempty Ω] in
theorem termMatrix_compress (E : Finset κ) (A : Matrix (E → Ω) (E → Ω) ℝ)
    (T G : Matrix Ω Ω ℝ) :
    tensorPower κ G * termMatrix E A T * tensorPower κ G =
      termMatrix E (tensorPower E G * A * tensorPower E G) (G * T * G) := by
  have h : tensorPower κ G = termMatrix E (tensorPower E G) G :=
    (blockMatrix_tensorFamily E (fun _ => G)).symm
  rw [h, termMatrix_mul_same, termMatrix_mul_same]

omit [Nonempty Ω] in
theorem ProjectionTerm.compress_norm_le {Q : ι → Matrix Ω Ω ℝ} (a : ProjectionTerm (κ := κ) Q)
    {G : Matrix Ω Ω ℝ} (hG : ‖G‖ ≤ 1) {ρ B : ℝ}
    (hρ : 0 ≤ ρ) (hB : 1 ≤ ρ * B) (hT : ‖a.ordinary * G‖ ≤ ρ) :
    ‖tensorPower κ G * a.matrix * tensorPower κ G‖ ≤ ρ ^ Fintype.card κ * a.cost B := by
  have ht : ‖G * a.ordinary * G‖ ≤ ρ := by
    rw [mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hG) |>.trans hT
  have ha : ‖tensorPower a.E G * a.exceptional * tensorPower a.E G‖ ≤ ‖a.exceptional‖ := by
    have h := tensorPower_norm_le_one (κ := a.E) hG
    calc
      _ ≤ ‖tensorPower a.E G * a.exceptional‖ * ‖tensorPower a.E G‖ := norm_mul_le _ _
      _ ≤ ‖tensorPower a.E G * a.exceptional‖ := mul_le_of_le_one_right (norm_nonneg _) h
      _ ≤ ‖tensorPower a.E G‖ * ‖a.exceptional‖ := norm_mul_le _ _
      _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) h
  have hCard : a.E.card ≤ Fintype.card κ := Finset.card_le_univ _
  have hPow : ρ ^ (Fintype.card κ - a.E.card) ≤ ρ ^ Fintype.card κ * B ^ a.E.card := by
    conv_rhs => arg 1; rw [← Nat.sub_add_cancel hCard, pow_add]
    rw [mul_assoc, ← mul_pow]
    exact le_mul_of_one_le_right (pow_nonneg hρ _) (one_le_pow₀ hB)
  rw [ProjectionTerm.matrix, termMatrix_compress, ProjectionTerm.cost]
  refine (termMatrix_norm_le _ _ _).trans ?_
  calc
    _ ≤ ‖a.exceptional‖ * ρ ^ (Fintype.card κ - a.E.card) :=
      mul_le_mul ha (pow_le_pow_left₀ (norm_nonneg _) ht _) (by positivity) (norm_nonneg _)
    _ ≤ ‖a.exceptional‖ * (ρ ^ Fintype.card κ * B ^ a.E.card) :=
      mul_le_mul_of_nonneg_left hPow (norm_nonneg _)
    _ = _ := by ring

omit [Nonempty Ω] in
/-- Compression of an expansion gives a bounded split into the reduced ranges. -/
theorem HasExpansion.compress_split {Q : ι → Matrix Ω Ω ℝ} {B : ℝ} {J : Finset ι}
    {allowed : Finset ι → Prop} {A : Matrix (κ → Ω) (κ → Ω) ℝ} {C : ℝ}
    (h : HasExpansion Q B allowed A C) (hs : ∀ S, allowed S → S ⊆ J)
    {G : Matrix Ω Ω ℝ} (hG : ‖G‖ ≤ 1) (hG' : G * G = G)
    (hComm : ∀ i ∈ J, Q i * G = G * Q i)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hB : 1 ≤ ρ * B)
    (hT : ∀ S, allowed S → ∀ T ∈ closedProducts Q S, ‖T * G‖ ≤ ρ) :
    SplitBound (reduceTensor κ Q G) J (tensorPower κ G * A * tensorPower κ G)
      (ρ ^ Fintype.card κ * C) := by
  obtain ⟨l, hL, hA, hC⟩ := h
  let R := tensorPower κ G
  have hfix (a : ProjectionTerm (κ := κ) Q) (ha : allowed a.support) :
      SplitBound (reduceTensor κ Q G) J (R * a.matrix * R) (ρ ^ Fintype.card κ * a.cost B) := by
    have hi := hs a.support ha a.index_mem
    have hI :
        reduceTensor κ Q G a.index * (R * a.matrix * R) = R * a.matrix * R := by
      rw [reduceTensor, tensorPower_mul]
      change (tensorPower κ (Q a.index) * R) * (R * a.matrix * R) = _
      have hRR : R * R = R := tensorPower_idempotent hG'
      have hc : tensorPower κ (Q a.index) * R = R * tensorPower κ (Q a.index) := by
        rw [← tensorPower_mul, ← tensorPower_mul, hComm a.index hi]
      let Q' := tensorPower κ (Q a.index)
      let X := a.matrix
      change (Q' * R) * (R * X * R) = R * X * R
      change Q' * R = R * Q' at hc
      have hx : Q' * X = X := a.range
      calc
        _ = (Q' * ((R * R) * X)) * R := by simp only [mul_assoc]
        _ = (R * (Q' * X)) * R := by rw [hRR, ← mul_assoc Q', hc]; simp only [mul_assoc]
        _ = _ := by rw [hx]
    exact (SplitBound.single_term hi _ hI).mono (a.compress_norm_le hG hρ hB
      (hT a.support ha a.ordinary a.ordinary_mem))
  have hL' :
      SplitBound (reduceTensor κ Q G) J (R * (l.map ProjectionTerm.matrix).sum * R)
        (ρ ^ Fintype.card κ * (l.map (ProjectionTerm.cost B)).sum) := by
    clear hA hC
    induction l with
    | nil => simp [SplitBound.zero]
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, add_mul]
      exact (hfix a (hL a List.mem_cons_self)).add (ih fun b hb => hL b (List.mem_cons_of_mem _ hb))
  rw [hA] at hL'
  exact hL'.mono (mul_le_mul_of_nonneg_left hC (pow_nonneg hρ _))

omit [Nonempty Ω] in
theorem projectionDifference_reduced {Q : ι → Matrix Ω Ω ℝ} {J : Finset ι}
    (hQ : ∀ i ∈ J, Q i * Q i = Q i) {G : Matrix Ω Ω ℝ} (hG : Gᵀ = G) (hG' : G * G = G)
    (hComm : ∀ i ∈ J, Q i * G = G * Q i) :
    projectionDifference (reduceTensor κ Q G) J =
      projectionDifference (tensorPower κ ∘ Q) J * tensorPower κ G := by
  symm
  have hR : (tensorPower κ G)ᵀ = tensorPower κ G := by rw [tensorPower_transpose, hG]
  have hR' : tensorPower κ G * tensorPower κ G = tensorPower κ G := tensorPower_idempotent hG'
  have hh (i) (hi : i ∈ J) : (tensorPower κ ∘ Q) i * tensorPower κ G =
      tensorPower κ G * (tensorPower κ ∘ Q) i := by
    change tensorPower κ (Q i) * tensorPower κ G = tensorPower κ G * tensorPower κ (Q i)
    rw [← tensorPower_mul, ← tensorPower_mul, hComm i hi]
  have h := projectionDifference_mul_commuting (tensorPower κ ∘ Q) J
    (fun i hi => tensorPower_idempotent (hQ i hi)) _ hR hR' hh
  refine h.trans ?_
  apply congrArg (fun F => projectionDifference F J)
  funext i
  exact (tensorPower_mul (Q i) G).symm

omit [Nonempty Ω] in
theorem projectionDifference_reduced_compress {Q : ι → Matrix Ω Ω ℝ} {J : Finset ι}
    (hQ : ∀ i ∈ J, Q i * Q i = Q i) {G : Matrix Ω Ω ℝ} (hG : Gᵀ = G) (hG' : G * G = G)
    (hComm : ∀ i ∈ J, Q i * G = G * Q i) :
    tensorPower κ G * projectionDifference (tensorPower κ ∘ Q) J * tensorPower κ G =
      projectionDifference (reduceTensor κ Q G) J := by
  let D := projectionDifference (tensorPower κ ∘ Q) J
  let R := tensorPower κ G
  have hRed : projectionDifference (reduceTensor κ Q G) J = D * R :=
    projectionDifference_reduced hQ hG hG' hComm
  have hDR : D * R = R * D := by
    have hs : (D * R)ᵀ = D * R := by rw [← hRed, projectionDifference_transpose]
    rw [Matrix.transpose_mul,
      show Dᵀ = D from projectionDifference_transpose _ _,
      show Rᵀ = R by rw [tensorPower_transpose, hG]] at hs
    exact hs.symm
  rw [hRed]
  change R * D * R = D * R
  rw [← hDR, mul_assoc, show R * R = R from tensorPower_idempotent hG']

end

end Sharing
