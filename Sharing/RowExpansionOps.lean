import Sharing.RowReduction

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Sharing

noncomputable section

variable {Ω ι κ : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A finite signed expansion in exceptional-position terms. -/
def HasExpansion (Q : ι → Matrix Ω Ω ℝ) (B : ℝ) (allowed : Finset ι → Prop)
    (A : Matrix (κ → Ω) (κ → Ω) ℝ) (C : ℝ) : Prop :=
  ∃ l : List (ProjectionTerm (κ := κ) Q), (∀ a ∈ l, allowed a.support) ∧
    (l.map ProjectionTerm.matrix).sum = A ∧ (l.map (ProjectionTerm.cost B)).sum ≤ C

omit [Nonempty Ω] in
theorem HasExpansion.mono {Q : ι → Matrix Ω Ω ℝ} {B : ℝ} {allowed allowed' : Finset ι → Prop}
    {A : Matrix (κ → Ω) (κ → Ω) ℝ} {C C' : ℝ} (h : HasExpansion Q B allowed A C)
    (ha : ∀ S, allowed S → allowed' S) (hc : C ≤ C') : HasExpansion Q B allowed' A C' := by
  obtain ⟨l, hL, hA, hC⟩ := h
  exact ⟨l, fun a ha' => ha _ (hL a ha'), hA, hC.trans hc⟩

omit [Nonempty Ω] in
theorem HasExpansion.zero (Q : ι → Matrix Ω Ω ℝ) (B : ℝ) (allowed : Finset ι → Prop) :
    HasExpansion (κ := κ) Q B allowed 0 0 :=
  ⟨[], by simp, by simp, by simp⟩

omit [Nonempty Ω] in
theorem HasExpansion.single {Q : ι → Matrix Ω Ω ℝ} (B : ℝ) {allowed : Finset ι → Prop}
    (a : ProjectionTerm (κ := κ) Q) (ha : allowed a.support) :
    HasExpansion Q B allowed a.matrix (a.cost B) :=
  ⟨[a], by simpa, by simp, by simp⟩

omit [Nonempty Ω] in
theorem HasExpansion.add {Q : ι → Matrix Ω Ω ℝ} {B : ℝ} {allowed : Finset ι → Prop}
    {A A' : Matrix (κ → Ω) (κ → Ω) ℝ} {C C' : ℝ}
    (h : HasExpansion Q B allowed A C) (h' : HasExpansion Q B allowed A' C') :
    HasExpansion Q B allowed (A + A') (C + C') := by
  obtain ⟨l, hl, hA, hC⟩ := h
  obtain ⟨l', hl', hA', hC'⟩ := h'
  refine ⟨l ++ l', fun a ha => (List.mem_append.mp ha).elim (hl a) (hl' a), ?_, ?_⟩
  · rw [List.map_append, List.sum_append, hA, hA']
  · rw [List.map_append, List.sum_append]
    exact add_le_add hC hC'

omit [Nonempty Ω] in
theorem HasExpansion.sum {γ : Type*} {Q : ι → Matrix Ω Ω ℝ} {B : ℝ} {allowed : Finset ι → Prop}
    (S : Finset γ) (A : γ → Matrix (κ → Ω) (κ → Ω) ℝ) (C : γ → ℝ)
    (h : ∀ i ∈ S, HasExpansion Q B allowed (A i) (C i)) :
    HasExpansion Q B allowed (∑ i ∈ S, A i) (∑ i ∈ S, C i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [HasExpansion.zero]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

def ProjectionTerm.neg {Q : ι → Matrix Ω Ω ℝ} (a : ProjectionTerm (κ := κ) Q) :
    ProjectionTerm (κ := κ) Q where
  E := a.E
  exceptional := -a.exceptional
  ordinary := a.ordinary
  support := a.support
  index := a.index
  index_mem := a.index_mem
  ordinary_mem := a.ordinary_mem
  range := by
    have h : termMatrix a.E (-a.exceptional) a.ordinary = -termMatrix a.E a.exceptional a.ordinary := by
      ext z y
      simp [termMatrix, blockMatrix_apply]
    rw [h, mul_neg, a.range]

omit [Nonempty Ω] in
theorem ProjectionTerm.matrix_neg {Q : ι → Matrix Ω Ω ℝ} (a : ProjectionTerm (κ := κ) Q) :
    a.neg.matrix = -a.matrix := by
  ext z y
  simp only [ProjectionTerm.neg, ProjectionTerm.matrix, termMatrix, blockMatrix_apply,
    Matrix.neg_apply, neg_mul]
  rfl

omit [Nonempty Ω] in
theorem ProjectionTerm.cost_neg {Q : ι → Matrix Ω Ω ℝ} (B : ℝ) (a : ProjectionTerm (κ := κ) Q) :
    a.neg.cost B = a.cost B := by
  change B ^ a.E.card * ‖-a.exceptional‖ = B ^ a.E.card * ‖a.exceptional‖
  rw [norm_neg]

omit [Nonempty Ω] in
theorem HasExpansion.neg {Q : ι → Matrix Ω Ω ℝ} {B : ℝ} {allowed : Finset ι → Prop}
    {A : Matrix (κ → Ω) (κ → Ω) ℝ} {C : ℝ} (h : HasExpansion Q B allowed A C) :
    HasExpansion Q B allowed (-A) C := by
  obtain ⟨l, hl, hA, hC⟩ := h
  refine ⟨l.map ProjectionTerm.neg, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact hl b hb
  · have hh (M : List (ProjectionTerm (κ := κ) Q)) :
        ((M.map ProjectionTerm.neg).map ProjectionTerm.matrix).sum =
          -(M.map ProjectionTerm.matrix).sum := by
      induction M with
      | nil => simp
      | cons a M ih => simp only [List.map_cons, List.sum_cons, ProjectionTerm.matrix_neg, ih, neg_add]
    rw [hh, hA]
  · rwa [List.map_map, show ProjectionTerm.cost B ∘ ProjectionTerm.neg = ProjectionTerm.cost B from
      funext (ProjectionTerm.cost_neg B)]

omit [Nonempty Ω] in
theorem HasExpansion.linear
    {Q : ι → Matrix Ω Ω ℝ} {B : ℝ} {allowed allowed' : Finset ι → Prop}
    {A : Matrix (κ → Ω) (κ → Ω) ℝ} {C k : ℝ}
    (h : HasExpansion Q B allowed A C) (S : Matrix (κ → Ω) (κ → Ω) ℝ →+ Matrix (κ → Ω) (κ → Ω) ℝ)
    (hk : 0 ≤ k) (hs : ∀ a : ProjectionTerm (κ := κ) Q, allowed a.support →
      HasExpansion Q B allowed' (S a.matrix) (k * a.cost B)) :
    HasExpansion Q B allowed' (S A) (k * C) := by
  obtain ⟨l, hl, hA, hC⟩ := h
  have h' :
      HasExpansion Q B allowed' (S (l.map ProjectionTerm.matrix).sum)
        (k * (l.map (ProjectionTerm.cost B)).sum) := by
    clear hA hC
    induction l with
    | nil => simp [HasExpansion.zero]
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, map_add, mul_add]
      exact (hs a (hl a (List.mem_cons_self))).add (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact (hA ▸ h').mono (fun _ h => h) (mul_le_mul_of_nonneg_left hC hk)

theorem HasExpansion.mul_term {Q : ι → Matrix Ω Ω ℝ} {B : ℝ}
    {allowed allowed' : Finset ι → Prop} (hB : 1 ≤ B) (hQ : ∀ i, ‖Q i‖ ≤ 1)
    {A : Matrix (κ → Ω) (κ → Ω) ℝ} {C : ℝ} (h : HasExpansion Q B allowed A C)
    (a : ProjectionTerm (κ := κ) Q) (ha : ∀ S, allowed S → allowed' (S ∪ a.support)) :
    HasExpansion Q B allowed' (A * a.matrix) (C * a.cost B) := by
  let S : Matrix (κ → Ω) (κ → Ω) ℝ →+ Matrix (κ → Ω) (κ → Ω) ℝ :=
    { toFun := fun X => X * a.matrix
      map_zero' := zero_mul _
      map_add' := fun X Y => add_mul X Y _ }
  have hc : 0 ≤ a.cost B := by
    unfold ProjectionTerm.cost
    exact mul_nonneg (pow_nonneg (zero_le_one.trans hB) _) (norm_nonneg _)
  rw [mul_comm C]
  refine h.linear S hc fun b hb => ?_
  have h' := HasExpansion.single B (b.mul a) (ha _ hb)
  rw [ProjectionTerm.matrix_mul] at h'
  exact h'.mono (fun _ h => h) ((ProjectionTerm.cost_mul_le hB hQ b a).trans_eq (mul_comm _ _))

end

end Sharing
