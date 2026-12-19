import Sharing.Rational
import Sharing.Parameters
import Sharing.RowMatrix

/-! From matrix correction to exact joint marginals. -/
namespace Sharing
open CsirmazAudit Filter Real Matrix
noncomputable section

def ProjectionBounds : Prop :=
  ∀ {Ω X I Y : Type} [Fintype Ω] [DecidableEq Ω] [Fintype X] [DecidableEq X]
    [Fintype I] [Nonempty I] [Fintype Y] [DecidableEq Y]
    (w : Ω → ℝ) (U : I → Ω → Y) (x : Ω → X) (α : ℝ),
    (∀ y, 0 < w y) → (∑ y, w y) = 1 → 0 < α → α ≤ 1 →
    (∀ i z a, fiberMass x (conditionalMatrix w (U i)) z a ≤ α) →
    ∀ b : ℝ, 1 < b → ∀ᶠ m : ℕ in atTop, Nonempty (FiberProjection w U x α m (b^m))

def CorrectedColoring : Prop :=
  ∀ {Ω X : Type} [Fintype Ω] [DecidableEq Ω] [Fintype X] [DecidableEq X]
    {K L q : ℕ} {b α η : ℝ} (P : Matrix Ω Ω ℝ) (x : Ω → X),
    ColoringBounds (Fintype.card Ω) K L q b α η →
    P * P = P → P *ᵥ 1 = 1 → (∀ z, ∑ y, |P z y| ≤ b) →
    (∀ z a, ∑ y, (if x y = a then |P z y| else 0) ≤ b * α) →
    ∃ (g : X → Fin K) (w : Fin K → Ω → ℝ),
      (∀ a, P *ᵥ (fun y ↦ if g (x y) = a then (K : ℝ) * w a y else 0) = 1) ∧
      ∀ a y, |w a y - 1| ≤ 2 * (L + 1 : ℝ) * η

variable {Ω X I : Type} [Fintype Ω] {m K : ℕ}

private theorem scaled_row {Y : Type} [DecidableEq Y] (μ : FiniteLaw Ω)
    (U : Ω → Y) (z y : Fin m → Ω) (hp : ∀ y, 0 < μ.prob y) :
    (∏ j, fiberWeight μ.prob U (z j)) * tensorMatrix m (conditionalMatrix μ.prob U) z y =
      if wordMap m U y = wordMap m U z then blockMass μ m y else 0 := by
  classical
  unfold tensorMatrix
  rw [← Finset.prod_mul_distrib]
  by_cases h : wordMap m U y = wordMap m U z
  · rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro i _
    rw [conditionalMatrix_eq, ite_eq_left (show U (z i) = U (y i) from (congrFun h i).symm),
      mul_div_cancel₀ _ (fiberWeight_pos hp U _).ne']
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ : ∃ i, U (z i) ≠ U (y i) := by
      by_contra! hn
      exact h (funext fun j ↦ (hn j).symm)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [conditionalMatrix, hi])

theorem preserved_margin {Y : Type} [DecidableEq Y] (μ : FiniteLaw Ω)
    (U : Ω → Y) (hp : ∀ y, 0 < μ.prob y) (P : Matrix (Fin m → Ω) (Fin m → Ω) ℝ)
    (hP : tensorMatrix m (conditionalMatrix μ.prob U) * P =
      tensorMatrix m (conditionalMatrix μ.prob U))
    (f : (Fin m → Ω) → ℝ) (hf : P *ᵥ f = 1) (u : Fin m → Y) :
    margin (wordMap m U) (fun y ↦ blockMass μ m y * f y) u =
    margin (wordMap m U) (blockMass μ m) u := by
  by_cases h : ∃ z, wordMap m U z = u
  · obtain ⟨z,rfl⟩ := h
    let Q := tensorMatrix m (conditionalMatrix μ.prob U)
    have hv : Q *ᵥ f = Q *ᵥ 1 := by
      conv_rhs => rw [← hf, Matrix.mulVec_mulVec, show Q * P = Q from hP]
    have he := congrArg (fun v : (Fin m → Ω) → ℝ ↦ (∏ j, fiberWeight μ.prob U (z j)) * v z) hv
    simpa only [Q, Matrix.mulVec, dotProduct, Finset.mul_sum, ← mul_assoc,
      scaled_row μ U z _ hp, ite_mul, zero_mul, Pi.one_apply, mul_one, margin] using he
  · push Not at h
    simp [margin, h]

variable [DecidableEq X] {Y : I → Type} [∀ i, DecidableEq (Y i)]

private theorem cap_matrix {μ : FiniteLaw Ω} (hp : ∀ y, 0 < μ.prob y)
    {x : Ω → X} {U : ∀ i, Ω → Y i} {α : ℝ} (hc : AtomCap μ x U α)
    (i : I) (z : Ω) (a : X) :
    fiberMass x (conditionalMatrix μ.prob (U i)) z a ≤ α := by
  classical
  have eq : margin (U i) μ.prob (U i z) = fiberWeight μ.prob (U i) z := by
    simp [margin, fiberWeight, eq_comm]
  have h := hc i (U i z) a
  rw [eq] at h
  apply le_of_mul_le_mul_right _ (fiberWeight_pos hp (U i) z)
  refine le_trans (le_of_eq ?_) h
  rw [fiberMass, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  rw [conditionalMatrix_eq, ite_mul, div_mul_cancel₀ _ (fiberWeight_pos hp (U i) z).ne']
  by_cases hy : x y = a <;> simp [hy]
  simp [eq_comm]

private theorem common_projection [Fintype I] [Nonempty I] [Fintype X]
    [∀ i, Fintype (Y i)] [DecidableEq Ω] (rows : ProjectionBounds)
    {μ : FiniteLaw Ω} (hp : ∀ y, 0 < μ.prob y)
    {x : Ω → X} {U : ∀ i, Ω → Y i} {α b : ℝ} (hc : AtomCap μ x U α)
    (ha : 0 < α) (ha1 : α ≤ 1) (hb : 1 < b) :
    ∀ᶠ m : ℕ in atTop, ∃ P : Matrix (Fin m → Ω) (Fin m → Ω) ℝ, P * P = P ∧
      P *ᵥ 1 = 1 ∧ (∀ z, ∑ y, |P z y| ≤ b^m) ∧
      (∀ z a, ∑ y, (if wordMap m x y = a then |P z y| else 0) ≤ b^m * α^m) ∧
      ∀ i, tensorMatrix m (conditionalMatrix μ.prob (U i)) * P =
        tensorMatrix m (conditionalMatrix μ.prob (U i)) := by
  classical
  let V (i : I) (y : Ω) : Σ i, Y i := ⟨i,U i y⟩
  have eq (i : I) : conditionalMatrix μ.prob (V i) = conditionalMatrix μ.prob (U i) := by
    ext z y
    simp [conditionalMatrix, V]
  have h := rows μ.prob V x α hp μ.total ha ha1 (fun i z a ↦ by
    rw [eq]; exact cap_matrix hp hc i z a) b hb
  filter_upwards [h] with m hm
  obtain ⟨Q⟩ := hm
  exact ⟨Q.P, Q.idempotent, Q.unit, Q.row, Q.fiber, fun i ↦ by rw [← eq]; exact Q.preserve i⟩

omit [DecidableEq X] in
private theorem balanced_mass {μ : FiniteLaw Ω} {x : Ω → X} {U : ∀ i, Ω → Y i}
    (hp : ∀ y, 0 < μ.prob y) (P : Matrix (Fin m → Ω) (Fin m → Ω) ℝ)
    (pres : ∀ i, tensorMatrix m (conditionalMatrix μ.prob (U i)) * P =
      tensorMatrix m (conditionalMatrix μ.prob (U i)))
    (g : (Fin m → X) → Fin K) (w : Fin K → (Fin m → Ω) → ℝ)
    (hK : 0 < K)
    (hf : ∀ a, P *ᵥ (fun y ↦ if g (wordMap m x y) = a then (K : ℝ) * w a y else 0) = 1)
    (i : I) (a : Fin K) (u : Fin m → Y i) :
    margin (fun y ↦ (g (wordMap m x y), wordMap m (U i) y))
      (fun y ↦ blockMass μ m y * w (g (wordMap m x y)) y) (a,u) =
        margin (wordMap m (U i)) (blockMass μ m) u / (K : ℝ) := by
  rw [eq_div_iff (by positivity : (K : ℝ) ≠ 0),
    ← preserved_margin μ (U i) hp P (pres i) _ (hf a) u, margin, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : g (wordMap m x y) = a <;> by_cases e : wordMap m (U i) y = u <;> simp [h,e]
  ring

private theorem block_total (μ : FiniteLaw Ω) (m : ℕ) : ∑ y, blockMass μ m y = 1 := by
  rw [show ∑ y, blockMass μ m y = ∏ _ : Fin m, ∑ y, μ.prob y from
    (Fintype.prod_sum (fun (_ : Fin m) y ↦ μ.prob y)).symm]
  simp [μ.total]

private theorem balanced_total {Z : Type} [Fintype Z] [DecidableEq Z]
    (μ : FiniteLaw Ω) (p : (Fin m → Ω) → ℝ) (u : (Fin m → Ω) → Z)
    (s : (Fin m → Ω) → Fin K) (hK : 0 < K)
    (h : ∀ a z, margin (fun y ↦ (s y, u y)) p (a,z) =
      margin u (blockMass μ m) z / (K : ℝ)) : ∑ y, p y = 1 := by
  rw [← margin_total (fun y ↦ (s y, u y)) p, Fintype.sum_prod_type]
  simp only [h, ← Finset.sum_div, margin_total, block_total, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one, div_self (by positivity : (K : ℝ) ≠ 0)]

set_option maxHeartbeats 750000 in
theorem exact_coloring_of_bounds (rows : ProjectionBounds) (finite : CorrectedColoring) :
    ExactColoring := by
  classical
  intro Ω X I _ _ _ _ _ Y _ _ μ x U α R hp ha hcap hR hα
  have : Nonempty Ω := by
    by_contra! em
    simpa using μ.total
  have hα1 : α ≤ 1 := (Real.log_nonpos_iff ha.le).mp (by linarith)
  obtain ⟨b,c,L,q,hb,hc,ev⟩ := choose_parameters ha hα (Fintype.card Ω) Fintype.card_pos
  refine ⟨c, hc, ?_⟩
  filter_upwards [ev, common_projection rows hp hcap ha hα1 hb] with m hm proj
  obtain ⟨P,hP,hP1,hrow,hfiber,hpres⟩ := proj
  intro K hK hKR
  obtain ⟨η,params,hη,he⟩ := hm K hK hKR
  have param : ColoringBounds (Fintype.card (Fin m → Ω)) K L q (b^m) (α^m) η := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using params
  obtain ⟨g,w,hw,hclose⟩ := finite P (wordMap m x) param hP hP1 hrow hfiber
  let s := g ∘ wordMap m x
  let p y := blockMass μ m y * w (s y) y
  have hp' (y) : 0 < blockMass μ m y := Finset.prod_pos fun _ _ ↦ hp _
  have hpos (y) : 0 < p y :=
    mul_pos (hp' y) (by linarith [(abs_lt.mp ((hclose (s y) y).trans_lt (hη.trans he))).1])
  have bal := balanced_mass (x := x) hp P hpres g w hK hw
  let i : I := Classical.arbitrary I
  let ν : FiniteLaw (Fin m → Ω) := ⟨p, fun y ↦ (hpos y).le,
    balanced_total μ p (wordMap m (U i)) s hK (bal i)⟩
  let δ y := exp (-(c*m)) * blockMass μ m y - |p y - blockMass μ m y|
  have hd (y) : 0 < δ y := by
    unfold δ p
    rw [← mul_sub_one, abs_mul, abs_of_pos (hp' y), sub_pos, mul_comm (exp _)]
    exact mul_lt_mul_of_pos_left ((hclose _ _).trans_lt hη) (hp' _)
  obtain ⟨ν',bal',rat,close⟩ := rationalize_color μ x U g ν bal hpos δ hd
  refine ⟨g, ν', bal', rat, fun y ↦ ?_⟩
  have eq : ν'.prob y - blockMass μ m y = (ν'.prob y - p y) + (p y - blockMass μ m y) := by ring
  rw [eq]
  exact (abs_add_le _ _).trans (le_sub_iff_add_le.mp (close y).le)

end
end Sharing
