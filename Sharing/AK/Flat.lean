import Sharing.Realize.FlatCount
import Sharing.Closure

/-! Counting the projections of a quasi-uniform law, including intersections
of a projection with a prescribed value of another projection. -/
open CsirmazAudit Finset Real
namespace Sharing.AK
noncomputable section
open scoped Classical

variable {Ω X Y : Type} [Fintype Ω] [Fintype X] [DecidableEq X] [DecidableEq Y]
variable {E : Type} [DecidableEq E] {D : ObservationLaw E}

abbrev View (D : ObservationLaw E) (U : Finset E) := ↥(Set.range (D.restrict U))
def read (D : ObservationLaw E) (U : Finset E) (r : D.Row) : View D U :=
  ⟨_,Set.mem_range_self r⟩

omit [DecidableEq E] in
theorem read_surj (D : ObservationLaw E) (U : Finset E) : Function.Surjective (read D U) := by
  rintro ⟨_,r,rfl⟩
  exact ⟨r,rfl⟩

omit [DecidableEq E] in
theorem read_eq {A : Finset E} {x y : D.Row} :
    read D A x = read D A y ↔ ∀ i ∈ A, D.coordinate i x = D.coordinate i y := by
  rw [Subtype.ext_iff]
  exact ⟨fun e i hi ↦ congrFun e ⟨i,hi⟩,fun e ↦ funext fun i ↦ e _ i.property⟩

theorem read_union {A B : Finset E} {x y : D.Row} :
    read D (A ∪ B) x = read D (A ∪ B) y ↔
      read D A x = read D A y ∧ read D B x = read D B y := by
  simp only [read_eq,mem_union]
  exact ⟨fun e ↦ ⟨fun i hi ↦ e i (.inl hi),fun i hi ↦ e i (.inr hi)⟩,
    fun e i hi ↦ hi.elim (e.1 i) (e.2 i)⟩

theorem mass_read (flat : Flat D) (A : Finset E) (u : View D A) :
    margin (read D A) D.law.prob u = exp (-D.profile A) := by
  obtain ⟨r,rfl⟩ := read_surj D A u
  rw [← flat A r]
  unfold margin
  exact sum_congr rfl fun _ _ ↦ if_congr Subtype.ext_iff rfl rfl

theorem count_views (flat : Flat D) (A : Finset E) :
    (Fintype.card (View D A) : ℝ) = exp (D.profile A) := by
  have he := (margin_total (read D A) D.law.prob).trans D.law.total
  simp only [mass_read flat, sum_const, card_univ,nsmul_eq_mul,Real.exp_neg,← div_eq_mul_inv] at he
  exact (div_eq_one_iff_eq (exp_ne_zero _)).mp he

omit [Fintype X] in
theorem flat_mass (flat : Flat D) (A : Finset E) (f : D.Row → X)
    (eq : ∀ x y, f x = f y ↔ read D A x = read D A y) (r : D.Row) :
    margin f D.law.prob (f r) = exp (-D.profile A) := by
  rw [← mass_read flat A (read D A r)]
  exact sum_congr rfl fun y _ ↦ if_congr (eq y r) rfl rfl

def compatible (D : ObservationLaw E) (A B : Finset E) (u : View D A) (v : View D B) : Prop :=
  ∃ r, read D A r = u ∧ read D B r = v

theorem compat_card (flat : Flat D) (A B : Finset E) (u : View D A) :
    ((univ.filter (compatible D A B u)).card : ℝ) = exp (D.profile (A ∪ B) - D.profile A) := by
  let f := fun r ↦ (read D A r,read D B r)
  have e (v : View D B) : margin f D.law.prob (u,v) =
      if compatible D A B u v then exp (-D.profile (A ∪ B)) else 0 := by
    split
    next h =>
      obtain ⟨r,rfl,rfl⟩ := h
      exact flat_mass flat (A ∪ B) f (fun _ _ ↦ by simp only [f, Prod.mk.injEq,read_union]) r
    next h =>
      apply margin_eq_zero_of_not_range
      rintro ⟨r,hr⟩
      exact h ⟨r,Prod.mk.inj hr⟩
  have he : (∑ v, margin f D.law.prob (u,v)) = exp (-D.profile A) :=
    (margin_joint_sum' (read D A) (read D B) _ u).trans (mass_read flat A u)
  simp only [e,← sum_filter, sum_const,nsmul_eq_mul,exp_neg,← div_eq_mul_inv] at he
  rw [exp_sub]
  rw [div_eq_iff (exp_ne_zero _)] at he
  rw [he,div_eq_mul_inv,mul_comm]

theorem entropy_lower (μ : FiniteLaw Ω) (f : Ω → X) (t : ℝ)
    (bound : ∀ v, margin f μ.prob v ≤ exp (-t)) : t ≤ entropy (margin f μ.prob) := by
  have point (v) : margin f μ.prob v * t ≤ negMulLog (margin f μ.prob v) := by
    rcases eq_or_lt_of_le ((pushLaw f μ).nonneg v) with hv|hv
    · change 0 = margin f μ.prob v at hv
      simp [← hv]
    · change 0 < margin f μ.prob v at hv
      unfold Real.negMulLog
      rw [neg_mul,← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith [(log_le_iff_le_exp hv).mpr (bound v)]) hv.le
  have hs := sum_le_sum (s := univ) (fun v _ ↦ point v)
  rw [← sum_mul,margin_total,μ.total,one_mul] at hs
  exact hs

end
end Sharing.AK
