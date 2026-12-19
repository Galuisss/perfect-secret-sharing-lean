import Sharing.Linear
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Entropies of restrictions of a uniform random linear functional. -/
open CsirmazAudit Finset Submodule Module Real
namespace Sharing
noncomputable section
open scoped Classical
variable {E : Type} [DecidableEq E]
namespace DualLaw
variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype V] [Fintype (Dual K V)]
variable (U : E → Submodule K V)

abbrev obs : ObservationLaw E where
  Row := Dual K V
  finiteRow := inferInstance
  law := uniformLaw _
  Alphabet i := ↥(U i) → K
  finiteAlphabet _ := inferInstance
  eqAlphabet _ := inferInstance
  coordinate _ φ u := φ u

omit [DecidableEq E] [FiniteDimensional K V] in
theorem diff (A : Finset E) (φ ψ : Dual K V) :
    (obs U).restrict A ψ = (obs U).restrict A φ ↔ ψ - φ ∈ (A.sup U).dualAnnihilator := by
  rw [mem_dualAnnihilator]
  constructor
  · intro h
    have inc : A.sup U ≤ LinearMap.ker (ψ - φ) := by
      apply Finset.sup_le
      intro i hi u hu
      rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
      exact congrFun (congrFun h ⟨i,hi⟩) ⟨u,hu⟩
    exact fun _ hw ↦ LinearMap.mem_ker.mp (inc hw)
  · intro h
    funext i u
    exact sub_eq_zero.mp (h u.val (Finset.le_sup (f := U) i.property u.property))

def fiber (A : Finset E) (φ : Dual K V) :
    {ψ : Dual K V // (obs U).restrict A ψ = (obs U).restrict A φ} ≃
      ↥((A.sup U).dualAnnihilator) where
  toFun ψ := ⟨ψ.val - φ,(diff U A φ ψ.val).mp ψ.property⟩
  invFun u := ⟨u.val + φ,(diff U A φ _).mpr (by rw [add_sub_cancel_right]; exact u.property)⟩
  left_inv _ := Subtype.ext (sub_add_cancel _ _)
  right_inv _ := Subtype.ext (add_sub_cancel_right _ _)

omit [DecidableEq E] in
theorem atom (A : Finset E) (φ : Dual K V) :
    margin ((obs U).restrict A) (obs U).law.prob ((obs U).restrict A φ) =
      1 / (Fintype.card K : ℝ)^finrank K ↥(A.sup U) := by
  let W := A.sup U
  have c := Fintype.card_congr (fiber U A φ)
  rw [Fintype.card_subtype,Module.card_eq_pow_finrank (K := K) (V := ↥W.dualAnnihilator)] at c
  change (∑ ψ : Dual K V, if (obs U).restrict A ψ = (obs U).restrict A φ then
    1 / (Fintype.card (Dual K V) : ℝ) else 0) = _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, c,
    Module.card_eq_pow_finrank (K := K) (V := Dual K V), Subspace.dual_finrank_eq,
    ← Subspace.finrank_add_finrank_dualAnnihilator_eq W, pow_add]
  push_cast
  have hn : (Fintype.card K : ℝ) ≠ 0 := by positivity
  change _ = 1 / (Fintype.card K : ℝ)^finrank K ↥W
  field_simp

theorem profile (A : Finset E) :
    (obs U).profile A = log (Fintype.card K) * dimR (A.sup U) := by
  let μ := pushLaw ((obs U).restrict A) (obs U).law
  let t := log (Fintype.card K) * dimR (A.sup U)
  have point (x) : negMulLog (μ.prob x) = μ.prob x * t := by
    by_cases hx : x ∈ Set.range ((obs U).restrict A)
    · obtain ⟨φ,rfl⟩ := hx
      change negMulLog (margin _ _ _) = margin _ _ _ * t
      rw [atom U A φ]
      unfold Real.negMulLog t dimR
      rw [one_div, log_inv,Real.log_pow]
      ring
    · have z : μ.prob x = 0 := sum_eq_zero fun y _ ↦ ite_eq_right (fun e ↦ hx ⟨y,e⟩)
      simp [z]
  change ∑ x, negMulLog (μ.prob x) = t
  simp only [point,← sum_mul,μ.total,one_mul]
end DualLaw

theorem LinearProfile.cone {h : Finset E → ℝ} (hl : LinearProfile h) :
    EntropyApproximable h := by
  obtain ⟨K,V,k,f,v,m,d,U,c,hc,eq⟩ := hl
  let : Fintype K := Fintype.ofFinite _
  let : Finite V := Module.finite_of_finite K
  let : Fintype V := Fintype.ofFinite _
  let : Finite (Dual K V) := Module.finite_of_finite K
  let : Fintype (Dual K V) := Fintype.ofFinite _
  have lp : 0 < log (Fintype.card K) :=
    log_pos (by exact_mod_cast Fintype.one_lt_card)
  have hD := (entropyApproximable_profile (DualLaw.obs U)).smul_pos _ (div_pos hc lp)
  convert hD using 1
  funext S
  rw [eq,DualLaw.profile,← mul_assoc,div_mul_cancel₀ _ lp.ne']

theorem LinearScheme.slice {P : Type} [DecidableEq P] {auth : Finset P → Prop}
    {h : Profile P} (hl : LinearScheme auth h) : Slice auth h :=
  ⟨hl.linear.cone,hl.unit,hl.qualified,hl.forbidden⟩

end
end Sharing
