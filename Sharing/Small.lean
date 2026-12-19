import Sharing.Small.Isomorphisms
import Sharing.Small.Schemes
import Sharing.Small.Lower
import Sharing.Rate

/-! At most four players: extend by dummy players, relabel, then restrict
one of the twenty-eight explicit linear schemes. -/
namespace Sharing
open CsirmazAudit Finset
noncomputable section
variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
variable {auth : Finset P → Prop} {pat : Finset Q → Prop}

omit [DecidableEq P] in
theorem access_group (ha : Access auth) (f : P → Q) :
    Access (fun S ↦ auth (groupedSet f S)) where
  full := by simpa [groupedSet] using ha.full
  empty := by simpa [groupedSet] using ha.empty
  mono := by
    intro A B hab
    exact ha.mono (fun i hi ↦ mem_filter.mpr ⟨mem_univ _,hab (mem_filter.mp hi).2⟩)

omit [Fintype Q] in
theorem cone_group {v : Finset P → ℝ} (good : EntropyApproximable v) (f : P → Q) :
    EntropyApproximable (fun S ↦ v (groupedSet f S)) := by
  intro ε he
  obtain ⟨b,D,hb,hd⟩ := good ε he
  refine ⟨b,D.group f,hb,fun S ↦ ?_⟩
  rw [ObservationLaw.profile_group]
  exact hd _

omit [Fintype P] [Fintype Q] [DecidableEq P] in
theorem linear_restrict (f : P → Q) {v : Profile Q} (hl : LinearProfile v) :
    LinearProfile (fun S ↦ v (S.image (Option.map f))) := by
  obtain ⟨K,V,k,e,a,m,d,U,c,hc,eq⟩ := hl
  refine ⟨K,V,k,e,a,m,d,U ∘ Option.map f,c,hc,fun S ↦ ?_⟩
  simp only [eq,sup_image]

variable [Nonempty P] [Nonempty Q]

theorem restrict_scheme (f : P → Q) (he : ∀ A, auth A ↔ pat (A.image f))
    {v : Profile Q} (hl : LinearScheme pat v) :
    ∃ h, LinearScheme auth h ∧ cost h ≤ cost v := by
  let h : Profile P := fun S ↦ v (S.image (Option.map f))
  have ec (A : Finset P) : cond h A = cond v (A.image f) := by
    simp [h,cond,image_image,Function.comp_def]
  refine ⟨h,⟨linear_restrict f hl.linear,by simpa [h] using hl.unit,
    fun A a ↦ (ec A).trans (hl.qualified _ ((he A).mp a)),
    fun A a ↦ (ec A).trans (hl.forbidden _ (mt (he A).mpr a))⟩,?_⟩
  exact cost_le fun i ↦ by simpa [h] using le_cost v (f i)

theorem lift_slice (f : P → Q) (inj : Function.Injective f)
    (he : ∀ A, pat A ↔ auth (groupedSet f A)) {h : Profile P} (s : Slice auth h) :
    ∃ v, Slice pat v ∧ cost v ≤ cost h := by
  let v : Profile Q := fun S ↦ h (groupedSet (Option.map f) S)
  have es : groupedSet (Option.map f) {none} = {none} := by ext i; cases i <;> simp [groupedSet]
  have ec (A : Finset Q) : cond v A = cond h (groupedSet f A) := by
    have e1 : groupedSet (Option.map f) (A.image some) = (groupedSet f A).image some := by
      ext i; cases i <;> simp [groupedSet]
    have e2 : groupedSet (Option.map f) (insert none (A.image some)) =
        insert none ((groupedSet f A).image some) := by ext i; cases i <;> simp [groupedSet]
    simp only [v,cond,e1,e2]
  refine ⟨v,⟨cone_group s.cone _,by simpa only [v,es] using s.unit,
    fun A a ↦ (ec A).trans (s.qualified _ ((he A).mp a)),
    fun A a ↦ (ec A).trans (s.forbidden _ (mt (he A).mpr a))⟩,cost_le fun i ↦ ?_⟩
  by_cases hit : ∃ j, f j = i
  · obtain ⟨j,rfl⟩ := hit
    have eq : groupedSet (Option.map f) {some (f j)} = {some j} := by
      ext u; cases u <;> simp [groupedSet,inj.eq_iff]
    simpa only [v,eq] using le_cost h j
  · push Not at hit
    have eq : groupedSet (Option.map f) {some i} = ∅ := by
      ext u; cases u <;> simp [groupedSet,hit]
    simpa only [v,eq,cone_empty s.cone] using cost_nonneg s.cone

open Sharing.Small

theorem small_linear_witness (ha : Access auth) (hn : Fintype.card P ≤ 4) :
    ∃ h, LinearScheme auth h ∧ cost h ≤ relaxed auth := by
  let f := (Fintype.equivFin P).toEmbedding.trans (Fin.castLEEmb hn)
  obtain ⟨i,p,iso⟩ := classify (access_group ha f)
  let g : P → P4 := p ∘ f
  have inj : Function.Injective g := p.injective.comp f.injective
  have he (S) : pattern i S ↔ auth (groupedSet g S) := by
    have e : (S.image p.symm).image p = S := by simp [image_image,Function.comp_def]
    have hl := iso (S.image p.symm)
    rw [e] at hl
    have eq : groupedSet f (S.image p.symm) = groupedSet g S := by
      ext x
      simp only [groupedSet,mem_filter,mem_univ,true_and,mem_image,g,Function.comp_apply]
      exact ⟨fun ⟨y,hy,ey⟩ ↦ by rw [← ey,p.apply_symm_apply]; exact hy,
        fun h ↦ ⟨_,h,p.symm_apply_apply _⟩⟩
    rw [eq] at hl
    exact hl.symm
  have ac : Access (pattern i) := (show pattern i = _ from funext fun A ↦ propext (he A)).symm ▸
    access_group ha g
  have inv (A) : auth A ↔ pattern i (A.image g) := by
    rw [he]
    have eq : groupedSet g (A.image g) = A := by
      ext j; simp [groupedSet,inj.eq_iff]
    rw [eq]
  obtain ⟨h,s,eq,_⟩ := optimum ha
  obtain ⟨v,sv,hv⟩ := lift_slice g inj he s
  obtain ⟨l,sl,hl⟩ := catalogue_witness i
  obtain ⟨w,sw,hw⟩ := restrict_scheme g inv sl
  exact ⟨w,sw,hw.trans (hl.trans ((price_lower ac sv).trans (hv.trans_eq eq)))⟩

theorem small_no_separation (realize : PerfectRealization P) (ha : Access auth)
    (hn : Fintype.card P ≤ 4) : linearComplexity auth ≤ complexity auth := by
  rw [complexity_eq realize ha]
  obtain ⟨h,s,le⟩ := small_linear_witness ha hn
  have lb : BddBelow (linearCosts auth) := by
    refine ⟨0,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨i,e⟩ := cost_attained v
    rw [e,← hv.linear.empty]
    exact hv.linear.mono (empty_subset _)
  exact (csInf_le lb (show cost h ∈ linearCosts auth from ⟨h,s,rfl⟩)).trans le

end
end Sharing
