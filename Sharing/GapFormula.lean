import Sharing.Rate

/-! The rate as a maximum over a bounded section of the almost-entropic cone. -/
open CsirmazAudit Finset
namespace Sharing
noncomputable section
open scoped Classical
variable {P : Type} [Fintype P] [DecidableEq P] {auth : Finset P → Prop}

abbrev MinQ (auth : Finset P → Prop) :=
  {A : Finset P // auth A ∧ ∀ B, B ⊆ A → auth B → B = A}
abbrev MaxF (auth : Finset P → Prop) :=
  {B : Finset P // ¬auth B ∧ ∀ A, B ⊆ A → ¬auth A → A = B}

omit [Fintype P] [DecidableEq P] in
theorem minQ_inside (A : Finset P) (a : auth A) : ∃ M : MinQ auth, M.val ⊆ A := by
  let T := A.powerset.filter auth
  obtain ⟨M,hM,hmin⟩ := T.exists_min_image card ⟨A,by simp [T,a]⟩
  obtain ⟨h,ha⟩ := mem_filter.mp hM
  have sub := mem_powerset.mp h
  exact ⟨⟨M,ha,fun B hb f ↦ eq_of_subset_of_card_le hb (hmin B
    (mem_filter.mpr ⟨mem_powerset.mpr (hb.trans sub),f⟩))⟩,sub⟩

theorem maxF_outside (B : Finset P) (b : ¬auth B) : ∃ F : MaxF auth, B ⊆ F.val := by
  let T := univ.filter fun A ↦ B ⊆ A ∧ ¬auth A
  obtain ⟨F,hF,hmax⟩ := T.exists_max_image card ⟨B,by simp [T,b]⟩
  obtain ⟨sub,hf⟩ := (mem_filter.mp hF).2
  exact ⟨⟨F,hf,fun A ha f ↦ (eq_of_subset_of_card_le ha (hmax A
    (mem_filter.mpr ⟨mem_univ _,sub.trans ha,f⟩))).symm⟩,sub⟩

def condGap (auth : Finset P → Prop) (h : Profile P) : ℝ :=
  sInf (Set.range (fun B : MaxF auth ↦ cond h B.val)) -
    sSup (Set.range (fun A : MinQ auth ↦ cond h A.val))

theorem gap_extrema (ha : Access auth) {h : Profile P} (good : EntropyApproximable h) :
    ∃ (B : MaxF auth) (A : MinQ auth),
      condGap auth h = cond h B.val - cond h A.val ∧
      GapAt auth h (cond h A.val) (condGap auth h) := by
  have : Nonempty (MinQ auth) := (minQ_inside _ ha.full).nonempty
  have : Nonempty (MaxF auth) := (maxF_outside _ ha.empty).nonempty
  obtain ⟨A,_,a⟩ := univ.exists_max_image (fun A : MinQ auth ↦ cond h A.val) univ_nonempty
  obtain ⟨B,_,b⟩ := univ.exists_min_image (fun B : MaxF auth ↦ cond h B.val) univ_nonempty
  have lo : IsLeast (Set.range fun F : MaxF auth ↦ cond h F.val) (cond h B.val) :=
    ⟨Set.mem_range_self _, by rintro _ ⟨F,rfl⟩; exact b F (mem_univ _)⟩
  have hi : IsGreatest (Set.range fun M : MinQ auth ↦ cond h M.val) (cond h A.val) :=
    ⟨Set.mem_range_self _, by rintro _ ⟨M,rfl⟩; exact a M (mem_univ _)⟩
  rw [condGap, lo.csInf_eq, hi.csSup_eq]
  refine ⟨B,A,rfl,?_,?_⟩
  · intro S hs
    obtain ⟨M,sub⟩ := minQ_inside _ hs
    exact (cond_antitone good sub).trans (a M (mem_univ _))
  · intro S hs
    obtain ⟨F,sub⟩ := maxF_outside _ hs
    rw [add_sub_cancel]
    exact (b F (mem_univ _)).trans (cond_antitone good sub)

variable [Nonempty P]

theorem rate_formula (realize : PerfectRealization P) (ha : Access auth) :
    IsGreatest {d : ℝ | ∃ h : Profile P, EntropyApproximable h ∧
      cost h ≤ 1 ∧ h univ ≤ Fintype.card P ∧ d = condGap auth h} (rate auth) := by
  rw [rate, complexity_eq realize ha]
  have hr := zero_lt_one.trans_le (relaxed_one ha)
  constructor
  · obtain ⟨v,s,he,_⟩ := optimum ha
    let g : Profile P := fun C ↦ (relaxed auth)⁻¹ * v C
    have good : EntropyApproximable g := s.cone.smul_pos _ (inv_pos.mpr hr)
    refine ⟨g,good,cost_le ?_,?_,?_⟩
    · intro i
      exact (mul_le_mul_of_nonneg_left ((le_cost v i).trans_eq he) (inv_pos.mpr hr).le).trans_eq
        (inv_mul_cancel₀ hr.ne')
    · have b := joint_bound ha s univ
      rw [he,mul_comm] at b
      exact (inv_mul_le_iff₀ hr).mpr b
    · obtain ⟨B,A,eq,_⟩ := gap_extrema ha good
      have e (S : Finset P) : cond g S = (relaxed auth)⁻¹ * cond v S := by
        rw [cond,cond,mul_sub]
      rw [eq,e,e,s.forbidden _ B.property.1,s.qualified _ A.property.1,mul_one,mul_zero,sub_zero]
  · rintro _ ⟨h,good,le,_,rfl⟩
    obtain ⟨_,_,_,gap⟩ := gap_extrema ha good
    rw [← one_div, le_div_iff₀ hr,mul_comm]
    exact (gap_bound ha good gap).trans le

omit [Nonempty P] in
theorem partial_transfer (realize : PerfectRealization P) (ha : Access auth)
    {h : Profile P} (good : EntropyApproximable h) (hd : 0 < condGap auth h)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ ℓ : ℕ in Filter.atTop, ∃ S : FiniteScheme P, S.perfect auth ∧ S.k = 2 ^ ℓ ∧
      Uniform S ∧ ∀ i : P, Real.log (Nat.card (Set.range (S.share i))) ≤
        ℓ * Real.log 2 * (h {some i} / condGap auth h + ε) := by
  obtain ⟨_,_,_,gap⟩ := gap_extrema ha good
  exact gap_transfer realize ha good gap hd ε he

end
end Sharing
