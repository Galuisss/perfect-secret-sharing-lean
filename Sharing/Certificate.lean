import Sharing.Separation

/-! One unconditional information inequality at the exact optimal rate. -/
open CsirmazAudit Finset
namespace Sharing
noncomputable section
open scoped Classical
variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P] {auth : Finset P → Prop}

abbrev Test (auth : Finset P → Prop) := MaxF auth × MinQ auth × P

def slack (auth : Finset P → Prop) (r : ℝ) (h : Profile P) (j : Test auth) : ℝ :=
  r * h {some j.2.2} - (cond h j.1.val - cond h j.2.1.val)

theorem slack_weights (ha : Access auth) :
    ∃ w : Weights (Test auth), ∀ h : Profile P, EntropyApproximable h →
      0 ≤ w.mean (slack auth (relaxed auth)⁻¹ h) := by
  let L := slack auth (relaxed auth)⁻¹
  let T := L '' {v : Profile P | EntropyApproximable v}
  have cv : Convex ℝ T := by
    rintro _ ⟨v,hv,rfl⟩ _ ⟨u,hu,rfl⟩ a b ha hb _
    refine ⟨_,(EntropyApproximable.mul_nonneg hv _ ha).add
      (EntropyApproximable.mul_nonneg hu _ hb),?_⟩
    ext j
    simp only [L,slack,cond,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hz : 0 ∈ T := by
    refine ⟨_,entropyApproximable_zero,?_⟩
    ext j
    simp [L,slack,cond]
  have valid : ∀ v ∈ T, ∃ i, 0 ≤ v i := by
    rintro _ ⟨h,good,rfl⟩
    obtain ⟨B,A,eq,gap⟩ := gap_extrema ha good
    obtain ⟨i,e⟩ := cost_attained h
    refine ⟨(B,A,i),sub_nonneg.mpr ?_⟩
    change cond h B.val - cond h A.val ≤ _ * h {some i}
    rw [← eq, ← e, le_inv_mul_iff₀ (zero_lt_one.trans_le (relaxed_one ha))]
    exact gap_bound ha good gap
  obtain ⟨w,hw⟩ := separate_weights T cv hz valid
  exact ⟨w,fun h good ↦ hw _ ⟨h,good,rfl⟩⟩

def Certifies (auth : Finset P → Prop) (r : ℝ) : Prop :=
  ∃ (wB : Weights (MaxF auth)) (μA : Weights (MinQ auth)) (π : Weights P),
    ∀ D : ObservationLaw (Option P),
      wB.mean (fun B ↦ cond D.profile B.val) - μA.mean (fun A ↦ cond D.profile A.val) ≤
        r * π.mean (fun i ↦ D.profile {some i})

theorem certificate_exists (ha : Access auth) : Certifies auth (relaxed auth)⁻¹ := by
  obtain ⟨w,hw⟩ := slack_weights ha
  refine ⟨w.marginal Prod.fst, w.marginal (fun j ↦ j.2.1), w.marginal (fun j ↦ j.2.2), ?_⟩
  intro D
  rw [Weights.mean_marginal,Weights.mean_marginal,Weights.mean_marginal]
  have h := hw _ (entropyApproximable_profile D)
  simp only [Weights.mean, slack, mul_sub, sum_sub_distrib] at h
  apply sub_le_iff_le_add.mpr
  simp only [Weights.mean, Function.comp_apply]
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm (relaxed auth)⁻¹]
  linarith

theorem certificate_optimal (ha : Access auth) {r : ℝ} (cert : Certifies auth r) :
    rate auth ≤ r := by
  classical
  obtain ⟨wB, μA, π, hc⟩ := cert
  have bound (D : FiniteScheme P) (hp : D.perfect auth) (hs : 0 < D.secretEntropy) :
      1 ≤ r * π.mean (fun i ↦ normalized D {some i}) := by
    have eqA (A : MinQ auth) : cond D.observations.profile A.val = 0 := by
      simp [cond,D.observation_access hp A.val, A.property.1]
    have eqB (B : MaxF auth) : cond D.observations.profile B.val = D.secretEntropy := by
      simp [cond,D.observation_access hp B.val, B.property.1]
    have b := hc D.observations
    rw [funext eqA, funext eqB, Weights.mean_const, Weights.mean_const, sub_zero] at b
    simp only [normalized,Weights.mean,← mul_div_assoc,← sum_div]
    rw [le_div_iff₀ hs, one_mul]
    exact b
  obtain ⟨D,hp,_,hs⟩ := perfect_scheme_exists ha
  have pos : 0 < D.secretEntropy := by rw [hs]; exact Real.log_pos (by norm_num)
  have hr : 0 < r := by
    by_contra! hn
    have hl : 0 ≤ π.mean (fun i ↦ normalized D {some i}) :=
      sum_nonneg fun i _ ↦ mul_nonneg (π.pos i)
        (cone_nonneg (normalized_slice hp pos).cone _)
    exact (not_le.mpr zero_lt_one) ((bound D hp pos).trans (mul_nonpos_of_nonpos_of_nonneg hn hl))
  have lb : r⁻¹ ≤ complexity auth := by
    apply le_csInf (show (complexities auth).Nonempty from ⟨_,D,hp,pos,rfl⟩)
    rintro _ ⟨S,hs,hpos,rfl⟩
    rw [← one_div, div_le_iff₀ hr, mul_comm]
    exact (bound S hs hpos).trans (mul_le_mul_of_nonneg_left
      (π.mean_le fun i ↦ le_cost _ i) hr.le)
  exact (inv_le_inv₀ ((inv_pos.mpr hr).trans_le lb) (inv_pos.mpr hr)).mpr lb |>.trans_eq
    (inv_inv _)

theorem single_inequality (realize : PerfectRealization P) (ha : Access auth) :
    IsLeast {r : ℝ | Certifies auth r} (rate auth) := by
  refine ⟨?_,fun _ h ↦ certificate_optimal ha h⟩
  rw [rate,complexity_eq realize ha]
  exact certificate_exists ha

end
end Sharing
