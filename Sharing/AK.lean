import Sharing.AK.Limit

open CsirmazAudit Finset Real Filter Topology
namespace Sharing
open AK
noncomputable section

/-- Ahlswede–Körner extension simultaneously for all subtuples of U. -/
theorem ak_extension {E : Type} [Fintype E] [DecidableEq E] {h : Finset E → ℝ}
    (hh : EntropyApproximable h) (U Z : Finset E) :
    ∃ H : Finset (Option E) → ℝ, EntropyApproximable H ∧ (∀ S, H (S.image some) = h S) ∧
      H (insert none (U.image some)) = h U ∧
      ∀ T, T ⊆ U → H (insert none (T.image some)) - H {none} = h (T ∪ Z) - h Z := by
  obtain ⟨b,D,hb,hflat,ht,lim⟩ := flat_sequence hh
  choose w good old full bounds using fun n ↦ extend_flat (hflat n) (b n) (hb n) U Z
  let K : Set (Finset (Option E) → ℝ) := Set.Icc 0 (fun _ ↦ h univ + 1)
  have ev : ∀ᶠ n in atTop, w n ∈ K := by
    filter_upwards [(lim univ).eventually_lt_const (lt_add_one _)] with n hn
    have hf := (full n).trans (old n U).symm
    exact ⟨cone_nonneg (good n), fun C ↦
      (extension_bound (good n) U hf C).trans ((old n univ).le.trans hn.le)⟩
  have hc : IsCompact K := isCompact_Icc
  obtain ⟨H,_,φ,hφ,conv⟩ := hc.tendsto_subseq' ev.frequently
  have convH := tendsto_pi_nhds.mp conv
  refine ⟨H,cone_closed.mem_of_tendsto conv (.of_forall (fun n ↦ good (φ n))),?_,?_,?_⟩
  · intro S
    apply tendsto_nhds_unique (convH (S.image some))
    simpa only [Function.comp_def,old] using (lim S).comp hφ.tendsto_atTop
  · apply tendsto_nhds_unique (convH (insert none (U.image some)))
    simpa only [Function.comp_def,full] using (lim U).comp hφ.tendsto_atTop
  · have err := log_error hb (u := fun n ↦ (D n).profile U)
      (fun n ↦ cone_nonneg (entropyApproximable_profile (D n)) U) ht (lim U)
    have eq (S : Finset E) (hS : S ⊆ U) :
        H (insert none (S.image some)) = info h U Z + (h (S ∪ Z) - h Z) := by
      have L := (((lim U).add (lim Z)).sub (lim (U ∪ Z))).add ((lim (S ∪ Z)).sub (lim Z))
      have R := L.add err
      rw [add_zero] at R
      apply tendsto_nhds_unique (convH _)
      exact (tendsto_of_tendsto_of_tendsto_of_le_of_le
        (f := fun n ↦ w n (insert none (S.image some))) L R (fun n ↦ (bounds n S hS).1)
        (fun n ↦ (bounds n S hS).2)).comp hφ.tendsto_atTop
    have hz := eq ∅ (empty_subset _)
    simp only [image_empty,insert_empty_eq,empty_union,sub_self,add_zero] at hz
    intro T hT
    rw [eq T hT,hz,add_sub_cancel_left]

end
end Sharing
