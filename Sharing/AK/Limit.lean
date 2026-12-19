import Sharing.AK.Code
import Sharing.Optimum

open CsirmazAudit Finset Real Filter Topology
namespace Sharing.AK
noncomputable section
variable {E : Type} [DecidableEq E] [Fintype E]

theorem log_error {b u : ℕ → ℝ} {x : ℝ} (hb : ∀ n, 0 < b n) (hu : ∀ n, 0 ≤ u n)
    (ht : Tendsto b atTop atTop) (hx : Tendsto (fun n ↦ u n / b n) atTop (𝓝 x)) :
    Tendsto (fun n ↦ log (2 + u n) / b n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n ↦ log (b n) / b n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp ht
  have h2 := (((tendsto_const_nhds (x := (2 : ℝ))).div_atTop ht).add hx).div_atTop ht
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
    (fun n ↦ div_nonneg (log_nonneg (by linarith [hu n])) (hb n).le) ?_
  intro n
  simp only [← add_div]
  apply div_le_div_of_nonneg_right _ (hb n).le
  have hp : 0 < 2 + u n := by linarith [hu n]
  have hl := log_le_sub_one_of_pos (div_pos hp (hb n))
  rw [log_div hp.ne' (hb n).ne'] at hl
  linarith

theorem extension_bound {w : Finset (Option E) → ℝ} (good : EntropyApproximable w)
    (U : Finset E) (eq : w (insert none (U.image some)) = w (U.image some))
    (C : Finset (Option E)) : w C ≤ w (univ.image some) := by
  let A := insert none (U.image some)
  let B := (univ : Finset E).image some
  have e : A ∪ B = univ := by ext i; cases i <;> simp [A,B]
  have sub : U.image some ⊆ A ∩ B := subset_inter (subset_insert _ _)
    (image_mono some (subset_univ _))
  have h := cone_submod good A B
  rw [e,show w A = w (U.image some) from eq] at h
  apply (cone_mono good (subset_univ C)).trans
  change w univ ≤ w B
  linarith [cone_mono good sub]

omit [Fintype E] in
theorem extend_flat {D : ObservationLaw E} (flat : Flat D)
    (b : ℝ) (hb : 0 < b) (U Z : Finset E) :
    let v := fun A ↦ D.profile A / b
    ∃ w : Finset (Option E) → ℝ, EntropyApproximable w ∧
      (∀ A, w (A.image some) = v A) ∧ w (insert none (U.image some)) = v U ∧
      ∀ T, T ⊆ U →
        let a := info v U Z + (v (T ∪ Z) - v Z)
        a ≤ w (insert none (T.image some)) ∧
        w (insert none (T.image some)) ≤ a + log (2 + D.profile U) / b := by
  obtain ⟨n,hn,hk,⟨c⟩⟩ := covering flat U Z
  refine ⟨fun S ↦ c.withLabel.profile S / b,?_,?_,?_,?_⟩
  · simpa only [div_eq_inv_mul] using
      (entropyApproximable_profile c.withLabel).smul_pos _ (inv_pos.mpr hb)
  · intro A; simp only [c.old]
  · simp only [c.fresh_full]
  · intro T hT
    obtain ⟨lo,hi⟩ := c.interval flat hn hk T hT
    simpa only [info,add_div,sub_div] using And.intro (div_le_div_of_nonneg_right lo hb.le)
      (div_le_div_of_nonneg_right hi hb.le)

theorem flat_sequence {h : Finset E → ℝ} (good : EntropyApproximable h) :
    ∃ (b : ℕ → ℝ) (D : ℕ → ObservationLaw E), (∀ n, 0 < b n) ∧ (∀ n, Flat (D n)) ∧
      Tendsto b atTop atTop ∧ ∀ S,
        Tendsto (fun n ↦ (D n).profile S / b n) atTop (𝓝 (h S)) := by
  choose b D hlarge hb flat _ _ near using fun n : ℕ ↦
    flat_approx_large n good (1/((n:ℝ)+1)) (by positivity)
  refine ⟨b,D,hb,flat,tendsto_atTop_mono hlarge tendsto_natCast_atTop_atTop,fun S ↦ ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ dist_nonneg)
      (fun n ↦ by rw [Real.dist_eq]; exact (near n S).le)
end
end Sharing.AK
