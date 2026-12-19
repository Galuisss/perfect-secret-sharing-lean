import Sharing.Rate
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Vanishing relative recovery and privacy defects. -/
namespace Sharing
open CsirmazAudit Filter Topology Real
open scoped ENNReal Classical
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P] {auth : Finset P → Prop}

structure Asymptotic (auth : Finset P → Prop) (D : ℕ → FiniteScheme P) : Prop where
  grows : Tendsto (fun n ↦ (D n).secretEntropy) atTop atTop
  recovery : ∀ A, auth A → Tendsto (fun n ↦ cond (normalized (D n)) A) atTop (𝓝 0)
  privacy : ∀ B, ¬auth B → Tendsto (fun n ↦ cond (normalized (D n)) B) atTop (𝓝 1)

def asymptoticCost (D : ℕ → FiniteScheme P) : ℝ≥0∞ :=
  liminf (fun n ↦ ENNReal.ofReal (cost (normalized (D n)))) atTop

theorem asymptotic_lower (ha : Access auth) {D : ℕ → FiniteScheme P} (ok : Asymptotic auth D) :
    ENNReal.ofReal (relaxed auth) ≤ asymptoticCost D := by
  let t := relaxed auth
  have ht : 0 < t := zero_lt_one.trans_le (relaxed_one ha)
  by_contra! h
  have hfin := (h.trans_le le_top).ne
  have hlt := (ENNReal.lt_ofReal_iff_toReal_lt hfin).mp h
  let δ := (t - (asymptoticCost D).toReal) / (4*t)
  have hd : 0 < δ := div_pos (sub_pos.mpr hlt) (by positivity)
  have recov : ∀ᶠ n in atTop, ∀ A : Finset P, auth A → cond (normalized (D n)) A ≤ δ := by
    rw [eventually_all]
    intro A
    by_cases a : auth A
    · exact ((ok.recovery A a).eventually_lt_const hd).mono fun _ he _ ↦ he.le
    · simp [a]
  have priv : ∀ᶠ n in atTop, ∀ B : Finset P, ¬auth B →
      δ + (1-2*δ) ≤ cond (normalized (D n)) B := by
    rw [eventually_all]
    intro B
    by_cases b : auth B
    · simp [b]
    · exact ((ok.privacy B b).eventually_const_lt (show δ + (1-2*δ) < 1 by linarith)).mono
        fun _ he _ ↦ he.le
  have lb : ENNReal.ofReal (t * (1-2*δ)) ≤ asymptoticCost D := by
    refine le_liminf_of_le (h := ?_)
    filter_upwards [recov,priv,ok.grows.eventually (eventually_gt_atTop 0)] with n r p hn
    have good : EntropyApproximable (normalized (D n)) := by
      unfold normalized
      simpa only [div_eq_inv_mul] using (entropyApproximable_profile (D n).observations).smul_pos _
        (inv_pos.mpr hn)
    exact ENNReal.ofReal_le_ofReal (gap_bound ha good (a := δ) ⟨r,p⟩)
  have eq : t * (1-2*δ) = (t + (asymptoticCost D).toReal) / 2 := by
    unfold δ; field_simp; ring
  have hl := (ENNReal.ofReal_le_iff_le_toReal hfin).mp lb
  unfold t at *
  linarith

theorem sequence_minimum (realize : PerfectRealization P) (ha : Access auth) :
    IsLeast {c | ∃ D, Asymptotic auth D ∧ c = asymptoticCost D}
      (ENNReal.ofReal (relaxed auth)) := by
  let δ (n : ℕ) := 1 / ((n : ℝ)+1)
  have ev (n : ℕ) : ∃ D : FiniteScheme P, D.perfect auth ∧ 0 < D.secretEntropy ∧
      n ≤ D.secretEntropy ∧ cost (normalized D) ≤ relaxed auth + δ n := by
    have hg := tendsto_natCast_atTop_atTop.atTop_mul_const (log_pos (by norm_num : (1 : ℝ) < 2))
    obtain ⟨ℓ,⟨D,hp,hk,hu,hs,hle,hhi⟩,hl⟩ :=
      ((near_optimal realize ha (δ n) (by unfold δ; positivity)).and
       (hg.eventually (eventually_ge_atTop (n : ℝ)))).exists
    refine ⟨D,hp,hs,?_,hle.trans hhi⟩
    rw [(uniform_entropy_eq hp hu).1,hk,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    exact hl
  choose D hp hs hg hc using ev
  have sl (n) := normalized_slice (hp n) (hs n)
  have ok : Asymptotic auth D := by
    refine ⟨tendsto_atTop_mono hg tendsto_natCast_atTop_atTop,?_,?_⟩
    · intro A a
      simpa only [funext fun n ↦ (sl n).qualified A a] using
        (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ)))
    · intro B b
      simpa only [funext fun n ↦ (sl n).forbidden B b] using
        (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℕ)))
  have lim : Tendsto (fun n ↦ cost (normalized (D n))) atTop (𝓝 (relaxed auth)) := by
    have up : Tendsto (fun n ↦ relaxed auth + δ n) atTop (𝓝 (relaxed auth)) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := relaxed auth)).add
          (show Tendsto δ atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up
      (fun n ↦ relaxed_le ha (sl n)) hc
  refine ⟨⟨D,ok,(ENNReal.continuous_ofReal.continuousAt.tendsto.comp lim).liminf_eq.symm⟩,?_⟩
  rintro _ ⟨S,hS,rfl⟩
  exact asymptotic_lower ha hS

end
end Sharing
