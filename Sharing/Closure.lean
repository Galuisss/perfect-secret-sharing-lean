import Sharing.Cone

/-! Passage from bounds on extreme entropies to the full normalized Shannon region. -/
open CsirmazAudit Filter Real
namespace Sharing
noncomputable section
variable {E P : Type} [DecidableEq E] {D : ObservationLaw E}

theorem Band.shannon {h : Finset E → ℝ} {b ε : ℝ} (hb : Band D h b ε)
    (C : Finset E) :
    b * (h C - ε) ≤ D.profile C ∧ D.profile C ≤ b * (h C + ε) := by
  classical
  obtain ⟨lo,hi⟩ := hb C
  constructor
  · let μ := pushLaw (D.restrict C) D.law
    let t := b * (h C - ε)
    have bound (v) : μ.prob v * t ≤ negMulLog (μ.prob v) := by
      rcases eq_or_lt_of_le (μ.nonneg v) with hz | hz
      · simp [← hz]
      obtain ⟨x,rfl⟩ : ∃ x, D.restrict C x = v := by
        by_contra! e
        exact hz.ne' (by simp [μ, pushLaw, margin, e])
      have hu : μ.prob (D.restrict C x) ≤ exp (-t) := lo x
      have l := (log_le_iff_le_exp hz).mpr hu
      unfold Real.negMulLog
      rw [neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith) hz.le
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun v _ ↦ bound v)
    rw [← Finset.sum_mul, μ.total, one_mul] at sum
    exact sum
  · let : Fintype (Set.range (D.restrict C)) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card] at hi
    exact (entropy_margin_le_log_range (D.restrict C) D.law).trans hi

variable [Fintype P] [DecidableEq P] {auth : Finset P → Prop} {h : Finset (Option P) → ℝ}
variable {ε : ℝ} {ℓ : ℕ} {S : FiniteScheme P}

omit [Fintype P] in
theorem Realizes.entropy (r : Realizes auth h ε ℓ S) :
    S.secretEntropy = ℓ * Real.log 2 := by
  have hk := r.perfect.1
  rw [FiniteScheme.secretEntropy, funext r.uniform, entropy_uniform S.k (by omega), r.bits,
    Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

omit [Fintype P] in
theorem Realizes.pos (r : Realizes auth h ε ℓ S) : 0 < S.secretEntropy := by
  have hk := r.perfect.1
  rw [FiniteScheme.secretEntropy, funext r.uniform, entropy_uniform S.k (by omega)]
  exact log_pos (by exact_mod_cast (show 1 < S.k from hk))

omit [Fintype P] in
theorem Realizes.close (r : Realizes auth h ε ℓ S) (C : Finset (Option P)) :
    |normalized S C - h C| ≤ ε := by
  have hs := r.band.shannon C
  rw [← r.entropy] at hs
  apply abs_le.mpr
  unfold normalized
  rw [le_sub_iff_add_le, le_div_iff₀ r.pos, sub_le_iff_le_add, div_le_iff₀ r.pos]
  constructor <;> linarith [hs.1,hs.2]

def perfectRegion (auth : Finset P → Prop) : Set (Finset (Option P) → ℝ) :=
  {h | ∃ D : FiniteScheme P, D.perfect auth ∧ 0 < D.secretEntropy ∧ h = normalized D}

theorem closure_theorem (realize : PerfectRealization P) (access : Access auth) :
    closure (perfectRegion auth) = {v | Slice auth v} := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ (slice_closed auth)
    rintro _ ⟨D,hp,hs,rfl⟩
    exact normalized_slice hp hs
  · intro v hv
    rw [Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨ℓ,S,r⟩ := (realize access hv (δ/2) (half_pos hδ)).exists
    refine ⟨normalized S, ⟨S,r.perfect,r.pos,rfl⟩, (dist_pi_lt_iff hδ).mpr ?_⟩
    intro C
    rw [dist_comm,Real.dist_eq]
    exact (r.close C).trans_lt (half_lt_self hδ)

end
end Sharing
