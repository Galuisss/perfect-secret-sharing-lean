import Sharing.Closure

/-! Subtract the authorized uncertainty and cap the residual secret. -/
open CsirmazAudit Finset Real Filter
namespace Sharing
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P]
variable {auth : Finset P → Prop} {h : Finset (Option P) → ℝ}

structure GapAt (auth : Finset P → Prop) (h : Finset (Option P) → ℝ) (a d : ℝ) : Prop where
  qualified : ∀ A, auth A → cond h A ≤ a
  forbidden : ∀ B, ¬auth B → a + d ≤ cond h B

private theorem subtract_cap (good : EntropyApproximable h) {a : ℝ} (ha : 0 ≤ a)
    (has : a ≤ h {none}) :
    ∃ g, EntropyApproximable g ∧
      (∀ A, cond g A = max 0 (cond h A - a)) ∧
      (∀ A : Finset P, g (A.image some) ≤ h (A.image some)) := by
  let g (S : Finset (Option P)) := min (h (insert none S)) (h S + a) - a
  refine ⟨g, ?_, ?_, ?_⟩
  · have ext := ((good.principal none a ha).conditional none).reindex
      (some : Option P → Option (Option P))
    have old (S : Finset (Option P)) : oldPart (insert none (S.image some)) = S := by
      ext i; simp
    have e : oldPart ({none} : Finset (Option (Option P))) = ∅ := by ext; simp
    have hn : principalProfile h none a {none} = a := by
      rw [principalProfile, ite_eq_left (mem_singleton_self _), e, insert_empty_eq, cone_empty good, zero_add,
        min_eq_right has]
    simp only [hn] at ext
    simpa only [g, principalProfile, mem_insert_self, ite_true, old] using ext
  · intro A
    unfold cond g
    rw [insert_idem, min_eq_left (by linarith)]
    rcases le_total (h (insert none (A.image some))) (h (A.image some) + a) with hl|hl
    · rw [min_eq_left hl, max_eq_left (by linarith)]; ring
    · rw [min_eq_right hl, max_eq_right (by linarith)]; ring
  · intro A
    exact sub_le_iff_le_add.mpr (min_le_right _ _)

private theorem keep_cap (good : EntropyApproximable h) {d : ℝ} (hd : 0 < d) :
    ∃ g, EntropyApproximable g ∧ (∀ A, cond g A = min (cond h A) d) ∧
      (∀ A : Finset P, g (A.image some) = h (A.image some)) := by
  let f : Option P → Option (Option P) := Option.map some
  let g (S : Finset (Option P)) := principalProfile h none d (S.image f)
  have old (A : Finset P) : oldPart ((A.image some).image f) = A.image some := by
    ext i
    cases i <;> simp [f, image_image, Function.comp_def]
  have old' (A : Finset P) : oldPart (insert none ((A.image some).image f)) = A.image some := by
    ext i
    cases i <;> simp [f, image_image, Function.comp_def]
  have same (A : Finset P) : g (A.image some) = h (A.image some) := by
    have no : none ∉ (A.image some).image f := by simp [f, image_image, Function.comp_def]
    unfold g
    rw [principalProfile, ite_eq_right no, old]
  refine ⟨g, (good.principal none d hd.le).reindex f, ?_, same⟩
  intro A
  rw [cond, same]
  unfold g
  rw [image_insert, show f none = none by rfl, principalProfile,
    ite_eq_left (mem_insert_self _ _), old', cond]
  rcases le_total (h (insert none (A.image some))) (h (A.image some) + d) with hl|hl
  · rw [min_eq_left hl, min_eq_left (by linarith)]
  · rw [min_eq_right hl, min_eq_right (by linarith)]; ring

theorem normalize_gap (access : Access auth) (good : EntropyApproximable h)
    {a d : ℝ} (gap : GapAt auth h a d) (hd : 0 < d) :
    ∃ v, Slice auth v ∧ ∀ i : P, v {some i} ≤ h {some i} / d := by
  have ha : 0 ≤ a :=
    (sub_nonneg.mpr (cone_mono good (subset_insert _ _))).trans (gap.qualified _ access.full)
  have has := gap.forbidden ∅ access.empty
  simp only [cond, image_empty, insert_empty_eq, cone_empty good, sub_zero] at has
  obtain ⟨g,hg,gc,gle⟩ := subtract_cap good ha (by linarith)
  obtain ⟨w,hw,wc,weq⟩ := keep_cap hg hd
  let v (S : Finset (Option P)) := d⁻¹ * w S
  have hv : EntropyApproximable v := hw.smul_pos _ (inv_pos.mpr hd)
  have eq (A) : cond v A = d⁻¹ * min (max 0 (cond h A - a)) d := by
    rw [← gc A, ← wc A, cond, cond, mul_sub]
  have no (A) (hn : ¬auth A) : cond v A = 1 := by
    rw [eq A, min_eq_right (le_max_of_le_right (by linarith [gap.forbidden A hn])),
      inv_mul_cancel₀ hd.ne']
  refine ⟨v, ⟨hv, ?_, ?_, no⟩, ?_⟩
  · simpa [cond,cone_empty hv] using no ∅ access.empty
  · intro A hy
    rw [eq A, max_eq_left (sub_nonpos.mpr (gap.qualified A hy)), min_eq_left hd.le, mul_zero]
  · intro i
    have hl := (weq {i}).trans_le (gle {i})
    simp only [image_singleton] at hl
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hl (inv_pos.mpr hd).le

theorem gap_transfer (realize : PerfectRealization P) (access : Access auth)
    (good : EntropyApproximable h) {a d : ℝ} (gap : GapAt auth h a d) (hd : 0 < d)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ ℓ : ℕ in atTop, ∃ S : FiniteScheme P, S.perfect auth ∧ S.k = 2 ^ ℓ ∧
      (∀ s, margin S.secret S.law.prob s = 1 / (S.k : ℝ)) ∧
      ∀ i : P, log (Nat.card (Set.range (S.share i))) ≤
        ℓ * Real.log 2 * (h {some i} / d + ε) := by
  obtain ⟨v,hv,hle⟩ := normalize_gap access good gap hd
  filter_upwards [realize access hv ε he] with ℓ hℓ
  obtain ⟨S,r⟩ := hℓ
  refine ⟨S,r.perfect,r.bits,r.uniform,fun i ↦ ?_⟩
  let C : Finset (Option P) := {some i}
  let f : Set.range (S.observations.restrict C) → Set.range (S.share i) :=
    fun z ↦ ⟨z.val ⟨some i,mem_singleton_self _⟩, by obtain ⟨_,x,rfl⟩ := z; exact ⟨x,rfl⟩⟩
  have surj : Function.Surjective f := by
    rintro ⟨_,x,rfl⟩
    exact ⟨⟨_,Set.mem_range_self x⟩,rfl⟩
  have hne : Nonempty S.Outcome := by by_contra! e; simpa using S.law.total
  have : Nonempty (Set.range (S.share i)) := ⟨⟨_, Set.mem_range_self (Classical.arbitrary S.Outcome)⟩⟩
  refine le_trans ?_ ((r.band C).2.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (hle i) _) (by rw [← r.entropy]; exact r.pos.le)))
  exact log_le_log (by exact_mod_cast Nat.card_pos)
    (by exact_mod_cast Nat.card_le_card_of_surjective f surj)

end
end Sharing
