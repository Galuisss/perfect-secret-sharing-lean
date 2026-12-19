import Sharing.Nine.CopyStage

/-! The ordered extensions establishing the nine-participant dual bound. -/
open Finset CsirmazAudit

namespace Sharing.Nine

private def initial (h : Finset E → ℝ) (S : Finset (Fin 21)) :=
  h (S.image fun i => (⟨i.val % 10, Nat.mod_lt _ (by decide)⟩ : E))

private theorem initial_old (h : Finset E → ℝ) {a : ℕ} (ha : a < 2^10) :
    initial h (maskSet 21 a) = h (maskSet 10 a) := by
  rw [initial, ← maskSet_old a ha, Finset.map_eq_image, Finset.image_image]
  congr 1
  calc
    _ = (maskSet 10 a).image id := by
      apply Finset.image_congr
      intro i _
      apply Fin.ext
      exact Nat.mod_eq_of_lt i.isLt
    _ = _ := Finset.image_id

private def SmallCopyForm (r : CertificateRow) : Prop :=
  match r with
  | .copy _ _ | .indep _ _ _ => ∀ x ∈ r.form, x.1 < 2^19
  | _ => True

private instance (r : CertificateRow) : Decidable (SmallCopyForm r) := by
  cases r <;> unfold SmallCopyForm <;> infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem rows_copy_small : certificateRows.all (fun r => decide (SmallCopyForm r)) = true := by
  decide

private theorem copy_form_small {a : ℕ} {w : ℤ} (hr : CertificateRow.copy a w ∈ certificateRows) :
    ∀ x ∈ copyForm a, x.1 < 2^19 :=
  of_decide_eq_true (List.all_eq_true.mp rows_copy_small _ hr)

private theorem indep_form_small {a b : ℕ} {w : ℤ} (hr : CertificateRow.indep a b w ∈ certificateRows) :
    ∀ x ∈ indepForm a b, x.1 < 2^19 :=
  of_decide_eq_true (List.all_eq_true.mp rows_copy_small _ hr)

private theorem keep_ak {g H : Finset (Fin 21) → ℝ} {p B : ℕ} (hp : p ∈ knownAK)
    (pres : Preserves g H B) (hb : 2^p ≤ B)
    (h : ∀ i ≤ 3, (akForm p i).eval (view g) = 0) :
    ∀ i ≤ 3, (akForm p i).eval (view H) = 0 := by
  intro i hi
  exact (preserves_form pres _ (fun x hx => (akForm_bound hp hi x hx).trans_le hb)).trans (h i hi)

theorem certificate_extension {h : Finset E → ℝ} (hh : EntropyApproximable h) :
    ∃ H : Finset (Fin 21) → ℝ, CertificateExtension h H := by
  have h0 : EntropyApproximable (initial h) := hh.reindex _
  obtain ⟨f11,h11,e11,a11⟩ := ak_step h0 11 (by decide)
  obtain ⟨f12,h12,e12,a12⟩ := ak_step h11 12 (by decide)
  obtain ⟨f13,h13,e13,a13⟩ := ak_step h12 13 (by decide)
  obtain ⟨f14,h14,e14,a14⟩ := ak_step h13 14 (by decide)
  obtain ⟨f15,h15,e15,a15⟩ := ak_step h14 15 (by decide)
  obtain ⟨f16,h16,e16,a16⟩ := ak_step h15 16 (by decide)
  obtain ⟨g,hg,eg,cg,ig⟩ := copy_stage h16
  obtain ⟨f20,h20,e20,a20⟩ := ak_step hg 20 (by decide)
  obtain ⟨f21,h21,e21,a21⟩ := ak_step h20 21 (by decide)
  have pg := e20.trans e21 (by decide)
  have p16 := eg.trans pg (by decide)
  have p15 := e16.trans p16 (by decide)
  have p14 := e15.trans p15 (by decide)
  have p13 := e14.trans p14 (by decide)
  have p12 := e13.trans p13 (by decide)
  have p11 := e12.trans p12 (by decide)
  have p0 := e11.trans p11 (by decide)
  refine ⟨f21, ⟨h21,?_,?_,?_,?_⟩⟩
  · intro a ha
    exact (p0 a ha).trans (initial_old h ha)
  · intro p i hp hi
    simp [knownAK] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact keep_ak (by decide) p11 (by decide) a11 i hi
    · exact keep_ak (by decide) p12 (by decide) a12 i hi
    · exact keep_ak (by decide) p13 (by decide) a13 i hi
    · exact keep_ak (by decide) p14 (by decide) a14 i hi
    · exact keep_ak (by decide) p15 (by decide) a15 i hi
    · exact keep_ak (by decide) p16 (by decide) a16 i hi
    · exact keep_ak (by decide) e21 (by decide) a20 i hi
    · exact a21 i hi
  · intro a w ha
    exact (preserves_form pg _ (copy_form_small ha)).trans (cg a w ha)
  · intro a b w hab
    change 0 ≤ (indepForm a b).eval (fun a => f21 (maskSet 21 a))
    rw [preserves_form pg _ (indep_form_small hab)]
    exact ig a b w hab

theorem nine_dual_inequality (h : Finset E → ℝ) (hh : EntropyApproximable h)
    (hp : portEquations h) : weightedSingletons h := by
  obtain ⟨H,hH⟩ := certificate_extension hh
  exact checked_certificate hH hp

end Sharing.Nine
