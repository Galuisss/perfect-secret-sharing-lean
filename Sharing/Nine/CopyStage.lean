import Sharing.Nine.Ambient
import Sharing.Nine.Certificate
import Sharing.Nine.CopyCone

open CsirmazAudit Finset

namespace Sharing.Nine

private abbrev F := Fin 21

private def copyIndex (i : F) : F ⊕ F :=
  if i = 16 then .inr 14 else if i = 17 then .inr 15 else if i = 18 then .inr 4 else .inl i

private def translate (a : ℕ) : Finset (F ⊕ F) := (maskSet 21 a).image copyIndex

private def K : Finset F := maskSet 21 (copyBaseMask ||| contractionMask)

private def sourcePart (a : ℕ) : Finset F := maskSet 21 (a &&& copySourceMask)
private def basePart (a : ℕ) : Finset F := maskSet 21 ((a &&& copyBaseMask) ||| contractionMask)

private def oldPart (a : ℕ) : Finset F := maskSet 21 (a &&& copyOldMask)

private def copyPart (a : ℕ) : Finset F :=
  maskSet 21 ((if a.testBit 16 then 2^14 else 0) |||
    (if a.testBit 17 then 2^15 else 0) ||| (if a.testBit 18 then 2^4 else 0))

private def EqCopy (a : ℕ) : Prop :=
  translate (a ||| contractionMask) = leftSet (maskSet 21 (a ||| contractionMask)) ∧
  translate (renameCopy a ||| contractionMask) = rightSet (sourcePart a) ∪ leftSet (basePart a) ∧
  sourcePart a ∪ basePart a = maskSet 21 (a ||| contractionMask) ∧
  basePart a ⊆ K

private def EqIndep (a b : ℕ) : Prop :=
  let A := translate (a ||| contractionMask) ∪ leftSet K
  let B := translate (b ||| contractionMask) ∪ leftSet K
  (A = leftSet (oldPart a) ∪ leftSet K ∧ B = rightSet (copyPart b) ∪ leftSet K) ∨
  (B = leftSet (oldPart b) ∪ leftSet K ∧ A = rightSet (copyPart a) ∪ leftSet K)

private def CopyCheck (r : CertificateRow) : Prop :=
  match r with
  | .copy a _ => EqCopy a
  | .indep a b _ => EqIndep a b
  | _ => True

private instance (r : CertificateRow) : Decidable (CopyCheck r) := by
  cases r <;> unfold CopyCheck EqCopy EqIndep <;> infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem checks : certificateRows.all (fun r => decide (CopyCheck r)) = true := by
  decide

private theorem translate_or (a b : ℕ) : translate (a ||| b) = translate a ∪ translate b := by
  simp [translate,Finset.image_union]

private theorem translate_old (a : ℕ) (ha : a < 2^16) :
    translate a = leftSet (maskSet 21 a) := by
  rw [translate, leftSet, Finset.map_eq_image]
  apply Finset.image_congr
  intro i hi
  have hv : i.val < 16 := by
    by_contra! hn
    have h := Nat.testBit_eq_false_of_lt
      (ha.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hn))
    simp [maskSet,h] at hi
  unfold copyIndex
  split_ifs with h16 h17 h18
  · subst i; omega
  · subst i; omega
  · subst i; omega
  · rfl

private theorem translate_base :
    translate (copyBaseMask ||| contractionMask) = leftSet K := by
  exact translate_old _ (by decide)

private theorem leftSet_union (A B : Finset F) : leftSet (A ∪ B) = leftSet A ∪ leftSet B := by
  simp [leftSet,Finset.map_union]

private theorem conditional_indep {f : Finset F → ℝ} {H : Finset (F ⊕ F) → ℝ}
    (hH : CopyExtension f K H) {A B : Finset (F ⊕ F)} {X Y : Finset F}
    (ha : A ∪ leftSet K = leftSet X ∪ leftSet K)
    (hb : B ∪ leftSet K = rightSet Y ∪ leftSet K) :
    H (A ∪ B ∪ leftSet K) + H (leftSet K) = H (A ∪ leftSet K) + H (B ∪ leftSet K) := by
  have hs (a b k : Finset (F ⊕ F)) : a ∪ b ∪ k = (a ∪ k) ∪ (b ∪ k) := by
    ext i
    simp only [Finset.mem_union]
    tauto
  rw [hs, ha, hb, ← hs, ← leftSet_union]
  exact hH.independent X Y

theorem copy_stage {f : Finset F → ℝ} (hf : EntropyApproximable f) :
    ∃ G : Finset F → ℝ, EntropyApproximable G ∧ Preserves f G (2^16) ∧
      (∀ a w, CertificateRow.copy a w ∈ certificateRows →
        (copyForm a).eval (view G) = 0) ∧
      (∀ a b w, CertificateRow.indep a b w ∈ certificateRows →
        0 ≤ (indepForm a b).eval (view G)) := by
  classical
  obtain ⟨H,hH⟩ := copy_extension hf K
  let G (S : Finset F) := H (S.image copyIndex)
  refine ⟨G, hH.cone.reindex copyIndex, ?_, ?_, ?_⟩
  · intro a ha
    change H (translate a) = _
    rw [translate_old a ha, hH.old]
  · intro a w hr
    have hc := List.all_eq_true.mp checks _ hr
    have he : CopyCheck (CertificateRow.copy a w) :=
      @of_decide_eq_true _ (instDecidableCopyCheck _) hc
    obtain ⟨e₁,e₂,e₃,e₄⟩ : EqCopy a := he
    simp only [copyForm, Form.eval, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
      Int.cast_one, Int.cast_neg, one_mul, neg_mul, add_zero]
    change H (translate (a ||| contractionMask)) + -H (translate (renameCopy a ||| contractionMask)) = 0
    rw [e₁,e₂,hH.old,hH.marginal _ _ e₄,e₃,add_neg_cancel]
  · intro a b w hr
    have hc := List.all_eq_true.mp checks _ hr
    have hEq : CopyCheck (CertificateRow.indep a b w) := @of_decide_eq_true _ (instDecidableCopyCheck _) hc
    change EqIndep a b at hEq
    let A := translate (a ||| contractionMask)
    let B := translate (b ||| contractionMask)
    have hcond : H (A ∪ B ∪ leftSet K) + H (leftSet K) =
        H (A ∪ leftSet K) + H (B ∪ leftSet K) := by
      rcases hEq with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · exact conditional_indep hH ha hb
      · simpa [Finset.union_comm A B, add_comm] using conditional_indep hH ha hb
    have h := conditional_difference_nonneg H hH.cone A B (leftSet K)
    have e₁ : translate (a ||| b ||| contractionMask) = A ∪ B := by
      simp [A,B,translate_or,Finset.union_assoc,Finset.union_left_comm,Finset.union_comm]
    have e₂ : translate (a ||| copyBaseMask ||| contractionMask) = A ∪ leftSet K := by
      rw [← translate_base]
      simp [A,translate_or,Finset.union_assoc,Finset.union_left_comm,Finset.union_comm]
    simp only [indepForm, Form.eval, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
      Int.cast_one, Int.cast_neg, one_mul, neg_mul, add_zero]
    change 0 ≤ H (translate (a ||| b ||| contractionMask)) +
      (H (translate (copyBaseMask ||| contractionMask)) +
        (-H B + -H (translate (a ||| copyBaseMask ||| contractionMask))))
    rw [e₁, e₂, translate_base]
    linarith

end Sharing.Nine
