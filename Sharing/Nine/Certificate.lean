import Sharing.Nine.CertificateData

open Finset CsirmazAudit

namespace Sharing.Nine

def portEquations (h : Finset E → ℝ) : Prop :=
  ∀ A : Finset E, dealer ∉ A → h (insert dealer A) - h A =
    ((rankD (insert dealer A) : ℝ) - rankD A) * h {dealer}

def weightedSingletons (h : Finset E → ℝ) : Prop :=
  672 * h {dealer} ≤ 60 * h {0} + 64 * h {1} + 27 * h {2} + 201 * h {3} + 135 * h {4} +
    64 * h {6} + 74 * h {7} + 41 * h {8} + 4 * h {9}

private def targetForm : Form :=
  [(1,60),(2,64),(4,27),(8,201),(16,135),(32,-672),(64,64),(128,74),(256,41),(512,4)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rows_valid : certificateRows.all (fun r => decide r.Valid) = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem certificate_sum :
    (Form.normalize (certificateRows.flatMap CertificateRow.scaled)) = targetForm := by decide

theorem conditional_difference_nonneg {F : Type} [Fintype F] [DecidableEq F] (h : Finset F → ℝ)
    (hh : EntropyApproximable h) (A B C : Finset F) :
    h (A ∪ B ∪ C) - h (B ∪ C) ≤ h (A ∪ B) - h B := by
  have hs := cone_submod hh (A ∪ B) (B ∪ C)
  have hu : (A ∪ B) ∪ (B ∪ C) = A ∪ B ∪ C := by
    ext i
    simp only [mem_union]
    tauto
  have hi : B ⊆ (A ∪ B) ∩ (B ∪ C) := by
    intro i hi
    simp [hi]
  rw [hu] at hs
  linarith [cone_mono hh hi]

private theorem triple_nonneg {n : ℕ} (h : Finset (Fin n) → ℝ) (hh : EntropyApproximable h)
    (P X Y Z : Finset (Fin n)) :
    0 ≤ h (P ∪ X) + h (P ∪ Y) + h (X ∪ Z) + h (Y ∪ Z) -
      h (P ∪ Z) - h X - h Y - h (X ∪ Y ∪ Z) := by
  have hs := cone_submod hh (P ∪ X ∪ Z) (P ∪ Y ∪ Z)
  have hu : (P ∪ X ∪ Z) ∪ (P ∪ Y ∪ Z) = P ∪ (X ∪ Y ∪ Z) := by
    ext i
    simp only [mem_union]
    tauto
  have hi : P ∪ Z ⊆ (P ∪ X ∪ Z) ∩ (P ∪ Y ∪ Z) := by
    intro i hi
    simp only [mem_union, mem_inter] at *
    tauto
  rw [hu] at hs
  linarith [conditional_difference_nonneg h hh P X Z,
    conditional_difference_nonneg h hh P Y Z, cone_mono hh hi,
    cone_mono hh (subset_union_right (s₁ := P) (s₂ := X ∪ Y ∪ Z))]

def view (H : Finset (Fin 21) → ℝ) (a : ℕ) : ℝ := H (maskSet 21 a)

structure CertificateExtension (h : Finset E → ℝ) (H : Finset (Fin 21) → ℝ) : Prop where
  cone : EntropyApproximable H
  old (a : ℕ) (ha : a < 2^10) : view H a = h (maskSet 10 a)
  ak (p i : ℕ) (hp : p ∈ knownAK) (hi : i ≤ 3) : (akForm p i).eval (view H) = 0
  copy (a : ℕ) (w : ℤ) (ha : CertificateRow.copy a w ∈ certificateRows) :
    (copyForm a).eval (view H) = 0
  indep (a b : ℕ) (w : ℤ) (hab : CertificateRow.indep a b w ∈ certificateRows) :
    0 ≤ (indepForm a b).eval (view H)

private theorem view_triple (H : Finset (Fin 21) → ℝ) (hH : EntropyApproximable H)
    (p : ℕ) : 0 ≤ (tripleForm p).eval (view H) := by
  rcases hxyz : akMasks p with ⟨x,y,z⟩
  have ha (a b : ℕ) : maskSet 21 (augmented p (a ||| b)) =
      maskSet 21 (augmented p a) ∪ maskSet 21 (augmented p b) := by
    unfold augmented
    split <;> simp [Finset.union_comm, Finset.union_left_comm, Finset.union_assoc]
  have hp (a : ℕ) : maskSet 21 (augmented p (2^(p-1) ||| a)) =
      maskSet 21 (2^(p-1)) ∪ maskSet 21 (augmented p a) := by
    unfold augmented
    split <;> simp [Finset.union_assoc]
  have h := triple_nonneg H hH (maskSet 21 (2^(p-1))) (maskSet 21 (augmented p x))
    (maskSet 21 (augmented p y)) (maskSet 21 (augmented p z))
  simp only [tripleForm, hxyz, Form.eval, view, List.map_cons, List.sum_cons,
    List.map_nil, List.sum_nil, Int.cast_one, Int.cast_neg, one_mul, neg_mul, add_zero]
  rw [hp x, hp y, hp z, ha x z, ha y z, ha (x ||| y) z, ha x y]
  linarith

private theorem view_port {h : Finset E → ℝ} {H : Finset (Fin 21) → ℝ}
    (hH : CertificateExtension h H) (hport : portEquations h)
    (a : ℕ) (ha : a < 2^10) (hna : a &&& dealerMask = 0) :
    Form.eval (view H) [(a ||| dealerMask,1),(a,-1),(dealerMask,-(portGap a))] = 0 := by
  have hd : dealerMask = 2^dealer.val := rfl
  have hA : dealer ∉ maskSet 10 a := by
    have eq := congrArg (maskSet 10) hna
    rw [maskSet_and, hd, maskSet_single, maskSet_zero] at eq
    intro hi
    have hmem : dealer ∈ maskSet 10 a ∩ {dealer} := Finset.mem_inter.mpr ⟨hi, by simp⟩
    rw [eq] at hmem
    exact Finset.notMem_empty _ hmem
  have hne : a ||| dealerMask < 2^10 := Nat.or_lt_two_pow ha (by decide)
  have hp := hport (maskSet 10 a) hA
  simp only [Form.eval, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Int.cast_one,
    Int.cast_neg, one_mul, neg_mul, add_zero, portGap, Int.cast_sub, Int.cast_natCast]
  rw [hH.old _ hne, hH.old _ ha, hH.old dealerMask (by decide)]
  simp only [maskSet_or, hd, maskSet_single]
  rw [Finset.union_comm _ {dealer}, Finset.singleton_union]
  linarith

theorem row_nonneg {h : Finset E → ℝ} {H : Finset (Fin 21) → ℝ}
    (hH : CertificateExtension h H)
    (r : CertificateRow) (hm : r ∈ certificateRows) (hr : r.Valid)
    (hport : ∀ a w, r = CertificateRow.port a w → r.form.eval (view H) = 0) :
    0 ≤ r.scaled.eval (view H) := by
  unfold CertificateRow.scaled
  rw [Form.eval_scale]
  cases r with
  | mono a b w =>
    obtain ⟨hsub,hw⟩ := hr
    simpa [CertificateRow.form, CertificateRow.weight, Form.eval, view, sub_eq_add_neg] using
      mul_nonneg (show 0 ≤ (w : ℝ) by exact_mod_cast hw)
        (sub_nonneg.mpr (cone_mono hH.cone (maskSubset_sets (n := 21) hsub)))
  | submod a b w =>
    apply mul_nonneg (by exact_mod_cast (show 0 ≤ w from hr))
    simp [CertificateRow.form, Form.eval, view]
    linarith [cone_submod hH.cone (maskSet 21 a) (maskSet 21 b)]
  | port a w =>
    rw [hport a w rfl, mul_zero]
  | ak p i w =>
    rw [CertificateRow.form, hH.ak p i hr.1 hr.2, mul_zero]
  | triple p w =>
    exact mul_nonneg (by exact_mod_cast hr.2) (view_triple H hH.cone p)
  | copy a w =>
    rw [CertificateRow.form, hH.copy a w hm, mul_zero]
  | indep a b w =>
    exact mul_nonneg (by exact_mod_cast hr.1) (hH.indep a b w hm)

theorem eval_certificate_sum (f : ℕ → ℝ) (l : List CertificateRow) :
    Form.eval f (l.flatMap CertificateRow.scaled) =
      (l.map fun r => r.scaled.eval f).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, Form.eval_append, ih, List.map_cons, List.sum_cons]

theorem checked_certificate {h : Finset E → ℝ} {H : Finset (Fin 21) → ℝ}
    (hH : CertificateExtension h H) (hport : portEquations h) : weightedSingletons h := by
  have ha : 0 ≤ (List.map (fun r => r.scaled.eval (view H)) certificateRows).sum := by
    apply List.sum_nonneg
    intro v hv
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
    have rv := of_decide_eq_true (List.all_eq_true.mp rows_valid r hr)
    refine row_nonneg hH r hr rv ?_
    intro a w he
    subst r
    exact view_port hH hport a rv.1 rv.2
  rw [← eval_certificate_sum, ← Form.eval_normalize _ (by simpa [view] using cone_empty hH.cone), certificate_sum] at ha
  simp only [targetForm, Form.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_ofNat, Int.cast_neg, add_zero] at ha
  have hval (i : Fin 10) : view H (2 ^ i.val) = h {i} := by
    rw [hH.old _ (Nat.pow_lt_pow_right (by decide) i.isLt), maskSet_single]
  have h0 := hval 0
  have h1 := hval 1
  have h2 := hval 2
  have h3 := hval 3
  have h4 := hval 4
  have h5 := hval dealer
  have h6 := hval 6
  have h7 := hval 7
  have h8 := hval 8
  have h9 := hval 9
  norm_num [dealer] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  unfold weightedSingletons dealer
  linarith

end Sharing.Nine
