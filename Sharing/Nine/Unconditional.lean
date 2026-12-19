import Sharing.Nine.Dual

/-! The portion of the certificate using auxiliary variables separates rank D from the cone. -/
open Finset CsirmazAudit

namespace Sharing.Nine

private def auxiliaryRows : List CertificateRow :=
  certificateRows.filter (fun r => r.form.any (fun x => 2^10 ≤ x.1))

private def auxiliaryForm : Form :=
  Form.normalize (auxiliaryRows.flatMap CertificateRow.scaled)

private def Form.evalInt (h : ℕ → ℤ) (l : Form) : ℤ :=
  (l.map fun (a,w) => w * h a).sum

private def Form.normOne (l : Form) : ℤ := (l.map fun x => |x.2|).sum

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem auxiliary_old : auxiliaryForm.all (fun x => x.1 < 2^10) = true := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem auxiliary_norm : auxiliaryForm.normOne = 2000 := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem rank_value :
    auxiliaryForm.evalInt (fun a => rankD (maskSet 10 a)) = -2 := by
  decide

private theorem auxiliary_no_port (a : ℕ) (w : ℤ) (hr : CertificateRow.port a w ∈ auxiliaryRows) :
    False := by
  have hm : CertificateRow.port a w ∈ certificateRows := (List.mem_filter.mp hr).1
  have h₀ := (List.mem_filter.mp hr).2
  have hv : (CertificateRow.port a w).Valid := of_decide_eq_true (List.all_eq_true.mp rows_valid _ hm)
  have h₁ : a ||| dealerMask < 2^10 := Nat.or_lt_two_pow hv.1 (by decide)
  have h₂ : dealerMask < 2^10 := by decide
  simp [CertificateRow.form] at h₀
  rcases h₀ with h|h|h
  · exact (not_le.mpr h₁) h
  · exact (not_le.mpr hv.1) h
  · exact (not_le.mpr h₂) h

private theorem Form.evalInt_eq (l : Form) (h : ℕ → ℤ) :
    ((l.evalInt h : ℤ) : ℝ) = l.eval (fun a => h a) := by
  induction l with
  | nil => simp [Form.evalInt, Form.eval]
  | cons x xs ih =>
    obtain ⟨a,w⟩ := x
    simp only [Form.evalInt, Form.eval, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul] at ih ⊢
    rw [ih]

private theorem Form.eval_sub (l : Form) (f g : ℕ → ℝ) :
    l.eval f - l.eval g = l.eval (fun a => f a - g a) := by
  induction l with
  | nil => simp [Form.eval]
  | cons x xs ih =>
    obtain ⟨a,w⟩ := x
    simp only [Form.eval, List.map_cons, List.sum_cons] at ⊢ ih
    linarith

private theorem Form.eval_le_norm (l : Form) (f : ℕ → ℝ) (r : ℝ)
    (h : ∀ a, |f a| ≤ r) : l.eval f ≤ (l.normOne : ℝ) * r := by
  induction l with
  | nil => simp [Form.eval, Form.normOne]
  | cons x xs ih =>
    obtain ⟨a,w⟩ := x
    have hh : (w : ℝ) * f a ≤ |(w : ℝ)| * r := (le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h a) (abs_nonneg _))
    simp only [Form.eval, Form.normOne, List.map_cons, List.sum_cons, Int.cast_add,
      Int.cast_abs, add_mul] at ⊢ ih
    exact add_le_add hh ih

private theorem Form.old_eval (l : Form) {h : Finset E → ℝ} {H : Finset (Fin 21) → ℝ}
    (ext : CertificateExtension h H) (hold : l.all (fun x => x.1 < 2^10) = true) :
    l.eval (view H) = l.eval (fun a => h (maskSet 10 a)) := by
  unfold Form.eval
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨a,w⟩ hx
  have ha : a < 2^10 := of_decide_eq_true (List.all_eq_true.mp hold _ hx)
  change (w : ℝ) * view H a = (w : ℝ) * h (maskSet 10 a)
  rw [ext.old _ ha]

private theorem cut_nonneg {h : Finset E → ℝ} (hh : EntropyApproximable h) :
    0 ≤ auxiliaryForm.eval (fun a => h (maskSet 10 a)) := by
  obtain ⟨H,hH⟩ := certificate_extension hh
  have hv : 0 ≤ (List.map (fun r => r.scaled.eval (view H)) auxiliaryRows).sum := by
    apply List.sum_nonneg
    intro v hv
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
    have hm : r ∈ certificateRows := (List.mem_filter.mp hr).1
    refine row_nonneg hH r hm (of_decide_eq_true (List.all_eq_true.mp rows_valid _ hm)) ?_
    intro a w he
    subst r
    exact False.elim (auxiliary_no_port a w hr)
  rw [← eval_certificate_sum, ← Form.eval_normalize _ (by simpa [view] using cone_empty hH.cone)] at hv
  change 0 ≤ auxiliaryForm.eval (view H) at hv
  exact hv.trans_eq (Form.old_eval _ hH auxiliary_old)

/-- Every almost-entropic profile is at least 1/1000 from rank D in the supremum norm. -/
theorem rankD_distance {h : Finset E → ℝ} (hh : EntropyApproximable h) {r : ℝ}
    (hr : ∀ A, |h A - rankD A| ≤ r) : 1 / 1000 ≤ r := by
  have hneg : auxiliaryForm.eval (fun a => (rankD (maskSet 10 a) : ℝ)) = -2 := by
    have e := Form.evalInt_eq auxiliaryForm (fun a => (rankD (maskSet 10 a) : ℤ))
    rw [rank_value] at e
    simpa only [Int.cast_natCast, Int.cast_neg, Int.cast_ofNat] using e.symm
  have he := auxiliaryForm.eval_le_norm (fun a => h (maskSet 10 a) - rankD (maskSet 10 a)) r
    (fun a => hr (maskSet 10 a))
  rw [← Form.eval_sub, hneg, auxiliary_norm] at he
  norm_num only [Int.cast_ofNat] at he
  linarith [cut_nonneg hh]

end Sharing.Nine
