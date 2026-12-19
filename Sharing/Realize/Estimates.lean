import Sharing.Realize.Labels

open CsirmazAudit Real Finset
open scoped BigOperators

namespace Sharing
noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P]
variable {D : ObservationLaw (Option P)}
variable {auth : Finset P → Prop} [DecidablePred auth]

omit [Fintype P] in
theorem range_card_flat (flat : Flat D) (C : Finset (Option P)) :
    (Nat.card (Set.range (D.restrict C)) : ℝ) = exp (D.profile C) := by
  classical
  let f := D.restrict C
  let S := Set.range f
  let : Fintype S := Fintype.ofFinite _
  let g (r : D.Row) : S := ⟨f r, Set.mem_range_self _⟩
  have eq (v : S) : margin g D.law.prob v = exp (-D.profile C) := by
    obtain ⟨r, hr⟩ := v.property
    have e : margin g D.law.prob v = margin f D.law.prob (f r) := by
      unfold margin
      exact Finset.sum_congr rfl fun s _ ↦ if_congr (by rw [Subtype.ext_iff]; change f s = v.val ↔ f s = f r; rw [hr]) rfl rfl
    exact e.trans (flat C r)
  have ht := (margin_total g D.law.prob).trans D.law.total
  simp only [eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ht
  rw [Nat.card_eq_fintype_card]
  calc
    (Fintype.card S : ℝ) = 1 / exp (-D.profile C) := (eq_div_iff (exp_ne_zero _)).mpr ht
    _ = _ := by rw [exp_neg, one_div, inv_inv]

omit [Fintype P] [DecidableEq P] in
theorem block_card_le (m : ℕ) (C : Finset (Option P)) :
    Nat.card (Set.range ((block D m).restrict C)) ≤ (Nat.card (Set.range (D.restrict C))) ^ m := by
  classical
  let S := Set.range ((block D m).restrict C)
  let T := Set.range (D.restrict C)
  let : Fintype S := Fintype.ofFinite _
  let : Fintype T := Fintype.ofFinite _
  let r (s : S) : (block D m).Row := Classical.choose s.property
  let z (s : S) (j : Fin m) : T := ⟨D.restrict C (r s j), Set.mem_range_self _⟩
  have inj : Function.Injective z := by
    intro a b h
    have e : (block D m).restrict C (r a) = (block D m).restrict C (r b) :=
      (restrict_block_eq C _ _).mpr (funext fun j ↦ congrArg Subtype.val (congrFun h j))
    exact Subtype.ext ((Classical.choose_spec a.property).symm.trans (e.trans (Classical.choose_spec b.property)))
  simpa only [Nat.card_eq_fintype_card, Fintype.card_pi_const] using Fintype.card_le_of_injective z inj

namespace SplitData

variable (d : SplitData D auth) {K : ℕ} (ν : FiniteLaw D.Row) (g : D.Alphabet none → Fin K)

theorem range_card_le (C : Finset (Option P)) :
    Nat.card (Set.range ((d.scheme ν g).observations.restrict C)) ≤
      Nat.card (Set.range (D.restrict C)) * Fintype.card d.Assignments := by
  classical
  let S := d.scheme ν g
  let W := Set.range (S.observations.restrict C)
  let T := Set.range (D.restrict C)
  let : Fintype W := Fintype.ofFinite _
  let : Fintype T := Fintype.ofFinite _
  let r (v : W) : S.Outcome := Classical.choose v.property
  let f (v : W) : T × d.Assignments :=
    (⟨D.restrict C (r v).1, Set.mem_range_self _⟩, d.splits (r v).1 (r v).2)
  have inj : Function.Injective f := by
    intro a b e
    apply Subtype.ext
    rw [← Classical.choose_spec a.property, ← Classical.choose_spec b.property]
    have h₁ := congrArg (fun x : T × d.Assignments ↦ x.1.val) e
    have h₂ := congrArg Prod.snd e
    funext ⟨i,hi⟩
    cases i with
    | none => exact congrArg g (congrFun h₁ ⟨none,hi⟩)
    | some p =>
      refine Prod.ext (congrFun h₁ ⟨some p,hi⟩) ?_
      exact congrArg (fun s : d.Assignments ↦ d.extra s p) h₂
  simpa only [Nat.card_eq_fintype_card, Fintype.card_prod] using Fintype.card_le_of_injective f inj

def Recolored (D : ObservationLaw (Option P)) (K : ℕ) : Option P → Type
  | none => Fin K
  | some p => D.Alphabet (some p)

instance (i : Option P) : DecidableEq (Recolored D K i) := by
  cases i <;> unfold Recolored <;> infer_instance

def recolor (C : Finset (Option P)) (z : (i : C) → D.Alphabet i.val) : (i : C) → Recolored D K i.val
  | ⟨none,h⟩ => g (z ⟨none,h⟩)
  | ⟨some p,h⟩ => z ⟨some p,h⟩

def trim (C : Finset (Option P)) (z : (i : C) → (d.scheme ν g).observations.Alphabet i.val) :
    (i : C) → Recolored D K i.val
  | ⟨none,h⟩ => z ⟨none,h⟩
  | ⟨some p,h⟩ => (z ⟨some p,h⟩).1

theorem trim_restrict (C : Finset (Option P)) (x : (d.scheme ν g).Outcome) :
    d.trim ν g C ((d.scheme ν g).observations.restrict C x) = recolor g C (D.restrict C x.1) := by
  funext ⟨i,hi⟩
  cases i <;> rfl

theorem margin_le_recolor (C : Finset (Option P)) (x : (d.scheme ν g).Outcome) :
    margin ((d.scheme ν g).observations.restrict C) (d.scheme ν g).law.prob
        ((d.scheme ν g).observations.restrict C x) ≤
      margin (recolor g C) (margin (D.restrict C) ν.prob) (recolor g C (D.restrict C x.1)) := by
  classical
  rw [margin_comp]
  have e :
      (fun z : (d.scheme ν g).Outcome ↦ (recolor g C ∘ D.restrict C) z.1) =
        d.trim ν g C ∘ (d.scheme ν g).observations.restrict C := funext fun z ↦ (d.trim_restrict ν g C z).symm
  rw [← d.joint_margin ν (recolor g C ∘ D.restrict C) (recolor g C (D.restrict C x.1)), e]
  unfold margin
  apply Finset.sum_le_sum
  intro z _
  by_cases h : (d.scheme ν g).observations.restrict C z = (d.scheme ν g).observations.restrict C x
  · have hz : (d.trim ν g C ∘ (d.scheme ν g).observations.restrict C) z =
        recolor g C (D.restrict C x.1) :=
      (congrArg (d.trim ν g C) h).trans (d.trim_restrict ν g C x)
    simp only [h, hz, ite_true, le_refl]
  · simp only [h, ite_false]
    exact ite_nonneg ((d.joint ν).nonneg _) le_rfl

end SplitData

omit [Fintype P] in
/-- The most likely recolored tuple is bounded by the old tuple mass times the
number of old secret atoms that can contribute to one color. -/
theorem recolor_margin_bound {K : ℕ} (ν : FiniteLaw D.Row) (g : D.Alphabet none → Fin K)
    (C : Finset (Option P)) (x : D.Row) (a b : ℝ)
    (apos : 0 ≤ a) (bpos : 0 < b)
    (upper : ∀ r, margin (D.restrict C) ν.prob (D.restrict C r) ≤ a)
    (lower : ∀ r, b ≤ margin (D.coordinate none) ν.prob (D.coordinate none r))
    (uniform : ∀ s, margin (g ∘ D.coordinate none) ν.prob s = 1 / (K : ℝ)) :
    margin (SplitData.recolor g C) (margin (D.restrict C) ν.prob)
      (SplitData.recolor g C (D.restrict C x)) ≤ (a / b) * (1 / (K : ℝ)) := by
  classical
  let f := D.restrict C
  let k := SplitData.recolor g C
  let X := D.coordinate none
  have target : margin g (margin X ν.prob) (g (X x)) = 1 / (K : ℝ) := by
    rw [margin_comp]
    exact uniform _
  have compare : a ≤ (a / b) * (1 / (K : ℝ)) := calc
    a = (a / b) * b := (div_mul_cancel₀ _ bpos.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((lower x).trans (by
        rw [← target]
        have h := Finset.single_le_sum (f := fun i ↦ if g i = g (X x) then margin X ν.prob i else 0)
          (s := Finset.univ)
          (fun i _ ↦ ite_nonneg (Finset.sum_nonneg fun r _ ↦ ite_nonneg (ν.nonneg r) le_rfl) le_rfl)
          (Finset.mem_univ (X x))
        simpa only [margin, ite_true] using h)) (div_nonneg apos bpos.le)
  by_cases hC : none ∈ C
  · let read (v : (i : C) → D.Alphabet i.val) := v ⟨none,hC⟩
    let s := Finset.univ.filter fun v ↦ k v = k (f x) ∧ v ∈ Set.range f
    let t := Finset.univ.filter fun z ↦ g z = g (X x)
    have es : margin k (margin f ν.prob) (k (f x)) = ∑ v ∈ s, margin f ν.prob v := by
      unfold margin
      rw [← Finset.sum_filter]
      symm
      apply Finset.sum_subset
      · intro v hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.1⟩
      · intro v hv hn
        exact margin_eq_zero_of_not_range _ _ fun hr ↦ hn (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2, hr⟩)
    have et : ∑ z ∈ t, (a / b) * margin X ν.prob z = (a / b) * (1 / (K : ℝ)) := by
      rw [← Finset.mul_sum, ← target]
      unfold margin
      rw [← Finset.sum_filter]
    change margin k (margin f ν.prob) (k (f x)) ≤ _
    rw [es, ← et]
    apply Finset.sum_le_sum_of_injOn read
    · intro v hv w hw e
      have hv' := (Finset.mem_filter.mp hv).2.1
      have hw' := (Finset.mem_filter.mp hw).2.1
      have h := hv'.trans hw'.symm
      funext ⟨i,hi⟩
      cases i with
      | none => exact e
      | some p => exact congrFun h ⟨some p,hi⟩
    · intro z hz
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun ((Finset.mem_filter.mp hv).2.1) ⟨none,hC⟩⟩
    · intro v hv
      obtain ⟨r,rfl⟩ := (Finset.mem_filter.mp hv).2.2
      calc margin f ν.prob (f r) ≤ a := upper r
        _ = (a / b) * b := (div_mul_cancel₀ _ bpos.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (lower r) (div_nonneg apos bpos.le)
    · intro z _ _
      exact mul_nonneg (div_nonneg apos bpos.le) (Finset.sum_nonneg fun r _ ↦ ite_nonneg (ν.nonneg r) le_rfl)
  · have inj : Function.Injective k := by
      intro v w e
      funext ⟨i,hi⟩
      cases i with
      | none => exact (hC hi).elim
      | some p => exact congrFun e ⟨some p,hi⟩
    change margin k (margin f ν.prob) (k (f x)) ≤ _
    change (∑ v, if k v = k (f x) then margin f ν.prob v else 0) ≤ _
    rw [Finset.sum_eq_single (f x)]
    · simp only [ite_true]
      exact (upper x).trans compare
    · intro v _ h
      simp only [inj.eq_iff, h, ite_false]
    · simp

end
end Sharing
