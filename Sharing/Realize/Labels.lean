import Sharing.Realize.FlatCount

open CsirmazAudit Real Finset
open scoped BigOperators

namespace Sharing
noncomputable section

variable {P : Type} [DecidableEq P]
variable {D : ObservationLaw (Option P)}

private instance rowNonempty : Nonempty D.Row := by
  by_contra! h
  let : IsEmpty D.Row := h
  simpa using D.law.total

/-- Possible old secrets given a specified coalition observation. -/
def choices (D : ObservationLaw (Option P)) (A : Finset P)
    (v : (i : A.image some) → D.Alphabet i.val) : Finset (D.Alphabet none) :=
  Finset.univ.filter fun a ↦ ∃ r, D.coordinate none r = a ∧ D.restrict (A.image some) r = v

theorem choices_card (flat : Flat D) (A : Finset P) (r : D.Row) :
    ((choices D A (D.restrict (A.image some) r)).card : ℝ) = exp (cond D.profile A) := by
  classical
  let U := D.restrict (A.image some)
  let f := fun r ↦ (D.coordinate none r, U r)
  let s := choices D A (U r)
  have mem (a) : a ∈ s ↔ (a, U r) ∈ Set.range f := by
    simp [s, choices, f, U]
  have lawA : margin U D.law.prob (U r) = exp (-D.profile (A.image some)) := flat _ _
  have mass : ∀ a ∈ s, margin f D.law.prob (a,U r) =
      exp (-D.profile (insert none (A.image some))) := by
    intro a ha
    obtain ⟨t, ht⟩ := (mem a).mp ha
    rw [← ht, ← flat (insert none (A.image some)) t]
    unfold margin
    exact Finset.sum_congr rfl fun y _ ↦ if_congr (eq_restrict_insert A y t).symm rfl rfl
  have eq : exp (-D.profile (A.image some)) =
      (s.card : ℝ) * exp (-D.profile (insert none (A.image some))) := calc
    _ = ∑ a, margin f D.law.prob (a,U r) := (margin_joint_sum _ _ _ _).trans lawA |>.symm
    _ = ∑ a ∈ s, margin f D.law.prob (a,U r) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ s)
      intro a _ ha
      exact margin_eq_zero_of_not_range _ _ (fun h ↦ ha ((mem a).mpr h))
    _ = _ := by
      rw [Finset.sum_congr rfl mass]
      simp [nsmul_eq_mul]
  calc
    (s.card : ℝ) = exp (-D.profile (A.image some)) /
        exp (-D.profile (insert none (A.image some))) := (eq_div_iff (exp_ne_zero _)).mpr eq.symm
    _ = _ := by
      rw [← exp_sub]
      congr 1
      unfold cond
      ring

def listSize (D : ObservationLaw (Option P)) (A : Finset P) : ℕ :=
  (choices D A (D.restrict (A.image some) (Classical.choice inferInstance))).card

theorem listSize_cast (flat : Flat D) (A : Finset P) :
    (listSize D A : ℝ) = exp (cond D.profile A) := choices_card flat _ _

theorem listSize_pos (flat : Flat D) (A : Finset P) : 0 < listSize D A := by
  exact Nat.cast_pos.mp ((listSize_cast flat A).symm ▸ exp_pos _)

theorem log_listSize (flat : Flat D) (A : Finset P) :
    log (listSize D A) = cond D.profile A := by
  rw [listSize_cast flat, log_exp]

private def encode (flat : Flat D) (A : Finset P)
    (v : Set.range (D.restrict (A.image some))) :
    ↥(choices D A v.val) ≃ Fin (listSize D A) := by
  classical
  refine (Fintype.equivFin _).trans (finCongr ?_)
  obtain ⟨r, hr⟩ := v.property
  rw [← hr, Fintype.card_coe]
  exact Nat.cast_inj.mp ((choices_card flat A r).trans (listSize_cast flat A).symm)

private def label (flat : Flat D) (A : Finset P) (r : D.Row) : Fin (listSize D A) :=
  encode flat A ⟨D.restrict (A.image some) r, ⟨r,rfl⟩⟩
    ⟨D.coordinate none r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r,rfl,rfl⟩⟩⟩

private theorem label_distinguishes (flat : Flat D) (A : Finset P) (r s : D.Row)
    (he : D.restrict (A.image some) r = D.restrict (A.image some) s)
    (hl : label flat A r = label flat A s) : D.coordinate none r = D.coordinate none s := by
  generalize hv : D.restrict (A.image some) r = v at he hl
  unfold label at hl
  have h (u w : Set.range (D.restrict (A.image some))) (hu : u = w)
      (a : ↥(choices D A u.val)) (a' : ↥(choices D A w.val))
      (h : encode flat A u a = encode flat A w a') : a.val = a'.val := by
    subst w
    exact congrArg Subtype.val ((encode flat A u).injective h)
  exact h _ _ (Subtype.ext (hv.trans he)) _ _ hl

variable [Fintype P]

def blockSplits {auth : Finset P → Prop} (access : Access auth) (flat : Flat D) (m : ℕ) :
    SplitData (block D m) auth where
  size A := listSize D A.val ^ m
  pos A := pow_pos (listSize_pos flat A.val) _
  pivot A := ⟨Classical.choose (show A.val.Nonempty from
      Finset.nonempty_iff_ne_empty.mpr fun h ↦ access.empty (h ▸ A.property)),
    Classical.choose_spec (show A.val.Nonempty from
      Finset.nonempty_iff_ne_empty.mpr fun h ↦ access.empty (h ▸ A.property))⟩
  label A r :=
    (Fintype.equivFin (Fin m → Fin (listSize D A.val))).trans
      (finCongr (by simp)) (fun j ↦ label flat A.val (r j))
  distinguishes A r s h e := by
    have hblock := (restrict_block_eq (A.val.image some) r s).mp h
    have eq :=
      ((Fintype.equivFin (Fin m → Fin (listSize D A.val))).trans
      (finCongr (by simp))).injective e
    exact funext fun j ↦ label_distinguishes flat A.val (r j) (s j) (congrFun hblock j) (congrFun eq j)

end
end Sharing
