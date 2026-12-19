import Sharing.Realize.Core
import Sharing.ColorSpec

open CsirmazAudit Real Finset
open scoped BigOperators

namespace Sharing
noncomputable section

variable {T X U : Type} [Fintype T] [Fintype X] [DecidableEq X] [DecidableEq U]

theorem margin_joint_sum (x : T → X) (u : T → U) (mass : T → ℝ) (v : U) :
    (∑ a, margin (fun r ↦ (x r, u r)) mass (a,v)) = margin u mass v := by
  classical
  unfold margin
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_eq_single (x r)]
  · simp
  · intro a _ ha
    simp [ha.symm]
  · simp

omit [Fintype X] in
theorem margin_joint_sum' [Fintype U] (x : T → X) (u : T → U) (mass : T → ℝ) (a : X) :
    (∑ v, margin (fun r ↦ (x r, u r)) mass (a,v)) = margin x mass a := by
  classical
  unfold margin
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_eq_single (u r)]
  · simp
  · intro v _ hv
    simp [hv.symm]
  · simp

theorem margin_eq_zero_of_not_range (f : T → U) (mass : T → ℝ) {v : U} (hv : v ∉ Set.range f) :
    margin f mass v = 0 := by
  unfold margin
  exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right fun e ↦ hv ⟨r,e⟩

theorem margin_mono_mass (f : T → U) {p q : T → ℝ} (h : p ≤ q) (v : U) :
    margin f p v ≤ margin f q v := by
  unfold margin
  exact Finset.sum_le_sum fun r _ ↦ by split <;> first | exact h r | rfl

theorem margin_const_mul (f : T → U) (p : T → ℝ) (c : ℝ) (v : U) :
    margin f (fun r ↦ c * p r) v = c * margin f p v := by
  classical
  unfold margin
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by split <;> simp_all

theorem margin_word [Fintype U] (μ : FiniteLaw T) (f : T → U) (m : ℕ) (v : Fin m → U) :
    margin (wordMap m f) (blockMass μ m) v = ∏ j, margin f μ.prob (v j) := by
  classical
  unfold margin
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : wordMap m f r = v
  · rw [ite_eq_left h]
    exact Finset.prod_congr rfl fun j _ ↦ (ite_eq_left (congrFun h j)).symm
  · rw [ite_eq_right h, eq_comm]
    have hn : ∃ j, f (r j) ≠ v j := by simpa [funext_iff, wordMap] using h
    obtain ⟨j, hn⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hn)

abbrev block (D : ObservationLaw X) (m : ℕ) : ObservationLaw X where
  Row := Fin m → D.Row
  finiteRow := inferInstance
  law := ⟨blockMass D.law m, fun r ↦ Finset.prod_nonneg fun j _ ↦ D.law.nonneg (r j), by
    rw [show ∑ r, blockMass D.law m r = ∏ _ : Fin m, ∑ r, D.law.prob r from
      (Fintype.prod_sum (fun (_ : Fin m) r ↦ D.law.prob r)).symm]
    simp [D.law.total]⟩
  Alphabet i := Fin m → D.Alphabet i
  finiteAlphabet _ := inferInstance
  eqAlphabet _ := inferInstance
  coordinate i := wordMap m (D.coordinate i)

omit [Fintype X] [DecidableEq X] in
theorem restrict_block_eq {D : ObservationLaw X} {m : ℕ} (C : Finset X) (r s : (block D m).Row) :
    (block D m).restrict C r = (block D m).restrict C s ↔
      wordMap m (D.restrict C) r = wordMap m (D.restrict C) s := by
  constructor
  · intro h
    exact funext fun j ↦ funext fun i ↦ congrFun (congrFun h i) j
  · intro h
    exact funext fun i ↦ funext fun j ↦ congrFun (congrFun h j) i

omit [Fintype X] in
theorem margin_block_flat {D : ObservationLaw X} (flat : Flat D) (m : ℕ) (C : Finset X)
    (r : (block D m).Row) :
    margin ((block D m).restrict C) (block D m).law.prob ((block D m).restrict C r) =
      exp (-(m * D.profile C)) := by
  have eq : margin ((block D m).restrict C) (block D m).law.prob ((block D m).restrict C r) =
      margin (wordMap m (D.restrict C)) (blockMass D.law m) (wordMap m (D.restrict C) r) := by
    unfold margin
    exact Finset.sum_congr rfl fun s _ ↦ if_congr (restrict_block_eq C s r) rfl rfl
  rw [eq, margin_word]
  simp only [wordMap, flat C, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  congr 1
  ring

section Option

variable {P : Type} [DecidableEq P] {D : ObservationLaw (Option P)}

theorem eq_restrict_some (A : Finset P) (r s : D.Row) :
    D.restrict (A.image some) r = D.restrict (A.image some) s ↔ shareView D A r = shareView D A s := by
  constructor
  · intro e
    exact funext fun p ↦ congrFun e ⟨some p.val, Finset.mem_image_of_mem some p.property⟩
  · intro e
    funext i
    obtain ⟨p,hp,hi⟩ := Finset.mem_image.mp i.property
    rw [show i = (⟨some p, Finset.mem_image_of_mem some hp⟩ : A.image some) from Subtype.ext hi.symm]
    exact congrFun e ⟨p,hp⟩

theorem eq_restrict_insert (A : Finset P) (r s : D.Row) :
    D.restrict (insert none (A.image some)) r = D.restrict (insert none (A.image some)) s ↔
      (D.coordinate none r, D.restrict (A.image some) r) =
        (D.coordinate none s, D.restrict (A.image some) s) := by
  constructor
  · intro h
    exact Prod.ext (congrFun h ⟨none, Finset.mem_insert_self _ _⟩)
      (funext fun i ↦ congrFun h ⟨i.val, Finset.mem_insert_of_mem i.property⟩)
  · rintro h
    funext ⟨i,hi⟩
    rcases Finset.mem_insert.mp hi with he | he
    · cases he
      exact congrArg Prod.fst h
    · exact congrFun (congrArg Prod.snd h) ⟨i,he⟩

omit [DecidableEq P] in
theorem eq_restrict_singleton (r s : D.Row) :
    D.restrict {none} r = D.restrict {none} s ↔ D.coordinate none r = D.coordinate none s := by
  constructor
  · intro h
    exact congrFun h ⟨none, Finset.mem_singleton_self _⟩
  · intro h
    funext ⟨i,hi⟩
    cases Finset.mem_singleton.mp hi
    exact h

theorem flat_atomCap (flat : Flat D) (auth : Finset P → Prop) (α : ℝ)
    (bound : ∀ B, ¬auth B → exp (-cond D.profile B) ≤ α) :
    AtomCap D.law (D.coordinate none)
      (fun B : {A : Finset P // ¬auth A} ↦ D.restrict (B.val.image some)) α := by
  classical
  intro B u a
  let f := fun r ↦ (D.coordinate none r, D.restrict (B.val.image some) r)
  by_cases ha : (a,u) ∈ Set.range f
  · obtain ⟨r,e⟩ := ha
    change margin f D.law.prob (a,u) ≤ α * margin (D.restrict (B.val.image some)) D.law.prob u
    rw [← e, show u = (f r).2 from (congrArg Prod.snd e).symm]
    have eq : margin f D.law.prob (f r) =
        margin (D.restrict (insert none (B.val.image some))) D.law.prob
          (D.restrict (insert none (B.val.image some)) r) := by
      unfold margin
      exact Finset.sum_congr rfl fun s _ ↦ if_congr (eq_restrict_insert B.val s r).symm rfl rfl
    rw [eq, flat, show (f r).2 = D.restrict (B.val.image some) r from rfl, flat]
    calc
      exp (-D.profile (insert none (B.val.image some))) =
          exp (-cond D.profile B.val) * exp (-D.profile (B.val.image some)) := by
        rw [← exp_add]
        congr 1
        unfold cond
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (bound B.val B.property) (exp_pos _).le
  · change margin f D.law.prob (a,u) ≤ _
    rw [margin_eq_zero_of_not_range _ _ ha]
    have hα := (exp_pos _).le.trans (bound B.val B.property)
    exact mul_nonneg hα (Finset.sum_nonneg fun r _ ↦ ite_nonneg (D.law.nonneg r) le_rfl)

end Option
end
end Sharing
