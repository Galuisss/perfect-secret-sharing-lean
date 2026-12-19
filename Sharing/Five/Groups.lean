import Sharing.Realize.FlatCount
import UniformTypes
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Algebra.Group.Action.Pointwise.Finset

open CsirmazAudit Real Finset
open scoped BigOperators Pointwise

namespace Sharing.Five
noncomputable section

variable {E G : Type} [Fintype G] [Group G]

theorem profile_of_constant_mass [DecidableEq E] (D : ObservationLaw E) (C : Finset E)
    (a : ℝ) (mass : ∀ r, margin (D.restrict C) D.law.prob (D.restrict C r) = a) :
    D.profile C = -log a := by
  classical
  let f := D.restrict C
  have eq (v : (i : C) → D.Alphabet i.val) :
      negMulLog (margin f D.law.prob v) = -log a * margin f D.law.prob v := by
    by_cases h : v ∈ Set.range f
    · obtain ⟨r,rfl⟩ := h

      rw [show margin f D.law.prob (f r) = a from mass r, Real.negMulLog]
      ring
    · rw [margin_eq_zero_of_not_range _ _ h, negMulLog_zero, mul_zero]
  change (∑ v, negMulLog (margin f D.law.prob v)) = _
  rw [Finset.sum_congr rfl (fun v _ ↦ eq v), ← Finset.mul_sum, margin_total, D.law.total, mul_one]

/-- Each coordinate records a left coset of its subgroup. -/
abbrev cosetLaw (H : E → Subgroup G) : ObservationLaw E where
  Row := G
  finiteRow := inferInstance
  law := uniformLaw G
  Alphabet i := G ⧸ H i
  finiteAlphabet _ := Fintype.ofFinite _
  eqAlphabet _ := Classical.decEq _
  coordinate _ := QuotientGroup.mk

def meet (H : E → Subgroup G) (C : Finset E) : Subgroup G := ⨅ i : C, H i.val

omit [Fintype G] in
@[simp]
theorem mem_meet {H : E → Subgroup G} {C : Finset E} {x : G} :
    x ∈ meet H C ↔ ∀ i ∈ C, x ∈ H i := by
  rw [meet, Subgroup.mem_iInf]
  exact ⟨fun h i hi ↦ h ⟨i,hi⟩, fun h i ↦ h i.val i.property⟩

theorem cosetLaw_profile [DecidableEq E] (H : E → Subgroup G) (C : Finset E) :
    (cosetLaw H).profile C = log (Fintype.card G) - log (Nat.card (meet H C)) := by
  let : DecidableEq G := Classical.decEq G
  let D := cosetLaw H
  let : ∀ i : C, DecidableEq (D.Alphabet i.val) := fun i ↦ D.eqAlphabet i.val
  let : DecidableEq ((i : C) → D.Alphabet i.val) := Fintype.decidablePiFintype
  let a := (Nat.card (meet H C) : ℝ) / Fintype.card G
  have hm (r : G) : margin (D.restrict C) D.law.prob (D.restrict C r) = a := by
    let : DecidablePred (· ∈ meet H C) := Classical.decPred _
    let s := Finset.univ.filter fun t : G ↦ r⁻¹ * t ∈ meet H C
    have eq (t : G) : t ∈ s ↔ r⁻¹ * t ∈ meet H C := by simp [s]
    have eqFiber (t : G) : D.restrict C t = D.restrict C r ↔ t ∈ s := by
      rw [eq, mem_meet]
      constructor
      · intro h i hi
        have e := congrFun h.symm (⟨i,hi⟩ : C)
        exact (QuotientGroup.eq (s := H i)).mp e
      · intro h
        funext i
        exact ((QuotientGroup.eq (s := H i.val)).mpr (h i.val i.property)).symm
    let iso : meet H C ≃ ↥s :=
      ⟨fun x ↦ ⟨r * x.val, (eq _).mpr (by simp)⟩,
        fun y ↦ ⟨r⁻¹ * y.val, (eq _).mp y.property⟩,
        fun x ↦ Subtype.ext (inv_mul_cancel_left _ _),
        fun y ↦ Subtype.ext (mul_inv_cancel_left _ _)⟩
    have hcard : s.card = Nat.card (meet H C) := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr iso]
    unfold margin
    rw [← Finset.sum_filter]
    have sub : (Finset.univ.filter fun t : G ↦ D.restrict C t = D.restrict C r) = s := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, eqFiber]
    rw [sub]
    change ∑ t ∈ s, (1 : ℝ) / Fintype.card G = a
    simp only [Finset.sum_const, nsmul_eq_mul, hcard, a, div_eq_mul_inv, one_mul]
  rw [profile_of_constant_mass D C a hm]
  have p : (Nat.card (meet H C) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  have q : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [show a = (Nat.card (meet H C) : ℝ) / Fintype.card G from rfl, log_div p q]
  ring

end

section Generated

variable {G : Type} [Group G] [DecidableEq G]

/-- Multiply a word in two generators, with the first letter on the left. -/
def evalWord (a b : G) : List Bool → G
  | [] => 1
  | i :: w => (if i then b else a) * evalWord a b w

def wordImage (a b : G) (words : List (List Bool)) : Finset G :=
  words.toFinset.image (evalWord a b)

theorem closure_eq_wordImage (a b : G) (words : List (List Bool))
    (hnil : [] ∈ words)
    (ha : (wordImage a b words).image (a * ·) = wordImage a b words)
    (hb : (wordImage a b words).image (b * ·) = wordImage a b words) :
    ∀ g : G, g ∈ Subgroup.closure ({a,b} : Set G) ↔ g ∈ wordImage a b words := by
  let W := wordImage a b words
  let H := Subgroup.closure ({a,b} : Set G)
  have h₁ : (1 : G) ∈ W := Finset.mem_image.mpr ⟨[], List.mem_toFinset.mpr hnil, rfl⟩
  have subset : H ≤ MulAction.stabilizer G W := by
    refine (Subgroup.closure_le (MulAction.stabilizer G W)).mpr ?_
    intro x hx
    rcases (Set.mem_insert_iff.mp hx) with rfl | hx
    · exact MulAction.mem_stabilizer_iff.mpr ha
    · rw [Set.mem_singleton_iff] at hx
      subst x
      exact MulAction.mem_stabilizer_iff.mpr hb
  intro g
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · have he := MulAction.mem_stabilizer_iff.mp (subset hg)
    change g ∈ W
    rw [← he]
    exact Finset.mem_image.mpr ⟨1, h₁, mul_one _⟩
  · have he (w : List Bool) : evalWord a b w ∈ H := by
      induction w with
      | nil => exact H.one_mem
      | cons i w ih =>
        apply H.mul_mem _ ih
        cases i
        · exact Subgroup.subset_closure (by simp)
        · exact Subgroup.subset_closure (by simp)
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hg
    exact he w

end Generated

end Sharing.Five

namespace Sharing.Five

def intersectionFinset {E G : Type} [DecidableEq G] (L : E → Finset G) (i : E)
    (C : Finset E) : Finset G :=
  (L i).filter fun g ↦ ∀ j ∈ C, g ∈ L j

theorem meet_card_eq_intersection {E G : Type} [Group G] [Fintype G] [DecidableEq G]
    (H : E → Subgroup G) (L : E → Finset G)
    (eq : ∀ i g, g ∈ H i ↔ g ∈ L i) (i : E) {C : Finset E} (hi : i ∈ C) :
    Nat.card (meet H C) = (intersectionFinset L i C).card := by
  have same (g : G) : g ∈ meet H C ↔ g ∈ intersectionFinset L i C := by
    rw [mem_meet, intersectionFinset, Finset.mem_filter]
    simp only [eq]
    exact ⟨fun h ↦ ⟨h i hi, h⟩, And.right⟩
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivProp (funext fun g ↦ propext (same g)))

end Sharing.Five
