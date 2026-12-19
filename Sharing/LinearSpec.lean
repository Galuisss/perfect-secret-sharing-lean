import Sharing.Spec
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Linear entropy profiles in the subspace representation. -/
open Module Finset
namespace Sharing
noncomputable section
variable {E : Type}

def dimR {K V : Type} [Field K] [AddCommGroup V] [Module K V] (W : Submodule K V) : ℝ :=
  finrank K W

def LinearProfile (h : Finset E → ℝ) : Prop :=
  ∃ (K V : Type) (_ : Field K) (_ : Finite K) (_ : AddCommGroup V)
    (_ : Module K V) (_ : FiniteDimensional K V) (U : E → Submodule K V) (c : ℝ),
    0 < c ∧ ∀ S, h S = c * dimR (S.sup U)

namespace LinearProfile
variable {h : Finset E → ℝ}

theorem empty (hl : LinearProfile h) : h ∅ = 0 := by
  obtain ⟨K,V,_,_,_,_,_,U,c,_,eq⟩ := hl
  simp [eq,dimR]

theorem mono (hl : LinearProfile h) : Monotone h := by
  obtain ⟨K,V,_,_,_,_,_,U,c,hc,eq⟩ := hl
  intro A B sub
  rw [eq,eq]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (Submodule.finrank_mono (sup_mono sub))) hc.le

variable [DecidableEq E]

theorem submod (hl : LinearProfile h) (A B : Finset E) :
    h (A ∪ B) + h (A ∩ B) ≤ h A + h B := by
  obtain ⟨K,V,_,_,_,_,_,U,c,hc,eq⟩ := hl
  simp only [eq, sup_union, ← mul_add]
  unfold dimR
  rw [← Nat.cast_add, ← Nat.cast_add]
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [Nat.cast_le]
  refine le_trans ?_ (Submodule.finrank_sup_add_finrank_inf_eq (A.sup U) (B.sup U)).le
  exact Nat.add_le_add le_rfl (Submodule.finrank_mono
    (le_inf (sup_mono inter_subset_left) (sup_mono inter_subset_right)))

theorem common (hl : LinearProfile h) (A B : Finset E) :
    ∃ g : Finset (Option E) → ℝ, LinearProfile g ∧ (∀ S, g (S.image some) = h S) ∧
      g (insert none (A.image some)) = h A ∧ g (insert none (B.image some)) = h B ∧
      g {none} = h A + h B - h (A ∪ B) := by
  obtain ⟨K,V,k,f,v,m,d,U,c,hc,eq⟩ := hl
  let W := A.sup U ⊓ B.sup U
  let T (i : Option E) := i.elim W U
  let g (S : Finset (Option E)) := c * dimR (S.sup T)
  have old (S : Finset E) : (S.image some).sup T = S.sup U := by rw [sup_image]; rfl
  refine ⟨g,⟨K,V,k,f,v,m,d,T,c,hc,fun _ ↦ rfl⟩,?_,?_,?_,?_⟩
  · intro S
    simp only [g,old,eq]
  · simp only [g,sup_insert,old,eq,show T none = W from rfl,
      sup_eq_right.mpr (show W ≤ A.sup U from inf_le_left)]
  · simp only [g,sup_insert,old,eq,show T none = W from rfl,
      sup_eq_right.mpr (show W ≤ B.sup U from inf_le_right)]
  · simp only [g,eq,sup_singleton,sup_union,show T none = W from rfl]
    have dim : (finrank K ↥(A.sup U ⊔ B.sup U) : ℝ) + finrank K ↥W =
        finrank K ↥(A.sup U) + finrank K ↥(B.sup U) := by
      exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq (A.sup U) (B.sup U)
    unfold dimR
    linear_combination c * dim

end LinearProfile
end
end Sharing
