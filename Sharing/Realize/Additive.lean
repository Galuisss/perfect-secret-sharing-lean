import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel

namespace Sharing

/-- Assignments of additive shares with specified sum. -/
abbrev Split (I G : Type) [Fintype I] [AddCommGroup G] (s : G) :=
  {z : I → G // ∑ i, z i = s}

namespace Split

variable {I G : Type} [Fintype I] [DecidableEq I] [AddCommGroup G]

noncomputable instance [Fintype G] (s : G) : Fintype (Split I G s) := by
  classical
  unfold Split
  infer_instance

/-- Changing the target by putting the difference in a single share. -/
def translate (j : I) (s t : G) : Split I G s ≃ Split I G t where
  toFun z := ⟨fun i ↦ z.val i + (if i = j then t - s else 0), by
    rw [Finset.sum_add_distrib, Fintype.sum_ite_eq', z.property]
    abel⟩
  invFun z := ⟨fun i ↦ z.val i + (if i = j then s - t else 0), by
    rw [Finset.sum_add_distrib, Fintype.sum_ite_eq', z.property]
    abel⟩
  left_inv z := by
    apply Subtype.ext
    funext i
    change z.val i + (if i = j then t - s else 0) + (if i = j then s - t else 0) = z.val i
    by_cases h : i = j
    · subst i
      simp only [ite_true, add_assoc, sub_add_sub_cancel, sub_self, add_zero]
    · simp [h]
  right_inv z := by
    apply Subtype.ext
    funext i
    change z.val i + (if i = j then s - t else 0) + (if i = j then t - s else 0) = z.val i
    by_cases h : i = j
    · subst i
      simp only [ite_true, add_assoc, sub_add_sub_cancel, sub_self, add_zero]
    · simp [h]

@[simp]
theorem translate_apply_of_ne (j : I) (s t : G) (z : Split I G s) {i : I} (h : i ≠ j) :
    (translate j s t z).val i = z.val i := by
  change z.val i + (if i = j then t - s else 0) = z.val i
  simp [h]

instance : Nonempty (Split I G (0 : G)) :=
  ⟨⟨fun _ ↦ 0, by simp⟩⟩

end Split
end Sharing
