import Sharing.Cone
import Mathlib.Data.Finset.Powerset

/-! The two ports on the ground set whose labels run from 1 to 10. -/
open Finset CsirmazAudit

namespace Sharing.Nine

abbrev E := Fin 10

/-- Labels in the paper are one-based. -/
def dealer : E := 5

abbrev Players := {i : E // i ≠ dealer}

def nonbases : List (Finset E) :=
  [{0,1,2,3}, {0,1,4,5}, {0,2,5,6}, {1,2,4,6}, {1,3,5,6},
   {1,4,7,8}, {1,4,7,9}, {1,4,8,9}, {1,7,8,9}, {2,3,4,5},
   {2,3,4,7}, {2,3,5,7}, {2,4,5,7}, {3,4,5,7}, {3,4,6,9},
   {3,5,8,9}, {3,6,7,8}, {4,5,6,8}, {4,7,8,9}, {5,6,7,9}]

def fiveHyperplanes : List (Finset E) :=
  [{1,4,7,8,9}, {2,3,4,5,7}]

def rankThree : List (Finset E) := nonbases ++ fiveHyperplanes

def rankD (A : Finset E) : ℕ :=
  if A ∈ rankThree then 3 else min A.card 4

def rankN (A : Finset E) : ℕ :=
  A.card + rankD (Finset.univ \ A) - 4

def playerSet (A : Finset Players) : Finset E :=
  A.map ⟨Subtype.val, Subtype.val_injective⟩

def portD (A : Finset Players) : Prop :=
  rankD (insert dealer (playerSet A)) = rankD (playerSet A)

def portN (A : Finset Players) : Prop :=
  rankN (insert dealer (playerSet A)) = rankN (playerSet A)

theorem card_nonbase {A : Finset E} (h : A ∈ nonbases) : A.card = 4 := by
  simp [nonbases] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst A <;> decide

private theorem card_fiveHyperplane {A : Finset E} (h : A ∈ fiveHyperplanes) :
    A.card = 5 := by
  simp [fiveHyperplanes] at h
  rcases h with h | h
  · subst A; decide
  · subst A; decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem fiveHyperplane_nonbases :
    ∀ B ∈ fiveHyperplanes, ∀ A ∈ B.powersetCard 4, A ∈ nonbases := by
  decide

private theorem rankThree_card {A : Finset E} (h : A ∈ rankThree) :
    A.card = 4 ∨ A.card = 5 :=
  (List.mem_append.mp h).imp card_nonbase card_fiveHyperplane

theorem rankD_le_four (A : Finset E) : rankD A ≤ 4 := by
  unfold rankD
  split <;> omega

theorem rankD_le_card (A : Finset E) : rankD A ≤ A.card := by
  unfold rankD
  split
  · rename_i h
    have := rankThree_card h
    omega
  · omega

theorem rankD_mono : Monotone rankD := by
  intro A B h
  by_cases he : A = B
  · simp [he]
  have hc := Finset.card_lt_card (ssubset_of_subset_of_ne h he)
  unfold rankD
  split_ifs with ha hb hb
  · omega
  · have := rankThree_card ha
    omega
  · rcases List.mem_append.mp hb with hb4 | hb5
    · have := card_nonbase hb4
      omega
    · have hb' := card_fiveHyperplane hb5
      by_cases hA : A.card = 4
      · exact False.elim (ha (List.mem_append_left _ (fiveHyperplane_nonbases B hb5 A
          (Finset.mem_powersetCard.mpr ⟨h,hA⟩))))
      · omega
  · omega

theorem rankD_gap {A B : Finset E} (h : A ⊆ B) :
    rankD B + A.card ≤ rankD A + B.card := by
  by_cases he : A = B
  · simp [he]
  have hc := Finset.card_lt_card (ssubset_of_subset_of_ne h he)
  unfold rankD
  split_ifs with ha hb hb <;> first
    | omega
    | have := rankThree_card ha; omega

private theorem card_compl (A : Finset E) : (Finset.univ \ A).card = 10 - A.card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp

private theorem ground_rank (A : Finset E) : 4 ≤ A.card + rankD (Finset.univ \ A) := by
  have h := rankD_gap (Finset.subset_univ (Finset.univ \ A))
  have hu : rankD (Finset.univ : Finset E) = 4 := by decide
  rw [hu, card_compl, Finset.card_univ, Fintype.card_fin] at h
  omega

theorem rankN_mono : Monotone rankN := by
  intro A B h
  have hv := rankD_gap (show (Finset.univ \ B) ⊆ (Finset.univ \ A) from
    Finset.sdiff_subset_sdiff (Finset.Subset.refl _) h)
  rw [card_compl, card_compl] at hv
  have hc := Finset.card_le_card h
  have hb : B.card ≤ 10 := by simpa using Finset.card_le_univ B
  unfold rankN
  omega

theorem rankD_insert_le (A : Finset E) (i : E) : rankD (insert i A) ≤ rankD A + 1 := by
  have h := rankD_gap (Finset.subset_insert i A)
  have hc := Finset.card_insert_le i A
  omega

theorem rankN_insert_le (A : Finset E) (i : E) : rankN (insert i A) ≤ rankN A + 1 := by
  have hc := Finset.card_insert_le i A
  have hm := rankD_mono (show (Finset.univ \ insert i A) ⊆ (Finset.univ \ A) from
    Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.subset_insert i A))
  unfold rankN
  omega

end Sharing.Nine
