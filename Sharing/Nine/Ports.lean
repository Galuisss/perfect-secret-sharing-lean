import Sharing.Nine.Rank

open Finset

namespace Sharing.Nine

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rankThree_union :
    ∀ A ∈ rankThree, ∀ B ∈ rankThree, 3 ≤ (A ∩ B).card → A ∪ B ∈ rankThree := by
  decide

private theorem rankD_three_of_large {A : Finset E} (hA : 4 ≤ A.card) (hr : rankD A = 3) :
    A ∈ rankThree := by
  unfold rankD at hr
  split at hr
  · assumption
  · omega

private theorem rankD_card_of_small {A : Finset E} (hA : rankD A < 3) :
    rankD A = A.card := by
  unfold rankD at *
  split at hA
  · omega
  · rename_i h
    rw [ite_eq_right h]
    omega

theorem portD_mono_ground {A B : Finset E} {i : E} (hAB : A ⊆ B)
    (hA : rankD (insert i A) = rankD A) : rankD (insert i B) = rankD B := by
  by_cases hi : i ∈ B
  · simp [hi]
  have hiA : i ∉ A := fun h => hi (hAB h)
  have hA3 : 3 ≤ rankD A := by
    by_contra! hs
    have hr := rankD_card_of_small hs
    have hr' := rankD_card_of_small (hA ▸ hs : rankD (insert i A) < 3)
    rw [Finset.card_insert_of_notMem hiA] at hr'
    omega
  by_cases hB4 : rankD B = 4
  · exact le_antisymm (hB4 ▸ rankD_le_four _) (rankD_mono (Finset.subset_insert _ _))
  have hmono := rankD_mono hAB
  have hb := rankD_le_four B
  have hB3 : rankD B = 3 := by omega
  have hrA3 : rankD A = 3 := by omega
  have hcA : 3 ≤ A.card := hrA3 ▸ rankD_le_card A
  by_cases hBeq : B.card = 3
  · have he : A = B := Finset.eq_of_subset_of_card_le hAB (by omega)
    simpa only [he] using hA
  have hcB : 4 ≤ B.card := by
    have := Finset.card_le_card hAB
    omega
  have hr : insert i A ∈ rankThree := rankD_three_of_large
    (by rw [Finset.card_insert_of_notMem hiA]; omega) (hA.trans hrA3)
  have hrB : B ∈ rankThree := rankD_three_of_large hcB hB3
  have hInter : 3 ≤ (insert i A ∩ B).card :=
    hcA.trans (Finset.card_le_card (Finset.subset_inter (Finset.subset_insert _ _) hAB))
  have he := rankThree_union (insert i A) hr B hrB hInter
  rw [Finset.insert_union, Finset.union_eq_right.mpr hAB] at he
  simp [rankD, hrB, he]

theorem rankN_port_dual {A : Finset E} (hi : dealer ∉ A) :
    rankN (insert dealer A) = rankN A ↔
      rankD (insert dealer (Finset.univ \ insert dealer A)) ≠
        rankD (Finset.univ \ insert dealer A) := by
  let C := Finset.univ \ insert dealer A
  have hc : insert dealer C = Finset.univ \ A := by
    ext j
    simp only [mem_insert, mem_sdiff, mem_univ, true_and, C]
    by_cases h : j = dealer <;> simp [h, hi]
  have hl : 4 ≤ (insert dealer A).card + rankD C := by
    have hu : rankD (Finset.univ : Finset E) = 4 := by decide
    have h := rankD_gap (Finset.subset_univ C)
    rw [hu, show C.card = 10 - (insert dealer A).card from by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin],
      Finset.card_univ, Fintype.card_fin] at h
    omega
  have hr : 4 ≤ A.card + rankD (Finset.univ \ A) := by
    have hu : rankD (Finset.univ : Finset E) = 4 := by decide
    have h := rankD_gap (Finset.subset_univ (Finset.univ \ A))
    rw [hu, Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
      Fintype.card_fin] at h
    omega
  have hm := rankD_mono (Finset.subset_insert dealer C)
  have hgap := rankD_insert_le C dealer
  rw [hc] at hm hgap
  unfold rankN
  change (insert dealer A).card + rankD C - 4 =
      A.card + rankD (Finset.univ \ A) - 4 ↔ rankD (insert dealer C) ≠ rankD C
  rw [Finset.card_insert_of_notMem hi, hc]
  rw [Finset.card_insert_of_notMem hi] at hl
  omega

theorem portN_mono_ground {A B : Finset E} (hAB : A ⊆ B) (hB : dealer ∉ B)
    (hA : rankN (insert dealer A) = rankN A) : rankN (insert dealer B) = rankN B := by
  have ha : dealer ∉ A := fun h => hB (hAB h)
  rw [rankN_port_dual ha] at hA
  rw [rankN_port_dual hB]
  intro he
  exact hA (portD_mono_ground
    (Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
      (Finset.insert_subset_insert _ hAB)) he)

theorem dealer_not_playerSet (A : Finset Players) : dealer ∉ playerSet A := by
  intro h
  obtain ⟨x,_,hx⟩ := Finset.mem_map.mp h
  exact x.property hx

theorem playerSet_mono : Monotone playerSet := fun _ _ h => Finset.map_subset_map.mpr h

theorem playerSet_univ : playerSet (Finset.univ : Finset Players) = Finset.univ.erase dealer := by
  ext i
  by_cases h : i = dealer
  · subst i
    simp [dealer_not_playerSet]
  · have he : (⟨Subtype.val, Subtype.val_injective⟩ : Players ↪ E) ⟨i,h⟩ = i := rfl
    rw [← he, playerSet, Finset.mem_map']
    simp [he, h]

theorem accessD : Access portD := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B hAB hA
    exact portD_mono_ground (playerSet_mono hAB) hA
  · change rankD (insert dealer (playerSet univ)) = rankD (playerSet univ)
    rw [playerSet_univ]
    decide
  · change rankD (insert dealer (Finset.map _ ∅)) ≠ rankD (Finset.map _ ∅)
    decide

theorem accessN : Access portN := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B hAB hA
    exact portN_mono_ground (playerSet_mono hAB) (dealer_not_playerSet B) hA
  · change rankN (insert dealer (playerSet univ)) = rankN (playerSet univ)
    rw [playerSet_univ]
    decide
  · change rankN (insert dealer (Finset.map _ ∅)) ≠ rankN (Finset.map _ ∅)
    decide

instance : Nonempty Players := ⟨⟨0, by decide⟩⟩

end Sharing.Nine
