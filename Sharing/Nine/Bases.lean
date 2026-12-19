import Sharing.Nine.Ports

/-! Agreement of the compact rank formula with the paper's list of nonbases. -/
namespace Sharing.Nine
open Finset

def BaseD (A : Finset E) : Prop := A.card = 4 ∧ A ∉ nonbases

private theorem base_iff {A : Finset E} : BaseD A ↔ A.card = 4 ∧ rankD A = 4 := by
  have five (h : A ∈ fiveHyperplanes) : A.card = 5 := by
    simp [fiveHyperplanes] at h
    rcases h with rfl|rfl <;> decide
  refine and_congr_right fun h ↦ ?_
  have hn : A ∉ fiveHyperplanes := fun ha ↦ by have := five ha; omega
  simp [rankD,rankThree,h,hn]

private theorem augment {I T : Finset E} (sub : I ⊆ T) (hi : rankD I = I.card) :
    ∃ B : Finset E, I ⊆ B ∧ B ⊆ T ∧ rankD B = B.card ∧ rankD B = rankD T := by
  classical
  let s := T.powerset.filter fun B ↦ I ⊆ B ∧ rankD B = B.card
  obtain ⟨B,hB,hmax⟩ := s.exists_max_image card ⟨I,by simp [s,sub,hi]⟩
  obtain ⟨hbt,hib,ind⟩ := mem_filter.mp hB
  have inc := mem_powerset.mp hbt
  have stable (x) (hx : x ∈ T) : rankD (insert x B) = rankD B := by
    by_cases xb : x ∈ B
    · rw [insert_eq_of_mem xb]
    have up := rankD_insert_le B x
    have lo := rankD_mono (subset_insert x B)
    by_contra ne
    have hh : insert x B ∈ s :=
      mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx inc),hib.trans (subset_insert _ _),
        by rw [card_insert_of_notMem xb]; omega⟩
    have h := hmax _ hh
    rw [card_insert_of_notMem xb] at h
    omega
  have all (A : Finset E) (ha : A ⊆ T) : rankD (A ∪ B) = rankD B := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert x A _ ih =>
      rw [insert_union, portD_mono_ground subset_union_right (stable x (ha (mem_insert_self _ _)))]
      exact ih ((subset_insert _ _).trans ha)
  refine ⟨B,hib,inc,ind,?_⟩
  simpa [union_eq_left.mpr inc] using (all T (Subset.refl _)).symm

theorem rankD_is_max (S : Finset E) :
    IsGreatest {n | ∃ B, BaseD B ∧ n = (S ∩ B).card} (rankD S) := by
  have upper (B : Finset E) (hB : BaseD B) : (S ∩ B).card ≤ rankD S := by
    obtain ⟨c,r⟩ := base_iff.mp hB
    have h := rankD_gap (inter_subset_right (s₁ := S) (s₂ := B))
    have m := rankD_mono (inter_subset_left (s₁ := S) (s₂ := B))
    omega
  constructor
  · obtain ⟨A,_,ha,hi,eq⟩ := augment (empty_subset S) (by decide)
    obtain ⟨B,hab,_,ind,hb⟩ := augment (subset_univ A) hi
    have rb : rankD B = 4 := hb.trans (by decide)
    have base := base_iff.mpr ⟨ind.symm.trans rb,rb⟩
    exact ⟨B,base, le_antisymm (eq.symm.le.trans (hi.le.trans
      (card_le_card (subset_inter ha hab)))) (upper B base)⟩
  · rintro _ ⟨B,hB,rfl⟩
    exact upper B hB

theorem dual_ports (A : Finset Players) : portN A ↔ ¬portD (univ \ A) := by
  have eq : playerSet (univ \ A) = univ \ insert dealer (playerSet A) := by
    ext i
    by_cases hi : i = dealer
    · subst i; simp [dealer_not_playerSet]
    · let j : Players := ⟨i,hi⟩
      have e (B : Finset Players) : i ∈ playerSet B ↔ j ∈ B :=
        Finset.mem_map' (f := (⟨Subtype.val,Subtype.val_injective⟩ : Players ↪ E)) (a := j)
      simp [e,hi]
  rw [portN,rankN_port_dual (dealer_not_playerSet A),portD,eq]

end Sharing.Nine
