import Sharing.Nine.IdealData

open Finset

namespace Sharing.Nine

private theorem circuits_valid :
    idealCircuits.all (fun a => decide (DealerCircuit (maskSet 10 a))) = true := by
  decide

set_option maxRecDepth 16384 in
private theorem steps_valid : idealBoundSteps.all (fun r => decide r.Valid) = true := by
  decide

private def witness (a : ℕ) : Option ℕ :=
  idealCircuits.find? (fun c => decide (maskSubset a (c ||| dealerMask)))

private def circuitValue (a c : ℕ) : ℤ :=
  if maskSet 10 a = insert dealer (maskSet 10 c) then (maskSet 10 c).card else (maskSet 10 a).card

private def startBounds : Intervals :=
  (fun a => ((witness a).map (circuitValue a)).getD 0,
   fun a => ((witness a).map (circuitValue a)).getD (maskSet 10 a).card)

private theorem seed_sound {h : Finset E → ℝ} (hh : IdealPort h) : startBounds.Sound h := by
  intro a
  cases he : witness a with
  | none =>
    simpa [startBounds,he] using ⟨cone_nonneg hh.cone (maskSet 10 a),ideal_card_bound hh _⟩
  | some c =>
    have hm := List.mem_of_find?_eq_some he
    have hpc := List.find?_some he
    have hset : maskSet 10 a ⊆ insert dealer (maskSet 10 c) := by
      have hb : maskSubset a (c ||| dealerMask) := of_decide_eq_true hpc
      have h := maskSubset_sets (n := 10) hb
      rwa [maskSet_or, show dealerMask = 2^dealer.val by rfl, maskSet_single,
        Finset.union_comm _ {dealer}, Finset.singleton_union] at h
    have hc : DealerCircuit (maskSet 10 c) :=
      of_decide_eq_true (List.all_eq_true.mp circuits_valid _ hm)
    have hv : h (maskSet 10 a) = (circuitValue a c : ℝ) := by
      unfold circuitValue
      split
      · rename_i eq
        rw [eq, Int.cast_natCast]
        exact (ideal_circuit_subsets hh hc).2
      · rename_i hn
        rw [Int.cast_natCast]
        exact ideal_proper_circuit_subsets hh hc hset hn
    rw [hv]
    simp [startBounds,he]

private def finalBounds := idealBoundSteps.foldl (fun t r => r.next t) startBounds

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem bounds_exact :
    ∀ a : Fin 1024, finalBounds.1 a.val = rankN (maskSet 10 a.val) ∧
      finalBounds.2 a.val = rankN (maskSet 10 a.val) := by
  decide

private theorem mask_set_surjective (A : Finset E) : ∃ a : Fin 1024, maskSet 10 a.val = A := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨a,ha⟩ := ih
    have hh : 2^i.val ||| a.val < 1024 := Nat.or_lt_two_pow
      (Nat.pow_lt_pow_right (by decide) i.isLt) a.isLt
    exact ⟨⟨_,hh⟩, by simp [ha, Finset.singleton_union]⟩

/-- The port and singleton bounds force the entire ideal profile for N. -/
theorem ideal_rank {h : Finset E → ℝ} (hh : IdealPort h) (A : Finset E) :
    h A = rankN A := by
  obtain ⟨a,ha⟩ := mask_set_surjective A
  have hv : ∀ r ∈ idealBoundSteps, r.Valid := fun r hr =>
    of_decide_eq_true (List.all_eq_true.mp steps_valid r hr)
  have hs := (runBoundSteps hh idealBoundSteps hv (seed_sound hh)) a.val
  have he := bounds_exact a
  change (finalBounds.1 a.val : ℝ) ≤ h (maskSet 10 a.val) ∧
    h (maskSet 10 a.val) ≤ (finalBounds.2 a.val : ℝ) at hs
  rw [he.1, he.2, ha] at hs
  exact le_antisymm (by exact_mod_cast hs.2) (by exact_mod_cast hs.1)

end Sharing.Nine
