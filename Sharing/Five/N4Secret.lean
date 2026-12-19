import Sharing.Five.GroupBounds

open Equiv Finset

namespace Sharing.Five.N4Secret

private def p : Perm (Fin 6) := Equiv.swap 1 4
private def q : Perm (Fin 6) := Equiv.swap 0 2 * Equiv.swap 3 5
private def r : Perm (Fin 6) := Equiv.swap 0 3 * Equiv.swap 2 5

private def state (i : Fin 8) : Perm (Fin 6) :=
  (if i.val.testBit 0 then p else 1) *
  (if i.val.testBit 1 then q else 1) *
  (if i.val.testBit 2 then r else 1)

private def states : Finset (Perm (Fin 6)) := Finset.univ.image state

set_option maxHeartbeats 350000 in
private theorem mul_closed (i j : Fin 8) : state i * state j ∈ states := by
  have h : ∀ i j : Fin 8, ∃ k : Fin 8, state k = state i * state j := by decide
  obtain ⟨k,e⟩ := h i j
  exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,e⟩

private theorem inv_closed (i : Fin 8) : (state i)⁻¹ ∈ states := by
  have h : ∀ i : Fin 8, (state i)⁻¹ = state i := by decide
  rw [h i]
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

private def subgroup : Subgroup (Perm (Fin 6)) where
  carrier := states
  one_mem' := Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
  mul_mem' := by
    intro _ _ hp hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    exact mul_closed i j
  inv_mem' := by
    intro _ hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact inv_closed i

def encoding : GroupEncoding 6 := ⟨subgroup,some (states.image permKey)⟩

theorem valid : encoding.Valid where
  mem g := by
    change g ∈ states ↔ permKey g ∈ states.image permKey
    exact ⟨fun h ↦ Finset.mem_image.mpr ⟨g,h,rfl⟩, fun h ↦ by
      obtain ⟨g',hg',eq⟩ := Finset.mem_image.mp h
      exact permKey_inj eq ▸ hg'⟩
  lift := by
    intro s hs x hx
    change some (states.image permKey) = _ at hs
    rw [← Option.some.inj hs] at hx
    exact Finset.mem_image.mp hx

end Sharing.Five.N4Secret
