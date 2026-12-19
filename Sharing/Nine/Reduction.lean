import Sharing.Nine.Ports
import Sharing.Nine.Certificate
import Sharing.Optimum

open Finset CsirmazAudit

namespace Sharing.Nine

def role : E ≃ Option Players where
  toFun i := if hi : i = dealer then none else some ⟨i, hi⟩
  invFun
    | none => dealer
    | some i => i.val
  left_inv i := by
    by_cases h : i = dealer <;> simp [h]
  right_inv i := by
    cases i with
    | none => simp
    | some i => simp [i.property]

@[simp] theorem role_dealer : role dealer = none := by
  simp [role]

@[simp] theorem role_player (i : Players) : role i.val = some i := by
  simp [role, i.property]

@[simp] theorem role_symm_none : role.symm none = dealer := rfl
@[simp] theorem role_symm_some (i : Players) : role.symm (some i) = i.val := rfl

def coalition (A : Finset E) : Finset Players :=
  Finset.univ.filter fun i => i.val ∈ A

theorem playerSet_coalition {A : Finset E} (ha : dealer ∉ A) :
    playerSet (coalition A) = A := by
  ext j
  constructor
  · intro h
    obtain ⟨i,hi,hj⟩ := Finset.mem_map.mp h
    change i.val = j at hj
    rw [← hj]
    exact (Finset.mem_filter.mp hi).2
  · intro h
    have hi : j ≠ dealer := fun e => ha (e ▸ h)
    exact Finset.mem_map.mpr ⟨⟨j,hi⟩,by simp [coalition,h],rfl⟩

theorem image_role_players (A : Finset Players) :
    (playerSet A).image role = A.image some := by
  rw [playerSet, Finset.map_eq_image, Finset.image_image]
  exact Finset.image_congr (fun i _ => role_player i)

private theorem image_symm_players (A : Finset Players) :
    (A.image some).image role.symm = playerSet A := by
  rw [Finset.image_image, playerSet, Finset.map_eq_image]
  exact Finset.image_congr (fun _ _ => rfl)

def rankProfile (A : Finset (Option Players)) : ℝ :=
  rankN (A.image role.symm)

private theorem rankN_singleton (i : E) : rankN {i} = 1 := by fin_cases i <;> decide

theorem rankProfile_slice (hh : EntropyApproximable fun A : Finset E => (rankN A : ℝ)) :
    Slice portN rankProfile := by
  refine ⟨hh.reindex role.symm, ?_, ?_, ?_⟩
  · simpa [rankProfile] using congrArg (fun k : ℕ => (k : ℝ)) (rankN_singleton dealer)
  · intro A ha
    simp only [cond, rankProfile, Finset.image_insert, role_symm_none, image_symm_players]
    exact sub_eq_zero.mpr (congrArg (fun k : ℕ => (k : ℝ)) ha)
  · intro A ha
    simp only [cond, rankProfile, Finset.image_insert, role_symm_none, image_symm_players]
    have hmin := rankN_mono (Finset.subset_insert dealer (playerSet A))
    have hmax := rankN_insert_le (playerSet A) dealer
    change rankN (insert dealer (playerSet A)) ≠ rankN (playerSet A) at ha
    have h : rankN (insert dealer (playerSet A)) = rankN (playerSet A) + 1 := by omega
    rw [h, Nat.cast_add, Nat.cast_one]
    ring

theorem relaxedN_eq_one (hh : EntropyApproximable fun A : Finset E => (rankN A : ℝ)) :
    relaxed portN = 1 := by
  apply le_antisymm _ (relaxed_one accessN)
  refine (relaxed_le accessN (rankProfile_slice hh)).trans (cost_le fun i => ?_)
  simp [rankProfile, rankN_singleton]

private theorem slice_port_equations {h : Profile Players} (hs : Slice portD h) :
    portEquations (fun A => h (A.image role)) := by
  intro A ha
  let C := coalition A
  have hA : playerSet C = A := playerSet_coalition ha
  change h ((insert dealer A).image role) - h (A.image role) = _
  rw [← hA, Finset.image_insert, role_dealer, image_role_players]
  change cond h C = (↑(rankD (insert dealer (playerSet C))) - ↑(rankD (playerSet C))) * h _
  by_cases hc : portD C
  · rw [hs.qualified C hc]
    change rankD (insert dealer (playerSet C)) = rankD (playerSet C) at hc
    rw [hc, sub_self, zero_mul]
  · rw [hs.forbidden C hc]
    have hmin := rankD_mono (Finset.subset_insert dealer (playerSet C))
    have hmax := rankD_insert_le (playerSet C) dealer
    change rankD (insert dealer (playerSet C)) ≠ rankD (playerSet C) at hc
    have eq : rankD (insert dealer (playerSet C)) = rankD (playerSet C) + 1 := by omega
    rw [eq, Nat.cast_add, Nat.cast_one]
    simp [hs.unit]

theorem relaxedD_lower
    (dual : ∀ h : Finset E → ℝ, EntropyApproximable h → portEquations h → weightedSingletons h) :
    (336 : ℝ) / 335 ≤ relaxed portD := by
  obtain ⟨h,hs,hr,_⟩ := optimum accessD
  rw [← hr]
  have hw := dual (fun A => h (A.image role)) (hs.cone.reindex role) (slice_port_equations hs)
  unfold weightedSingletons at hw
  simp [hs.unit] at hw
  have b0 := le_cost h (⟨0, by decide⟩ : Players)
  have b1 := le_cost h (⟨1, by decide⟩ : Players)
  have b2 := le_cost h (⟨2, by decide⟩ : Players)
  have b3 := le_cost h (⟨3, by decide⟩ : Players)
  have b4 := le_cost h (⟨4, by decide⟩ : Players)
  have b6 := le_cost h (⟨6, by decide⟩ : Players)
  have b7 := le_cost h (⟨7, by decide⟩ : Players)
  have b8 := le_cost h (⟨8, by decide⟩ : Players)
  have b9 := le_cost h (⟨9, by decide⟩ : Players)
  have r0 : role 0 = some (⟨0, by decide⟩ : Players) := by decide
  have r1 : role 1 = some (⟨1, by decide⟩ : Players) := by decide
  have r2 : role 2 = some (⟨2, by decide⟩ : Players) := by decide
  have r3 : role 3 = some (⟨3, by decide⟩ : Players) := by decide
  have r4 : role 4 = some (⟨4, by decide⟩ : Players) := by decide
  have r6 : role 6 = some (⟨6, by decide⟩ : Players) := by decide
  have r7 : role 7 = some (⟨7, by decide⟩ : Players) := by decide
  have r8 : role 8 = some (⟨8, by decide⟩ : Players) := by decide
  have r9 : role 9 = some (⟨9, by decide⟩ : Players) := by decide
  rw [r0,r1,r2,r3,r4,r6,r7,r8,r9] at hw
  linarith

end Sharing.Nine
