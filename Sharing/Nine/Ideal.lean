import Sharing.Nine.Dual
import Sharing.Nine.Ports

open CsirmazAudit Finset

namespace Sharing.Nine

structure IdealPort (h : Finset E → ℝ) : Prop where
  cone : EntropyApproximable h
  singleton (i : E) : h {i} ≤ 1
  dealerUnit : h {dealer} = 1
  port (A : Finset E) (ha : dealer ∉ A) :
    h (insert dealer A) - h A = (rankN (insert dealer A) : ℝ) - rankN A

def DealerCircuit (A : Finset E) : Prop :=
  dealer ∉ A ∧ rankN (insert dealer A) = rankN A ∧
    ∀ i ∈ A, rankN (insert dealer (A.erase i)) ≠ rankN (A.erase i)

instance (A : Finset E) : Decidable (DealerCircuit A) := by
  unfold DealerCircuit
  infer_instance

theorem ideal_port_auth {h : Finset E → ℝ} (hh : IdealPort h) {A : Finset E}
    (hA : dealer ∉ A) (ha : rankN (insert dealer A) = rankN A) :
    h (insert dealer A) = h A := by
  have he := hh.port A hA
  rw [ha, sub_self] at he
  exact sub_eq_zero.mp he

theorem ideal_port_unauth {h : Finset E → ℝ} (hh : IdealPort h) {A : Finset E}
    (hA : dealer ∉ A) (ha : rankN (insert dealer A) ≠ rankN A) :
    h (insert dealer A) = h A + 1 := by
  have he := hh.port A hA
  have hlo := rankN_mono (Finset.subset_insert dealer A)
  have hhi := rankN_insert_le A dealer
  have heq : rankN (insert dealer A) = rankN A + 1 := by omega
  rw [heq, Nat.cast_add, Nat.cast_one, add_sub_cancel_left] at he
  linarith

theorem ideal_card_bound {h : Finset E → ℝ} (hh : IdealPort h) (A : Finset E) :
    h A ≤ A.card := by
  calc
    _ ≤ ∑ i ∈ A, h {i} := cone_sum hh.cone _
    _ ≤ ∑ _i ∈ A, (1 : ℝ) := Finset.sum_le_sum fun i _ => hh.singleton i
    _ = _ := by simp

theorem ideal_circuit_subsets {h : Finset E → ℝ} (hh : IdealPort h)
    {A : Finset E} (ha : DealerCircuit A) :
    (∀ B ⊆ A, h B = B.card) ∧ h (insert dealer A) = A.card := by
  obtain ⟨hs,hauth,hmin⟩ := ha
  have he := ideal_port_auth hh hs hauth
  have lower (i : E) (hi : i ∈ A) : h (A.erase i) + 1 ≤ h A := by
    have h' := ideal_port_unauth hh (fun hp => hs ((Finset.mem_erase.mp hp).2)) (hmin i hi)
    rw [← h', ← he]
    exact cone_mono hh.cone (Finset.insert_subset_insert _ (Finset.erase_subset _ _))
  have all (B : Finset E) (hB : B ⊆ A) : h B = B.card := by
    induction B using Finset.induction_on with
    | empty => simp [cone_empty hh.cone]
    | @insert i B hi ih =>
      have hib : i ∈ A := hB (Finset.mem_insert_self _ _)
      have hsub : B ⊆ A.erase i := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun he => hi (he ▸ hx), hB (Finset.mem_insert_of_mem hx)⟩
      have hs := conditional_difference_nonneg h hh.cone {i} B (A.erase i)
      simp only [Finset.singleton_union, Finset.insert_union, Finset.union_eq_right.mpr hsub,
        Finset.insert_erase hib] at hs
      have hBcard := ih (hsub.trans (Finset.erase_subset _ _))
      have hupper := ideal_card_bound hh (insert i B)
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one] at hupper ⊢
      exact le_antisymm hupper (by linarith [lower i hib])
  exact ⟨all, he.trans (all A (Finset.Subset.refl _))⟩

theorem ideal_proper_circuit_subsets {h : Finset E → ℝ} (hh : IdealPort h)
    {A B : Finset E} (ha : DealerCircuit A) (hBA : B ⊆ insert dealer A)
    (hne : B ≠ insert dealer A) : h B = B.card := by
  have hsub := (ideal_circuit_subsets hh ha).1
  by_cases hs : dealer ∈ B
  · let S := B.erase dealer
    have hS : S ⊆ A := by
      intro i hi
      exact (Finset.mem_insert.mp (hBA (Finset.mem_of_mem_erase hi))).resolve_left
        (Finset.ne_of_mem_erase hi)
    have hp : S ≠ A := fun h => hne (by rw [← h, Finset.insert_erase hs])
    obtain ⟨i,hi,hni⟩ : ∃ i, i ∈ A ∧ i ∉ S := by
      by_contra! hn
      exact hp (Finset.Subset.antisymm hS hn)
    have hneA : dealer ∉ S := Finset.notMem_erase _ _
    have unauth : rankN (insert dealer S) ≠ rankN S := by
      intro he
      apply ha.2.2 i hi
      exact portN_mono_ground (fun x hx => Finset.mem_erase.mpr
        ⟨fun ex => hni (ex ▸ hx),hS hx⟩)
        (fun he => ha.1 (Finset.mem_of_mem_erase he)) he
    rw [← Finset.insert_erase hs]
    rw [show B.erase dealer = S from rfl, ideal_port_unauth hh hneA unauth,
      hsub S hS, Finset.card_insert_of_notMem hneA, Nat.cast_add, Nat.cast_one]
  · apply hsub
    intro i hi
    exact (Finset.mem_insert.mp (hBA hi)).resolve_left (fun e => hs (e ▸ hi))

end Sharing.Nine
