import Sharing.General
import Sharing.Small
import Sharing.LinearEntropy
import Sharing.Five.Binary

/-! The maximum-share threshold and upward-closed contribution regions. -/
namespace Sharing
open CsirmazAudit Finset
noncomputable section

def separatingSizes : Set ℕ :=
  {n | ∃ (P : Type) (_ : Fintype P) (_ : DecidableEq P) (_ : Nonempty P)
    (a : Finset P → Prop), Access a ∧ Fintype.card P = n ∧ complexity a < linearComplexity a}

theorem minimum_five_of_gap (gap : complexity (Five.auth .g30) < linearComplexity (Five.auth .g30)) :
    IsLeast separatingSizes 5 := by
  refine ⟨⟨Fin 5,inferInstance,inferInstance,inferInstance,_,Five.target_access .g30,
    Fintype.card_fin _,gap⟩,?_⟩
  rintro _ ⟨P,_,_,_,a,ha,rfl,h⟩
  by_contra! hn
  exact h.not_ge (small_no_separation perfect_realization ha (by omega))

variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P] {auth : Finset P → Prop}

def budgets (R : Set (Profile P)) : Set (P → ℝ) :=
  closure {c | ∃ v ∈ R, ∀ i, v {some i} ≤ c i}

def linearRegion (auth : Finset P → Prop) : Set (Profile P) :=
  {v | LinearScheme auth v}

omit [Nonempty P] in
theorem linear_inclusion (ha : Access auth) :
    budgets (linearRegion auth) ⊆ budgets (perfectRegion auth) := by
  refine closure_minimal ?_ isClosed_closure
  rintro c ⟨v,hv,hc⟩
  have h : v ∈ closure (perfectRegion auth) := by
    rw [perfect_region ha]
    exact (show LinearScheme auth v from hv).slice
  let f (g : Profile P) (i : P) := g {some i} + (c i - v {some i})
  have hf : Continuous f := continuous_pi fun _ ↦ (continuous_apply _).add continuous_const
  have he : f v = c := funext fun i ↦ by unfold f; ring
  have sub : f '' perfectRegion auth ⊆ {z | ∃ g ∈ perfectRegion auth, ∀ i, g {some i} ≤ z i} := by
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨g,hg,fun i ↦ le_add_of_nonneg_right (sub_nonneg.mpr (hc i))⟩
  exact closure_mono sub (image_closure_subset_closure_image hf ⟨v,h,he⟩)

theorem small_equality (ha : Access auth) (hn : Fintype.card P ≤ 4) :
    linearComplexity auth = complexity auth := by
  refine le_antisymm (small_no_separation perfect_realization ha hn) ?_
  rw [(optimal_cost ha).1]
  obtain ⟨v,sv,_⟩ := small_linear_witness ha hn
  refine le_csInf (show (linearCosts auth).Nonempty from ⟨_,v,sv,rfl⟩) ?_
  rintro _ ⟨g,hg,rfl⟩
  exact relaxed_le ha hg.slice

namespace Five

theorem strict_budgets (t : Target) {h : Profile (Fin 5)} (hs : Slice (Five.auth t) h)
    (lt : (∑ i, (normal t i : ℝ) * h {some i}) < (threshold t : ℝ)) :
    budgets (linearRegion (Five.auth t)) ⊂ budgets (perfectRegion (Five.auth t)) := by
  refine ⟨linear_inclusion (target_access t),?_⟩
  intro inc
  let f (g : Profile (Fin 5)) (i : Fin 5) := g {some i}
  have hcl : h ∈ closure (perfectRegion (Five.auth t)) := by
    rw [perfect_region (target_access t)]
    exact hs
  have cont : Continuous f := continuous_pi fun i ↦ continuous_apply _
  have sub : f '' perfectRegion (Five.auth t) ⊆
      {c | ∃ g ∈ perfectRegion (Five.auth t), ∀ i, g {some i} ≤ c i} := by
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨g,hg,fun _ ↦ le_rfl⟩
  have mem := inc (closure_mono sub (image_closure_subset_closure_image cont ⟨h,hcl,rfl⟩))
  let W := {c : Fin 5 → ℝ | (threshold t : ℝ) ≤ ∑ i, (normal t i : ℝ) * c i}
  have hc : IsClosed W := isClosed_le continuous_const
    (continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i))
  refine lt.not_ge (show f h ∈ W from closure_minimal ?_ hc mem)
  rintro c ⟨v,hv,hle⟩
  have lin : LinearScheme (Five.auth t) v := hv
  exact (linear_facet t lin.linear lin.slice).trans (sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (hle i) (Nat.cast_nonneg _))

end Five
end
end Sharing
