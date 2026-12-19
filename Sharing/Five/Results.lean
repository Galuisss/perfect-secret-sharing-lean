import Sharing.Five.Gamma30
import Sharing.Five.Lower
import Sharing.Five.Separations

open CsirmazAudit Finset
open scoped BigOperators

namespace Sharing.Five
noncomputable section

def contributions (h : Profile Players) : Players → ℝ := fun i ↦ h {some i}

def perfectContributions (t : Target) : Set (Players → ℝ) :=
  contributions '' perfectRegion (auth t)

def linearContributions (t : Target) : Set (Players → ℝ) :=
  contributions '' {h : Profile Players | LinearProfile h ∧ Slice (auth t) h}

theorem contribution_separation (realize : PerfectRealization Players) (t : Target) :
    ∃ c ∈ closure (perfectContributions t), c ∉ closure (linearContributions t) := by
  obtain ⟨h,hs,lt⟩ := all_fifteen_witnesses t
  have hperfect : h ∈ closure (perfectRegion (auth t)) := by
    rw [closure_theorem realize (target_access t)]
    exact hs
  have cont : Continuous contributions := by
    apply continuous_pi
    intro p
    exact continuous_apply ({some p} : Finset (Option Players))
  refine ⟨contributions h, ?_, ?_⟩
  · exact (image_closure_subset_closure_image cont) ⟨h,hperfect,rfl⟩
  · let T : Set (Players → ℝ) :=
      {v | (threshold t : ℝ) ≤ ∑ i, (normal t i : ℝ) * v i}
    have hc : IsClosed T := isClosed_le continuous_const
      (continuous_finsetSum Finset.univ (fun i _ ↦ continuous_const.mul (continuous_apply i)))
    have sub : linearContributions t ⊆ T := by
      rintro _ ⟨g,⟨lin,sl⟩,rfl⟩
      exact linear_facet t lin sl
    exact fun hc' ↦ (not_le_of_gt lt) (closure_minimal sub hc hc')

theorem gamma30_relaxed_upper : relaxed (auth .g30) < (8251 : ℝ) / 5000 := by
  obtain ⟨h,hs,hb⟩ := gamma30_upper
  obtain ⟨i,hi⟩ := cost_attained h
  exact (relaxed_le (target_access .g30) hs).trans_lt (hi.symm ▸ hb i)

end
end Sharing.Five
