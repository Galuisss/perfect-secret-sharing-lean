import Sharing.Regions
import Sharing.Five.Results

namespace Sharing.Five
open CsirmazAudit

/-- Corollary 5.3. The fifteen strict inclusions are for closed,
upward-closed share budgets. -/
theorem five_participants :
    IsLeast separatingSizes 5 ∧
    (14 : ℝ) / 9 ≤ complexity (auth .g30) ∧
    complexity (auth .g30) < 8251 / 5000 ∧
    (8251 : ℝ) / 5000 < 5 / 3 ∧
    linearComplexity (auth .g30) = 5 / 3 ∧
    ∀ t : Target, budgets (linearRegion (auth t)) ⊂ budgets (perfectRegion (auth t)) := by
  have eq := (optimal_cost (target_access .g30)).1
  have hi := eq.trans_lt gamma30_relaxed_upper
  have sep : (8251 : ℝ) / 5000 < 5 / 3 := by norm_num
  refine ⟨minimum_five_of_gap ((hi.trans sep).trans_eq gamma30_linear.symm),
    gamma30_lower.trans_eq eq.symm,hi,sep,gamma30_linear,fun t ↦ ?_⟩
  obtain ⟨v,hs,lt⟩ := all_fifteen_witnesses t
  exact strict_budgets t hs lt

end Sharing.Five
