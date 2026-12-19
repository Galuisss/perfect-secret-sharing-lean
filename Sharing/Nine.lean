import Sharing.General
import Sharing.Nine.Dual
import Sharing.Nine.Bases
import Sharing.Nine.PrimalData
import Sharing.Nine.PrimalEntropy
import Sharing.Nine.Nonattainment

namespace Sharing.Nine
open CsirmazAudit Finset

/-- Theorem 6.1. The infimum is unattained on the primal side.
The dual bound follows from the weighted inequality for all port profiles. -/
theorem nine_participants :
    Fintype.card Players = 9 ∧
    (∀ S : Finset Players, portN S ↔ ¬portD (univ \ S)) ∧
    complexity portN = 1 ∧
    (∀ D : FiniteScheme Players, D.perfect portN → 0 < D.secretEntropy →
      cost (normalized D) ≠ complexity portN) ∧
    (336 : ℝ) / 335 ≤ complexity portD ∧
    ∀ h : Finset E → ℝ, EntropyApproximable h → portEquations h → weightedSingletons h := by
  have primal := (optimal_cost accessN).1.trans (relaxedN_eq_one (primal_entropy primal_data))
  refine ⟨by decide,dual_ports,primal,?_,(relaxedD_lower nine_dual_inequality).trans_eq
    (optimal_cost accessD).1.symm,nine_dual_inequality⟩
  rw [primal]
  exact nonattainment

end Sharing.Nine
