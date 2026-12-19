import Sharing.Coloring
import Sharing.Realize.Rate
import Sharing.Sequence
import Sharing.Certificate

/-! The general results of §§1–5, reduced to the tensor projection estimate. -/
namespace Sharing
open CsirmazAudit
open scoped Classical
variable {P : Type} [Fintype P] [DecidableEq P] {auth : Finset P → Prop}

theorem realization_of_rows (rows : ProjectionBounds) : PerfectRealization P :=
  perfect_realization_of_coloring (exact_coloring_of_rows rows)

theorem region_of_rows (rows : ProjectionBounds) (ha : Access auth) :
    closure (perfectRegion auth) = {v | Slice auth v} :=
  closure_theorem (realization_of_rows rows) ha

variable [Nonempty P]

theorem rate_of_rows (rows : ProjectionBounds) (ha : Access auth) :
    complexity auth = relaxed auth ∧
    IsLeast (cost '' {v | Slice auth v}) (complexity auth) ∧
    sInf (alphabetCosts auth) = complexity auth ∧
    IsLeast {c | ∃ D, Asymptotic auth D ∧ c = asymptoticCost D}
      (ENNReal.ofReal (complexity auth)) := by
  have r : PerfectRealization P := realization_of_rows rows
  obtain ⟨v,hv,eq,min⟩ := optimum ha
  rw [complexity_eq r ha]
  refine ⟨rfl,⟨⟨v,hv,eq⟩,?_⟩,alphabet_eq r ha,sequence_minimum r ha⟩
  rintro _ ⟨w,hw,rfl⟩
  exact min w hw

end Sharing
