import Sharing.Main
import Sharing.RowBounds

/-! Statements of the general theorems in the paper. -/
open CsirmazAudit Filter
namespace Sharing

theorem projection_bounds : ProjectionBounds := by
  intro Ω X I Y _ _ _ _ _ _ _ _
  exact eventual_fiberProjection

/-- Theorem 2.1. The rate R is in nats. The color count may be any integer up to exp(m R). -/
theorem exact_coloring : ExactColoring := exact_coloring_of_rows projection_bounds

variable {P : Type} [Fintype P] [DecidableEq P] {auth : Finset P → Prop}

/-- Theorem 1.1, simultaneous atom and support bounds. -/
theorem perfect_realization : PerfectRealization P := realization_of_rows projection_bounds

/-- Theorem 1.1, the region identity. -/
theorem perfect_region (ha : Access auth) :
    closure (perfectRegion auth) = {v | Slice auth v} := region_of_rows projection_bounds ha

/-- Theorem 5.1, simultaneous bounds for partial schemes. -/
theorem partial_to_perfect (ha : Access auth) {h : Profile P}
    (good : EntropyApproximable h) (hd : 0 < condGap auth h) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ ℓ : ℕ in atTop, ∃ S : FiniteScheme P, S.perfect auth ∧ S.k = 2 ^ ℓ ∧ Uniform S ∧
      ∀ i : P, Real.log (Nat.card (Set.range (S.share i))) ≤
        ℓ * Real.log 2 * (h {some i} / condGap auth h + ε) :=
  partial_transfer perfect_realization ha good hd ε he

variable [Nonempty P]

/-- Corollary 1.2, including the liminf characterization. -/
theorem optimal_cost (ha : Access auth) :
    complexity auth = relaxed auth ∧
    IsLeast (cost '' {v | Slice auth v}) (complexity auth) ∧
    sInf (alphabetCosts auth) = complexity auth ∧
    IsLeast {c | ∃ D, Asymptotic auth D ∧ c = asymptoticCost D}
      (ENNReal.ofReal (complexity auth)) :=
  rate_of_rows projection_bounds ha

/-- Theorem 5.1, maximum over the bounded cone section. -/
theorem optimal_gap (ha : Access auth) :
    IsGreatest {d : ℝ | ∃ h : Profile P, EntropyApproximable h ∧
      cost h ≤ 1 ∧ h Finset.univ ≤ Fintype.card P ∧ d = condGap auth h} (rate auth) :=
  rate_formula perfect_realization ha

/-- Corollary 5.2. -/
theorem optimal_certificate (ha : Access auth) : IsLeast {r : ℝ | Certifies auth r} (rate auth) :=
  single_inequality perfect_realization ha

end Sharing
