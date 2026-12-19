import Sharing.Bridge
import Sharing.Color.Finite

namespace Sharing

/-- Theorem 2.1 from Lemma 2.2. -/
theorem exact_coloring_of_rows (rows : ProjectionBounds) : ExactColoring :=
  exact_coloring_of_bounds rows (by
    intro Ω X _ _ _ _ K L q b α η
    exact finite_exact_coloring)

end Sharing
