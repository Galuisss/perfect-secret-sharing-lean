import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

open scoped BigOperators Matrix

namespace Sharing

noncomputable section

variable {Ω Υ : Type*} [Fintype Ω]

/-- Matrix of conditional expectation in coordinates given by function values. -/
def conditionalMatrix (w : Ω → ℝ) (U : Ω → Υ) [DecidableEq Υ] : Matrix Ω Ω ℝ :=
  fun z y => if U z = U y then w y / (∑ x : Ω, if U z = U x then w x else 0) else 0

/-- The tensor product of the same matrix on every coordinate. -/
def tensorMatrix (m : ℕ) (A : Matrix Ω Ω ℝ) : Matrix (Fin m → Ω) (Fin m → Ω) ℝ :=
  fun z y => ∏ j, A (z j) (y j)

/-- A coordinatewise observation on a word. -/
def wordMap (m : ℕ) (X : Ω → Υ) (z : Fin m → Ω) : Fin m → Υ :=
  fun j => X (z j)

/-- An exact projection preserving all observation marginals with subexponential row bounds. -/
structure FiberProjection {ι 𝒳 : Type*} [DecidableEq Υ] [DecidableEq 𝒳] [DecidableEq Ω]
    (w : Ω → ℝ) (U : ι → Ω → Υ) (X : Ω → 𝒳) (α : ℝ) (m : ℕ) (b : ℝ) where
  P : Matrix (Fin m → Ω) (Fin m → Ω) ℝ
  idempotent : P * P = P
  unit : P *ᵥ 1 = 1
  preserve (i : ι) : tensorMatrix m (conditionalMatrix w (U i)) * P =
    tensorMatrix m (conditionalMatrix w (U i))
  fix (i : ι) : P * tensorMatrix m (conditionalMatrix w (U i)) =
    tensorMatrix m (conditionalMatrix w (U i))
  row (z : Fin m → Ω) : ∑ y, |P z y| ≤ b
  fiber (z : Fin m → Ω) (x : Fin m → 𝒳) :
    ∑ y, (if wordMap m X y = x then |P z y| else 0) ≤ b * α ^ m

end

end Sharing
