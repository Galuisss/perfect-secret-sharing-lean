import Mathlib.Basic.Real.Basic

namespace Sharing

/-- Finite parameters for a simultaneous coloring and correction. -/
structure ColoringBounds (N K L q : ℕ) (b α η : ℝ) : Prop where
  hK : 0 < K
  hL : 0 < L
  hq : 0 < q
  hb : 0 ≤ b
  hα : 0 ≤ α
  hsmall : (K : ℝ) * α ≤ 1
  hη : 0 < η
  hhalf : η ≤ 1 / 2
  hcontract : (N : ℝ) * η ^ L ≤ η
  hunion (k : ℕ) (hk : 0 < k) (hkL : k ≤ L) :
    (L : ℝ) * K * N * ((N : ℝ) + 1) *
      ((2 * (((2*q*k : ℕ) : ℝ) + 1)) ^ (2*q*k) * b ^ (2*q*k) *
        ((K : ℝ) * α) ^ (q*k)) < η ^ (2*q*k)

end Sharing
