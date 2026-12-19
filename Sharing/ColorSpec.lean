import Sharing.RowSpec
import SchemeEntropy

open CsirmazAudit Real Filter
namespace Sharing
noncomputable section
variable {Ω X I : Type} [Fintype Ω] [DecidableEq X] {Y : I → Type} [∀ i, DecidableEq (Y i)]

def blockMass (μ : FiniteLaw Ω) (m : ℕ) (y : Fin m → Ω) : ℝ :=
  ∏ j, μ.prob (y j)

def AtomCap (μ : FiniteLaw Ω) (x : Ω → X) (U : ∀ i, Ω → Y i) (α : ℝ) : Prop :=
  ∀ i u a, margin (fun y ↦ (x y, U i y)) μ.prob (a,u) ≤ α * margin (U i) μ.prob u

def Balanced (μ : FiniteLaw Ω) (x : Ω → X) (U : ∀ i, Ω → Y i)
    {m K : ℕ} (g : (Fin m → X) → Fin K) (ν : FiniteLaw (Fin m → Ω)) : Prop :=
  ∀ i a u, margin (fun y ↦ (g (wordMap m x y), wordMap m (U i) y)) ν.prob (a,u) =
    margin (wordMap m (U i)) (blockMass μ m) u / (K : ℝ)

def RationalLaw (μ : FiniteLaw Ω) : Prop := ∀ y, ∃ q : ℚ, μ.prob y = q

def ExactColoring : Prop :=
  ∀ {Ω X I : Type} [Fintype Ω] [Fintype X] [DecidableEq X] [Fintype I] [Nonempty I]
    {Y : I → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    (μ : FiniteLaw Ω) (x : Ω → X) (U : ∀ i, Ω → Y i) (α R : ℝ),
    (∀ y, 0 < μ.prob y) → 0 < α → AtomCap μ x U α → 0 < R → R < -Real.log α →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ K : ℕ, 0 < K → (K : ℝ) ≤ Real.exp (m * R) →
    ∃ (g : (Fin m → X) → Fin K) (ν : FiniteLaw (Fin m → Ω)),
      Balanced μ x U g ν ∧ (RationalLaw μ → RationalLaw ν) ∧
      ∀ y, |ν.prob y - blockMass μ m y| ≤ Real.exp (-(c * m)) * blockMass μ m y

end
end Sharing
