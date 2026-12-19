import SchemeProfiles

/-! Finite access structures and the normalized entropy region.
All entropy calculations use nats. A uniform ℓ-bit string has entropy ℓ log 2. -/

open CsirmazAudit Real Filter Finset
namespace Sharing
noncomputable section

variable {E P : Type}

def Flat [DecidableEq E] (D : ObservationLaw E) : Prop :=
  ∀ C x, margin (D.restrict C) D.law.prob (D.restrict C x) = Real.exp (-D.profile C)

structure Access [Fintype P] (auth : Finset P → Prop) : Prop where
  mono : ∀ ⦃A B⦄, A ⊆ B → auth A → auth B
  full : auth univ
  empty : ¬auth ∅

variable [DecidableEq P]

def cond (h : Finset (Option P) → ℝ) (A : Finset P) : ℝ :=
  h (insert none (A.image some)) - h (A.image some)

structure Slice (auth : Finset P → Prop) (h : Finset (Option P) → ℝ) : Prop where
  cone : EntropyApproximable h
  unit : h {none} = 1
  qualified : ∀ A, auth A → cond h A = 0
  forbidden : ∀ A, ¬auth A → cond h A = 1

/-- The two end bounds for the Rényi entropies, expressed on atoms and support. -/
def Band [DecidableEq E] (D : ObservationLaw E) (h : Finset E → ℝ) (b ε : ℝ) : Prop :=
  ∀ C, (∀ x, margin (D.restrict C) D.law.prob (D.restrict C x) ≤
    Real.exp (-(b * (h C - ε)))) ∧
    Real.log (Nat.card (Set.range (D.restrict C))) ≤ b * (h C + ε)

structure Realizes (auth : Finset P → Prop) (h : Finset (Option P) → ℝ)
    (ε : ℝ) (ℓ : ℕ) (D : FiniteScheme P) : Prop where
  perfect : D.perfect auth
  bits : D.k = 2 ^ ℓ
  uniform : ∀ s, margin D.secret D.law.prob s = 1 / (D.k : ℝ)
  rational : ∀ x, ∃ q : ℚ, D.law.prob x = q
  band : Band D.observations h (ℓ * Real.log 2) ε

def PerfectRealization (P : Type) [Fintype P] [DecidableEq P] : Prop :=
  ∀ {auth : Finset P → Prop}, Access auth → ∀ {h}, Slice auth h →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ ℓ : ℕ in atTop, ∃ D : FiniteScheme P, Realizes auth h ε ℓ D

end
end Sharing
