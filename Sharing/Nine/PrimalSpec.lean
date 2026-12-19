import Sharing.Nine.Rank

open Finset
namespace Sharing.Nine

def RankClosure (cl : Finset E → Finset E) : Prop :=
  ∀ S : Finset E, ∃ B : Finset E, B ⊆ S ∧ B.card = rankN S ∧ S ⊆ cl B ∧
    ∃ T : Finset E, T.card + B.card = 6 ∧ cl (B ∪ T) = univ

structure PrimalSample {K : Type} [Fintype K] [DecidableEq K]
    (cl : Finset E → Finset E) (good : Finset (Fin 6 → K))
    (f : E → (Fin 6 → K) → K) : Prop where
  large : (Fintype.card K)^6 ≤ 2 * good.card
  bound : ∀ S : Finset E, ∀ i ∈ cl S, ∀ x ∈ good,
    ((good.filter (fun y ↦ ∀ j ∈ S, f j y = f j x)).image (f i)).card ≤ 6
  inj : ∀ x ∈ good, ∀ y ∈ good, (∀ i, f i x = f i y) → x = y

def PrimalData : Prop :=
  ∃ cl, RankClosure cl ∧ ∃ N : ℕ, ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 2],
    N ≤ Fintype.card K → ∃ good f, PrimalSample (K := K) cl good f

end Sharing.Nine
