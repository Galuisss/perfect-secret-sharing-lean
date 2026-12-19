import Sharing.LinearSpec
import Sharing.Optimum

/-! The fifteen five-participant targets in Khazaei's separation theorem. -/
namespace Sharing.Five
open Finset

inductive Target where
  | g28 | g28dual | g30 | g30dual | g40 | g40dual | g53 | g53dual | g75 | g75dual | g76 | g76dual | g82 | g82dual | g88
  deriving DecidableEq, Repr

def generators : Target → Finset (Finset (Fin 5))
  | .g28 => {{0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {0, 4}, {2, 4}}
  | .g28dual => {{0, 1, 2}, {0, 1, 3}, {0, 2, 4}, {1, 2, 3, 4}}
  | .g30 => {{0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {0, 4}, {2, 3, 4}}
  | .g30dual => {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {0, 1, 4}, {1, 2, 3, 4}}
  | .g40 => {{0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 4}, {2, 3, 4}}
  | .g40dual => {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {0, 1, 4}, {1, 2, 4}}
  | .g53 => {{0, 1}, {0, 2}, {0, 3}, {1, 2, 3}, {1, 4}, {2, 4}}
  | .g53dual => {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {0, 1, 4}, {2, 3, 4}}
  | .g75 => {{0, 1}, {0, 2}, {1, 3}, {1, 2, 4}, {0, 3, 4}}
  | .g75dual => {{0, 1}, {0, 2, 3}, {1, 2, 3}, {0, 2, 4}, {1, 3, 4}}
  | .g76 => {{0, 1}, {0, 2}, {1, 3}, {1, 2, 4}, {0, 3, 4}, {2, 3, 4}}
  | .g76dual => {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 4}, {0, 2, 4}, {1, 3, 4}}
  | .g82 => {{0, 1}, {0, 2}, {1, 2, 3}, {1, 2, 4}, {0, 3, 4}, {1, 3, 4}}
  | .g82dual => {{0, 1}, {0, 2, 3}, {1, 2, 3}, {0, 2, 4}, {1, 2, 4}, {0, 3, 4}}
  | .g88 => {{0, 1}, {0, 2}, {1, 2, 3}, {0, 3, 4}, {1, 3, 4}}

def auth (t : Target) (A : Finset (Fin 5)) : Prop :=
  ∃ B ∈ generators t, B ⊆ A

instance (t : Target) : DecidablePred (auth t) :=
  fun _ ↦ Finset.decidableExistsAndFinset

theorem target_access (t : Target) : Access (auth t) where
  full := by cases t <;> decide
  empty := by cases t <;> decide
  mono := by
    intro A B h
    rintro ⟨S,hS,e⟩
    exact ⟨S,hS,e.trans h⟩

def normal : Target → Fin 5 → ℕ
  | .g28 => ![4, 1, 1, 0, 0]
  | .g28dual => ![4, 1, 1, 0, 0]
  | .g30 => ![1, 1, 1, 0, 0]
  | .g30dual => ![1, 1, 0, 1, 0]
  | .g40 => ![1, 3, 1, 0, 0]
  | .g40dual => ![1, 2, 0, 0, 1]
  | .g53 => ![1, 0, 1, 0, 1]
  | .g53dual => ![1, 1, 0, 1, 0]
  | .g75 => ![2, 0, 0, 1, 0]
  | .g75dual => ![0, 2, 0, 1, 0]
  | .g76 => ![1, 2, 1, 0, 0]
  | .g76dual => ![1, 2, 0, 1, 0]
  | .g82 => ![2, 0, 0, 0, 1]
  | .g82dual => ![2, 0, 0, 0, 1]
  | .g88 => ![2, 0, 0, 0, 1]

def threshold : Target → ℕ
  | .g28 => 9
  | .g28dual => 9
  | .g30 => 5
  | .g30dual => 5
  | .g40 => 8
  | .g40dual => 6
  | .g53 => 5
  | .g53dual => 5
  | .g75 => 4
  | .g75dual => 4
  | .g76 => 6
  | .g76dual => 6
  | .g82 => 4
  | .g82dual => 4
  | .g88 => 4

end Sharing.Five
