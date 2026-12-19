import Sharing.Linear

namespace Sharing.Small
open SpanCode Finset

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

abbrev P4 := Fin 4
abbrev Family := Finset (Finset P4)
def basis : Fin 28 → Family
  | 0 => {{0}}
  | 1 => {{0}, {1}}
  | 2 => {{0}, {1}, {2}}
  | 3 => {{0}, {1}, {2}, {3}}
  | 4 => {{0}, {1}, {2, 3}}
  | 5 => {{0}, {1, 2}}
  | 6 => {{0}, {1, 2}, {1, 3}}
  | 7 => {{0}, {1, 2}, {1, 3}, {2, 3}}
  | 8 => {{0}, {1, 2, 3}}
  | 9 => {{0, 1}}
  | 10 => {{0, 1}, {0, 2}}
  | 11 => {{0, 1}, {0, 2}, {1, 2}}
  | 12 => {{0, 1}, {0, 2}, {1, 2}, {0, 3}}
  | 13 => {{0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}}
  | 14 => {{0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {2, 3}}
  | 15 => {{0, 1}, {0, 2}, {0, 3}}
  | 16 => {{0, 1}, {0, 2}, {0, 3}, {1, 2, 3}}
  | 17 => {{0, 1}, {0, 2}, {1, 3}}
  | 18 => {{0, 1}, {0, 2}, {1, 3}, {2, 3}}
  | 19 => {{0, 1}, {0, 2}, {1, 2, 3}}
  | 20 => {{0, 1}, {2, 3}}
  | 21 => {{0, 1}, {0, 2, 3}}
  | 22 => {{0, 1}, {0, 2, 3}, {1, 2, 3}}
  | 23 => {{0, 1, 2}}
  | 24 => {{0, 1, 2}, {0, 1, 3}}
  | 25 => {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}}
  | 26 => {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}}
  | _ => {{0, 1, 2, 3}}

def pattern (i : Fin 28) (A : Finset P4) : Prop := ∃ S ∈ basis i, S ⊆ A
instance (i : Fin 28) : DecidablePred (pattern i) := fun _ ↦ Finset.decidableExistsAndFinset

def hard (i : Fin 28) : Bool := i ∈ ({12,16,17,19} : Finset (Fin 28))
noncomputable def price (i : Fin 28) : ℝ := if hard i then 3 / 2 else 1
end Sharing.Small
