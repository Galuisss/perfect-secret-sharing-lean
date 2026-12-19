import Sharing.Five.LinearWitness

/-! Finite-field matrices for the labelled components in Khazaei, Tables 1 and 2.
The decoder and privacy vectors are verified by reduction in Lean. -/

open CsirmazAudit Sharing Finset

namespace Sharing.Five

namespace L3

def sets : Finset (Finset Players) := {{1}}
def maximal : Finset (Finset Players) := {{0, 2, 3, 4}}
def rows : MatrixRows 2 0 := ![[], [![1]], [], [], []]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    obtain rfl : A = _ := Finset.mem_singleton.mp hA
    exact ⟨![[], [1], [], [], []], by decide⟩
  · intro A hA
    obtain rfl : A = _ := Finset.mem_singleton.mp hA
    exact ⟨![1], by decide⟩

end L3

namespace L6

def sets : Finset (Finset Players) := {{0}, {4}}
def maximal : Finset (Finset Players) := {{1, 2, 3}}
def rows : MatrixRows 2 0 := ![[![1]], [], [], [], [![1]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact ⟨![[1], [], [], [], [0]], by decide⟩
    · exact ⟨![[0], [], [], [], [1]], by decide⟩
  · intro A hA
    obtain rfl : A = _ := Finset.mem_singleton.mp hA
    exact ⟨![1], by decide⟩

end L6

namespace L7

def sets : Finset (Finset Players) := {{1}, {2}}
def maximal : Finset (Finset Players) := {{0, 3, 4}}
def rows : MatrixRows 2 0 := ![[], [![1]], [![1]], [], []]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact ⟨![[], [1], [0], [], []], by decide⟩
    · exact ⟨![[], [0], [1], [], []], by decide⟩
  · intro A hA
    obtain rfl : A = _ := Finset.mem_singleton.mp hA
    exact ⟨![1], by decide⟩

end L7

namespace L8

def sets : Finset (Finset Players) := {{1}, {3}}
def maximal : Finset (Finset Players) := {{0, 2, 4}}
def rows : MatrixRows 2 0 := ![[], [![1]], [], [![1]], []]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact ⟨![[], [1], [], [0], []], by decide⟩
    · exact ⟨![[], [0], [], [1], []], by decide⟩
  · intro A hA
    obtain rfl : A = _ := Finset.mem_singleton.mp hA
    exact ⟨![1], by decide⟩

end L8

namespace L10

def sets : Finset (Finset Players) := {{0, 1}}
def maximal : Finset (Finset Players) := {{0, 2, 3, 4}, {1, 2, 3, 4}}
def rows : MatrixRows 2 1 := ![[![0, 1]], [![1, 1]], [], [], []]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    obtain rfl : A = _ := Finset.mem_singleton.mp hA
    exact ⟨![[1], [1], [], [], []], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact ⟨![1, 0], by decide⟩
    · exact ⟨![1, 1], by decide⟩

end L10

namespace L11

def sets : Finset (Finset Players) := {{1}, {0, 2}, {0, 3, 4}, {2, 3, 4}}
def maximal : Finset (Finset Players) := {{0, 3}, {2, 3}, {0, 4}, {2, 4}, {3, 4}}
def rows : MatrixRows 3 2 := ![[![0, 1, 1]], [![1, 0, 0]], [![1, 1, 1]], [![0, 0, 2]], [![2, 1, 0]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl
    · exact ⟨![[0], [1], [0], [0], [0]], by decide⟩
    · exact ⟨![[2], [0], [1], [0], [0]], by decide⟩
    · exact ⟨![[1], [0], [0], [1], [2]], by decide⟩
    · exact ⟨![[0], [0], [2], [2], [1]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · exact ⟨![1, 0, 0], by decide⟩
    · exact ⟨![1, 2, 0], by decide⟩
    · exact ⟨![1, 1, 2], by decide⟩
    · exact ⟨![1, 1, 1], by decide⟩
    · exact ⟨![1, 1, 0], by decide⟩

end L11

namespace L12

def sets : Finset (Finset Players) := {{1, 4}}
def maximal : Finset (Finset Players) := {{0, 1, 2, 3}, {0, 2, 3, 4}}
def rows : MatrixRows 2 1 := ![[], [![0, 1]], [], [], [![1, 1]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    obtain rfl : A = _ := Finset.mem_singleton.mp hA
    exact ⟨![[], [1], [], [], [1]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact ⟨![1, 0], by decide⟩
    · exact ⟨![1, 1], by decide⟩

end L12

namespace L13

def sets : Finset (Finset Players) := {{1, 2}, {0, 3}, {1, 4}}
def maximal : Finset (Finset Players) := {{0, 1}, {1, 3}, {0, 2, 4}, {2, 3, 4}}
def rows : MatrixRows 2 2 := ![[![0, 1, 0]], [![1, 1, 1]], [![0, 1, 1]], [![1, 1, 0]], [![0, 1, 1]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact ⟨![[0], [1], [1], [0], [0]], by decide⟩
    · exact ⟨![[1], [0], [0], [1], [0]], by decide⟩
    · exact ⟨![[0], [1], [0], [0], [1]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl
    · exact ⟨![1, 0, 1], by decide⟩
    · exact ⟨![1, 1, 0], by decide⟩
    · exact ⟨![1, 0, 0], by decide⟩
    · exact ⟨![1, 1, 1], by decide⟩

end L13

namespace L14

def sets : Finset (Finset Players) := {{2, 3}}
def maximal : Finset (Finset Players) := {{0, 1, 2, 4}, {0, 1, 3, 4}}
def rows : MatrixRows 2 1 := ![[], [], [![0, 1]], [![1, 1]], []]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    obtain rfl : A = _ := Finset.mem_singleton.mp hA
    exact ⟨![[], [], [1], [1], []], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact ⟨![1, 0], by decide⟩
    · exact ⟨![1, 1], by decide⟩

end L14

namespace L15

def sets : Finset (Finset Players) := {{0, 2}, {0, 3}, {2, 3}, {1, 4}}
def maximal : Finset (Finset Players) := {{0, 1}, {1, 2}, {1, 3}, {0, 4}, {2, 4}, {3, 4}}
def rows : MatrixRows 3 2 := ![[![0, 0, 2]], [![0, 1, 2]], [![1, 0, 2]], [![2, 0, 2]], [![1, 2, 1]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl
    · exact ⟨![[2], [0], [1], [0], [0]], by decide⟩
    · exact ⟨![[1], [0], [0], [2], [0]], by decide⟩
    · exact ⟨![[0], [0], [2], [1], [0]], by decide⟩
    · exact ⟨![[0], [1], [0], [0], [1]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨![1, 0, 0], by decide⟩
    · exact ⟨![1, 1, 1], by decide⟩
    · exact ⟨![1, 2, 2], by decide⟩
    · exact ⟨![1, 1, 0], by decide⟩
    · exact ⟨![1, 2, 1], by decide⟩
    · exact ⟨![1, 0, 2], by decide⟩

end L15

namespace L16

def sets : Finset (Finset Players) := {{0}, {1, 3}}
def maximal : Finset (Finset Players) := {{1, 2, 4}, {2, 3, 4}}
def rows : MatrixRows 2 1 := ![[![1, 0]], [![0, 1]], [], [![1, 1]], []]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact ⟨![[1], [0], [], [0], []], by decide⟩
    · exact ⟨![[0], [1], [], [1], []], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact ⟨![1, 0], by decide⟩
    · exact ⟨![1, 1], by decide⟩

end L16

namespace L17

def sets : Finset (Finset Players) := {{1, 3}, {2, 4}}
def maximal : Finset (Finset Players) := {{0, 1, 2}, {0, 2, 3}, {0, 1, 4}, {0, 3, 4}}
def rows : MatrixRows 2 2 := ![[], [![0, 1, 1]], [![0, 1, 0]], [![1, 1, 1]], [![1, 1, 0]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact ⟨![[], [1], [0], [1], [0]], by decide⟩
    · exact ⟨![[], [0], [1], [0], [1]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl
    · exact ⟨![1, 0, 0], by decide⟩
    · exact ⟨![1, 0, 1], by decide⟩
    · exact ⟨![1, 1, 1], by decide⟩
    · exact ⟨![1, 1, 0], by decide⟩

end L17

namespace L18

def sets : Finset (Finset Players) := {{0, 2}}
def maximal : Finset (Finset Players) := {{0, 1, 3, 4}, {1, 2, 3, 4}}
def rows : MatrixRows 2 1 := ![[![0, 1]], [], [![1, 1]], [], []]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    obtain rfl : A = _ := Finset.mem_singleton.mp hA
    exact ⟨![[1], [], [1], [], []], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact ⟨![1, 0], by decide⟩
    · exact ⟨![1, 1], by decide⟩

end L18

namespace L19

def sets : Finset (Finset Players) := {{1, 2}, {1, 4}}
def maximal : Finset (Finset Players) := {{0, 1, 3}, {0, 2, 3, 4}}
def rows : MatrixRows 2 1 := ![[], [![1, 1]], [![0, 1]], [], [![0, 1]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact ⟨![[], [1], [1], [], [0]], by decide⟩
    · exact ⟨![[], [1], [0], [], [1]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact ⟨![1, 1], by decide⟩
    · exact ⟨![1, 0], by decide⟩

end L19

namespace L20

def sets : Finset (Finset Players) := {{0, 2}, {0, 4}, {2, 4}}
def maximal : Finset (Finset Players) := {{0, 1, 3}, {1, 2, 3}, {1, 3, 4}}
def rows : MatrixRows 3 1 := ![[![0, 2]], [], [![2, 1]], [], [![2, 2]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact ⟨![[2], [], [2], [], [0]], by decide⟩
    · exact ⟨![[1], [], [0], [], [2]], by decide⟩
    · exact ⟨![[0], [], [1], [], [1]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact ⟨![1, 0], by decide⟩
    · exact ⟨![1, 1], by decide⟩
    · exact ⟨![1, 2], by decide⟩

end L20

namespace L21

def sets : Finset (Finset Players) := {{0, 2, 3}}
def maximal : Finset (Finset Players) := {{0, 1, 2, 4}, {0, 1, 3, 4}, {1, 2, 3, 4}}
def rows : MatrixRows 2 2 := ![[![0, 0, 1]], [], [![0, 1, 1]], [![1, 1, 0]], []]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    obtain rfl : A = _ := Finset.mem_singleton.mp hA
    exact ⟨![[1], [], [1], [1], []], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact ⟨![1, 0, 0], by decide⟩
    · exact ⟨![1, 1, 0], by decide⟩
    · exact ⟨![1, 1, 1], by decide⟩

end L21

namespace L22

def sets : Finset (Finset Players) := {{0, 3}, {0, 4}, {3, 4}}
def maximal : Finset (Finset Players) := {{0, 1, 2}, {1, 2, 3}, {1, 2, 4}}
def rows : MatrixRows 3 1 := ![[![0, 2]], [], [], [![1, 2]], [![2, 2]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact ⟨![[2], [], [], [1], [0]], by decide⟩
    · exact ⟨![[1], [], [], [0], [2]], by decide⟩
    · exact ⟨![[0], [], [], [2], [1]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact ⟨![1, 0], by decide⟩
    · exact ⟨![1, 1], by decide⟩
    · exact ⟨![1, 2], by decide⟩

end L22

namespace L24

def sets : Finset (Finset Players) := {{1, 2}, {0, 1, 3}, {0, 2, 3}}
def maximal : Finset (Finset Players) := {{0, 1, 4}, {0, 2, 4}, {0, 3, 4}, {1, 3, 4}, {2, 3, 4}}
def rows : MatrixRows 3 2 := ![[![0, 1, 0]], [![0, 2, 2]], [![1, 2, 2]], [![2, 1, 2]], []]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact ⟨![[0], [2], [1], [0], []], by decide⟩
    · exact ⟨![[2], [1], [0], [2], []], by decide⟩
    · exact ⟨![[1], [0], [2], [1], []], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · exact ⟨![1, 0, 0], by decide⟩
    · exact ⟨![1, 0, 1], by decide⟩
    · exact ⟨![1, 0, 2], by decide⟩
    · exact ⟨![1, 2, 1], by decide⟩
    · exact ⟨![1, 1, 0], by decide⟩

end L24

namespace L25

def sets : Finset (Finset Players) := {{1, 2, 4}}
def maximal : Finset (Finset Players) := {{0, 1, 2, 3}, {0, 1, 3, 4}, {0, 2, 3, 4}}
def rows : MatrixRows 2 2 := ![[], [![0, 0, 1]], [![0, 1, 1]], [], [![1, 1, 0]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    obtain rfl : A = _ := Finset.mem_singleton.mp hA
    exact ⟨![[], [1], [1], [], [1]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact ⟨![1, 0, 0], by decide⟩
    · exact ⟨![1, 1, 0], by decide⟩
    · exact ⟨![1, 1, 1], by decide⟩

end L25

namespace L26

def sets : Finset (Finset Players) := {{1}, {3, 4}}
def maximal : Finset (Finset Players) := {{0, 2, 3}, {0, 2, 4}}
def rows : MatrixRows 2 1 := ![[], [![1, 0]], [], [![0, 1]], [![1, 1]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact ⟨![[], [1], [], [0], [0]], by decide⟩
    · exact ⟨![[], [0], [], [1], [1]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact ⟨![1, 0], by decide⟩
    · exact ⟨![1, 1], by decide⟩

end L26

namespace L27

def sets : Finset (Finset Players) := {{2, 3}, {2, 4}}
def maximal : Finset (Finset Players) := {{0, 1, 2}, {0, 1, 3, 4}}
def rows : MatrixRows 2 1 := ![[], [], [![1, 1]], [![0, 1]], [![0, 1]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact ⟨![[], [], [1], [1], [0]], by decide⟩
    · exact ⟨![[], [], [1], [0], [1]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact ⟨![1, 1], by decide⟩
    · exact ⟨![1, 0], by decide⟩

end L27

namespace L28

def sets : Finset (Finset Players) := {{1, 2}, {3}, {1, 4}}
def maximal : Finset (Finset Players) := {{0, 1}, {0, 2, 4}}
def rows : MatrixRows 2 1 := ![[], [![1, 1]], [![0, 1]], [![1, 0]], [![0, 1]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact ⟨![[], [1], [1], [0], [0]], by decide⟩
    · exact ⟨![[], [0], [0], [1], [0]], by decide⟩
    · exact ⟨![[], [1], [0], [0], [1]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact ⟨![1, 1], by decide⟩
    · exact ⟨![1, 0], by decide⟩

end L28

namespace L29

def sets : Finset (Finset Players) := {{0, 1}, {0, 2}, {1, 3}, {2, 3}}
def maximal : Finset (Finset Players) := {{1, 2, 4}, {0, 3, 4}}
def rows : MatrixRows 2 1 := ![[![1, 1]], [![0, 1]], [![0, 1]], [![1, 1]], []]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl
    · exact ⟨![[1], [1], [0], [0], []], by decide⟩
    · exact ⟨![[1], [0], [1], [0], []], by decide⟩
    · exact ⟨![[0], [1], [0], [1], []], by decide⟩
    · exact ⟨![[0], [0], [1], [1], []], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact ⟨![1, 0], by decide⟩
    · exact ⟨![1, 1], by decide⟩

end L29

namespace L30

def sets : Finset (Finset Players) := {{0}, {3, 4}}
def maximal : Finset (Finset Players) := {{1, 2, 3}, {1, 2, 4}}
def rows : MatrixRows 2 1 := ![[![1, 0]], [], [], [![0, 1]], [![1, 1]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact ⟨![[1], [], [], [0], [0]], by decide⟩
    · exact ⟨![[0], [], [], [1], [1]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact ⟨![1, 0], by decide⟩
    · exact ⟨![1, 1], by decide⟩

end L30

namespace L31

def sets : Finset (Finset Players) := {{0, 1, 2}, {0, 1, 3}, {1, 2, 3}, {0, 1, 4}, {1, 3, 4}}
def maximal : Finset (Finset Players) := {{0, 1}, {1, 3}, {1, 2, 4}, {0, 2, 3, 4}}
def rows : MatrixRows 3 2 := ![[![0, 2, 1]], [![1, 2, 0]], [![0, 2, 2]], [![0, 0, 2]], [![0, 1, 1]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · exact ⟨![[1], [1], [1], [0], [0]], by decide⟩
    · exact ⟨![[2], [1], [0], [2], [0]], by decide⟩
    · exact ⟨![[0], [1], [2], [1], [0]], by decide⟩
    · exact ⟨![[1], [1], [0], [0], [2]], by decide⟩
    · exact ⟨![[0], [1], [0], [1], [1]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl
    · exact ⟨![1, 1, 1], by decide⟩
    · exact ⟨![1, 1, 0], by decide⟩
    · exact ⟨![1, 1, 2], by decide⟩
    · exact ⟨![1, 0, 0], by decide⟩

end L31

namespace L32

def sets : Finset (Finset Players) := {{0, 2}, {1, 2, 3}, {0, 4}, {1, 3, 4}}
def maximal : Finset (Finset Players) := {{0, 1, 3}, {1, 2, 4}, {2, 3, 4}}
def rows : MatrixRows 2 2 := ![[![0, 1, 0]], [![0, 0, 1]], [![1, 1, 0]], [![0, 1, 1]], [![1, 1, 0]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl
    · exact ⟨![[1], [0], [1], [0], [0]], by decide⟩
    · exact ⟨![[0], [1], [1], [1], [0]], by decide⟩
    · exact ⟨![[1], [0], [0], [0], [1]], by decide⟩
    · exact ⟨![[0], [1], [0], [1], [1]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact ⟨![1, 0, 0], by decide⟩
    · exact ⟨![1, 1, 0], by decide⟩
    · exact ⟨![1, 1, 1], by decide⟩

end L32

namespace L33

def sets : Finset (Finset Players) := {{0, 2}, {1, 3}, {1, 2, 4}, {0, 3, 4}, {2, 3, 4}}
def maximal : Finset (Finset Players) := {{1, 2}, {0, 3}, {2, 3}, {0, 1, 4}, {2, 4}, {3, 4}}
def rows : MatrixRows 3 2 := ![[![0, 1, 0]], [![0, 1, 2]], [![1, 2, 0]], [![2, 1, 2]], [![0, 2, 2]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · exact ⟨![[1], [0], [1], [0], [0]], by decide⟩
    · exact ⟨![[0], [1], [0], [2], [0]], by decide⟩
    · exact ⟨![[0], [2], [1], [0], [1]], by decide⟩
    · exact ⟨![[2], [0], [0], [2], [1]], by decide⟩
    · exact ⟨![[0], [0], [2], [1], [2]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨![1, 1, 1], by decide⟩
    · exact ⟨![1, 0, 2], by decide⟩
    · exact ⟨![1, 1, 0], by decide⟩
    · exact ⟨![1, 0, 0], by decide⟩
    · exact ⟨![1, 1, 2], by decide⟩
    · exact ⟨![1, 2, 1], by decide⟩

end L33

namespace L34

def sets : Finset (Finset Players) := {{0, 1}, {0, 2, 3}, {1, 2, 3}, {0, 2, 4}, {1, 3, 4}, {2, 3, 4}}
def maximal : Finset (Finset Players) := {{0, 2}, {1, 3}, {2, 3}, {1, 2, 4}, {0, 3, 4}}
def rows : MatrixRows 3 2 := ![[![2, 1, 0]], [![0, 2, 0]], [![0, 2, 1]], [![1, 0, 1]], [![0, 2, 2]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨![[2], [2], [0], [0], [0]], by decide⟩
    · exact ⟨![[1], [0], [1], [2], [0]], by decide⟩
    · exact ⟨![[0], [1], [2], [1], [0]], by decide⟩
    · exact ⟨![[2], [0], [1], [0], [1]], by decide⟩
    · exact ⟨![[0], [2], [0], [1], [1]], by decide⟩
    · exact ⟨![[0], [0], [1], [1], [2]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · exact ⟨![1, 1, 1], by decide⟩
    · exact ⟨![1, 0, 2], by decide⟩
    · exact ⟨![1, 2, 2], by decide⟩
    · exact ⟨![1, 0, 0], by decide⟩
    · exact ⟨![1, 1, 2], by decide⟩

end L34

namespace L35

def sets : Finset (Finset Players) := {{0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {0, 4}, {2, 4}, {3, 4}}
def maximal : Finset (Finset Players) := {{0}, {2, 3}, {1, 4}}
def rows : MatrixRows 3 1 := ![[![2, 2]], [![1, 2]], [![0, 2]], [![0, 1]], [![2, 1]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨![[1], [2], [0], [0], [0]], by decide⟩
    · exact ⟨![[2], [0], [1], [0], [0]], by decide⟩
    · exact ⟨![[0], [1], [2], [0], [0]], by decide⟩
    · exact ⟨![[2], [0], [0], [2], [0]], by decide⟩
    · exact ⟨![[0], [1], [0], [1], [0]], by decide⟩
    · exact ⟨![[1], [0], [0], [0], [1]], by decide⟩
    · exact ⟨![[0], [0], [2], [0], [2]], by decide⟩
    · exact ⟨![[0], [0], [0], [1], [2]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact ⟨![1, 2], by decide⟩
    · exact ⟨![1, 0], by decide⟩
    · exact ⟨![1, 1], by decide⟩

end L35

namespace L36

def sets : Finset (Finset Players) := {{0, 1, 3}, {0, 2, 4}, {1, 2, 3, 4}}
def maximal : Finset (Finset Players) := {{0, 1, 2}, {0, 2, 3}, {1, 2, 3}, {0, 1, 4}, {1, 2, 4}, {0, 3, 4}, {1, 3, 4}, {2, 3, 4}}
def rows : MatrixRows 3 3 := ![[![0, 1, 0, 1]], [![0, 0, 1, 2]], [![0, 0, 1, 0]], [![2, 1, 1, 0]], [![1, 1, 2, 1]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact ⟨![[1], [1], [0], [2], [0]], by decide⟩
    · exact ⟨![[2], [0], [1], [0], [1]], by decide⟩
    · exact ⟨![[0], [2], [2], [1], [2]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨![1, 0, 0, 0], by decide⟩
    · exact ⟨![1, 1, 0, 2], by decide⟩
    · exact ⟨![1, 1, 0, 0], by decide⟩
    · exact ⟨![1, 2, 1, 1], by decide⟩
    · exact ⟨![1, 2, 0, 0], by decide⟩
    · exact ⟨![1, 0, 1, 0], by decide⟩
    · exact ⟨![1, 2, 2, 2], by decide⟩
    · exact ⟨![1, 1, 0, 1], by decide⟩

end L36

namespace L38

def sets : Finset (Finset Players) := {{0, 1}, {1, 3}, {3, 4}}
def maximal : Finset (Finset Players) := {{0, 2, 3}, {0, 2, 4}, {1, 2, 4}}
def rows : MatrixRows 2 2 := ![[![0, 1, 1]], [![1, 1, 1]], [], [![0, 1, 1], ![0, 0, 1]], [![1, 1, 0]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact ⟨![[1], [1], [], [0, 0], [0]], by decide⟩
    · exact ⟨![[0], [1], [], [1, 0], [0]], by decide⟩
    · exact ⟨![[0], [0], [], [1, 1], [1]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact ⟨![1, 0, 0], by decide⟩
    · exact ⟨![1, 1, 1], by decide⟩
    · exact ⟨![1, 1, 0], by decide⟩

end L38

namespace L39

def sets : Finset (Finset Players) := {{0, 1}, {0, 4}, {1, 3, 4}}
def maximal : Finset (Finset Players) := {{0, 2, 3}, {1, 2, 3}, {1, 2, 4}, {2, 3, 4}}
def rows : MatrixRows 2 3 := ![[![1, 1, 1, 0]], [![0, 0, 1, 1], ![0, 1, 1, 0]], [], [![1, 1, 0, 0]], [![0, 1, 1, 0], ![0, 1, 1, 1]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact ⟨![[1], [0, 1], [], [0], [0, 0]], by decide⟩
    · exact ⟨![[1], [0, 0], [], [0], [1, 0]], by decide⟩
    · exact ⟨![[0], [1, 0], [], [1], [0, 1]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl
    · exact ⟨![1, 1, 0, 0], by decide⟩
    · exact ⟨![1, 1, 1, 1], by decide⟩
    · exact ⟨![1, 0, 0, 0], by decide⟩
    · exact ⟨![1, 1, 1, 0], by decide⟩

end L39

namespace L40

def sets : Finset (Finset Players) := {{0, 1}, {0, 2}, {1, 3}, {2, 3}, {2, 4}, {3, 4}}
def maximal : Finset (Finset Players) := {{1, 2}, {0, 3}, {0, 4}, {1, 4}}
def rows : MatrixRows 2 3 := ![[![1, 1, 1, 0]], [![0, 1, 1, 1], ![0, 1, 1, 0]], [![0, 1, 1, 0], ![0, 1, 0, 1], ![0, 1, 0, 0]], [![1, 0, 0, 1]], [![1, 1, 0, 1], ![1, 1, 0, 0]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨![[1], [0, 1], [0, 0, 0], [0], [0, 0]], by decide⟩
    · exact ⟨![[1], [0, 0], [1, 0, 0], [0], [0, 0]], by decide⟩
    · exact ⟨![[0], [1, 1], [0, 0, 0], [1], [0, 0]], by decide⟩
    · exact ⟨![[0], [0, 0], [0, 1, 1], [1], [0, 0]], by decide⟩
    · exact ⟨![[0], [0, 0], [0, 1, 0], [0], [1, 0]], by decide⟩
    · exact ⟨![[0], [0, 0], [0, 0, 0], [1], [1, 1]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl
    · exact ⟨![1, 0, 0, 0], by decide⟩
    · exact ⟨![1, 0, 1, 1], by decide⟩
    · exact ⟨![1, 1, 0, 0], by decide⟩
    · exact ⟨![1, 1, 1, 0], by decide⟩

end L40

namespace L41

def sets : Finset (Finset Players) := {{0, 3}, {1, 3}, {0, 4}, {2, 4}}
def maximal : Finset (Finset Players) := {{0, 1, 2}, {2, 3}, {1, 4}, {3, 4}}
def rows : MatrixRows 2 3 := ![[![1, 1, 1, 0]], [![1, 1, 0, 1]], [![1, 0, 0, 1]], [![0, 0, 1, 1], ![0, 1, 1, 0]], [![0, 1, 1, 1], ![0, 1, 1, 0]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl
    · exact ⟨![[1], [0], [0], [0, 1], [0, 0]], by decide⟩
    · exact ⟨![[0], [1], [0], [1, 1], [0, 0]], by decide⟩
    · exact ⟨![[1], [0], [0], [0, 0], [0, 1]], by decide⟩
    · exact ⟨![[0], [0], [1], [0, 0], [1, 1]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl
    · exact ⟨![1, 0, 1, 1], by decide⟩
    · exact ⟨![1, 1, 1, 1], by decide⟩
    · exact ⟨![1, 1, 1, 0], by decide⟩
    · exact ⟨![1, 0, 0, 0], by decide⟩

end L41

namespace L43

def sets : Finset (Finset Players) := {{0, 1, 2}, {1, 3}, {0, 2, 3}, {0, 1, 4}, {0, 2, 4}}
def maximal : Finset (Finset Players) := {{0, 1}, {0, 2}, {1, 2, 4}, {0, 3, 4}, {2, 3, 4}}
def rows : MatrixRows 3 3 := ![[![0, 0, 2, 1], ![0, 0, 0, 1]], [![2, 2, 2, 2]], [![1, 2, 0, 1]], [![0, 1, 1, 1]], [![0, 2, 1, 2]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · exact ⟨![[2, 0], [1], [2], [0], [0]], by decide⟩
    · exact ⟨![[0, 0], [2], [0], [2], [0]], by decide⟩
    · exact ⟨![[1, 0], [0], [1], [1], [0]], by decide⟩
    · exact ⟨![[2, 1], [2], [0], [0], [1]], by decide⟩
    · exact ⟨![[2, 2], [0], [1], [0], [2]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · exact ⟨![1, 2, 0, 0], by decide⟩
    · exact ⟨![1, 1, 0, 0], by decide⟩
    · exact ⟨![1, 1, 1, 0], by decide⟩
    · exact ⟨![1, 0, 0, 0], by decide⟩
    · exact ⟨![1, 2, 0, 1], by decide⟩

end L43

namespace L44

def sets : Finset (Finset Players) := {{0, 1}, {0, 2}, {0, 3}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4}}
def maximal : Finset (Finset Players) := {{1, 2}, {1, 3}, {0, 4}, {1, 4}, {2, 3, 4}}
def rows : MatrixRows 3 3 := ![[![2, 0, 1, 1]], [![1, 2, 1, 1], ![0, 0, 2, 2]], [![0, 0, 0, 2], ![0, 0, 1, 0]], [![0, 1, 0, 2], ![0, 1, 2, 1]], [![0, 1, 2, 0]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨![[2], [0, 2], [0, 0], [0, 0], [0]], by decide⟩
    · exact ⟨![[2], [0, 0], [2, 1], [0, 0], [0]], by decide⟩
    · exact ⟨![[2], [0, 0], [0, 0], [1, 2], [0]], by decide⟩
    · exact ⟨![[0], [1, 0], [0, 2], [1, 0], [0]], by decide⟩
    · exact ⟨![[0], [1, 2], [2, 2], [0, 0], [1]], by decide⟩
    · exact ⟨![[0], [1, 2], [0, 0], [2, 0], [2]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · exact ⟨![1, 1, 0, 0], by decide⟩
    · exact ⟨![1, 1, 2, 1], by decide⟩
    · exact ⟨![1, 0, 0, 1], by decide⟩
    · exact ⟨![1, 1, 1, 2], by decide⟩
    · exact ⟨![1, 0, 0, 0], by decide⟩

end L44

namespace L45

def sets : Finset (Finset Players) := {{0, 1}, {0, 3}, {1, 2, 3}, {2, 4}, {1, 3, 4}}
def maximal : Finset (Finset Players) := {{0, 2}, {1, 2}, {1, 3}, {2, 3}, {0, 4}, {1, 4}, {3, 4}}
def rows : MatrixRows 3 3 := ![[![2, 1, 2, 2]], [![0, 1, 2, 2], ![0, 0, 1, 2]], [![1, 0, 2, 2]], [![0, 2, 0, 1], ![0, 2, 1, 1]], [![2, 0, 2, 2]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · exact ⟨![[2], [1, 0], [0], [0, 0], [0]], by decide⟩
    · exact ⟨![[2], [0, 0], [0], [0, 2], [0]], by decide⟩
    · exact ⟨![[0], [2, 2], [1], [1, 1], [0]], by decide⟩
    · exact ⟨![[0], [0, 0], [2], [0, 0], [1]], by decide⟩
    · exact ⟨![[0], [1, 1], [0], [2, 2], [2]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨![1, 2, 0, 1], by decide⟩
    · exact ⟨![1, 1, 2, 2], by decide⟩
    · exact ⟨![1, 0, 0, 0], by decide⟩
    · exact ⟨![1, 1, 0, 1], by decide⟩
    · exact ⟨![1, 0, 0, 2], by decide⟩
    · exact ⟨![1, 2, 1, 1], by decide⟩
    · exact ⟨![1, 2, 0, 2], by decide⟩

end L45

namespace L46

def sets : Finset (Finset Players) := {{0, 1}, {0, 2, 3}, {1, 2, 4}}
def maximal : Finset (Finset Players) := {{1, 2, 3}, {0, 2, 4}, {0, 3, 4}, {1, 3, 4}, {2, 3, 4}}
def rows : MatrixRows 2 4 := ![[![0, 0, 0, 1, 0], ![0, 1, 0, 0, 1]], [![1, 0, 0, 1, 0]], [![0, 1, 1, 0, 1], ![0, 1, 1, 0, 0]], [![1, 1, 0, 0, 0]], [![0, 1, 1, 1, 1]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact ⟨![[1, 0], [1], [0, 0], [0], [0]], by decide⟩
    · exact ⟨![[0, 1], [0], [1, 1], [1], [0]], by decide⟩
    · exact ⟨![[0, 0], [1], [1, 0], [0], [1]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · exact ⟨![1, 1, 1, 1, 0], by decide⟩
    · exact ⟨![1, 0, 0, 0, 0], by decide⟩
    · exact ⟨![1, 1, 0, 0, 1], by decide⟩
    · exact ⟨![1, 1, 1, 1, 1], by decide⟩
    · exact ⟨![1, 1, 1, 0, 0], by decide⟩

end L46

namespace L47

def sets : Finset (Finset Players) := {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {0, 1, 4}, {1, 2, 4}, {1, 3, 4}, {2, 3, 4}}
def maximal : Finset (Finset Players) := {{0, 1}, {1, 2, 3}, {1, 4}, {0, 2, 4}, {0, 3, 4}}
def rows : MatrixRows 3 3 := ![[![1, 2, 1, 1]], [![0, 0, 0, 1]], [![0, 0, 1, 0], ![0, 1, 1, 1]], [![0, 1, 0, 2], ![0, 2, 2, 0]], [![1, 1, 2, 0]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨![[1], [1], [1, 1], [0, 0], [0]], by decide⟩
    · exact ⟨![[1], [1], [0, 0], [2, 1], [0]], by decide⟩
    · exact ⟨![[1], [0], [0, 1], [2, 2], [0]], by decide⟩
    · exact ⟨![[2], [1], [0, 0], [0, 0], [2]], by decide⟩
    · exact ⟨![[0], [1], [2, 2], [0, 0], [1]], by decide⟩
    · exact ⟨![[0], [1], [0, 0], [1, 2], [1]], by decide⟩
    · exact ⟨![[0], [0], [1, 2], [2, 2], [1]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · exact ⟨![1, 2, 1, 0], by decide⟩
    · exact ⟨![1, 0, 0, 0], by decide⟩
    · exact ⟨![1, 2, 0, 0], by decide⟩
    · exact ⟨![1, 2, 0, 1], by decide⟩
    · exact ⟨![1, 1, 2, 1], by decide⟩

end L47

namespace L48

def sets : Finset (Finset Players) := {{0, 1}, {0, 2, 3}, {1, 2, 3}, {0, 2, 4}, {0, 3, 4}}
def maximal : Finset (Finset Players) := {{0, 2}, {0, 3}, {0, 4}, {1, 2, 4}, {1, 3, 4}, {2, 3, 4}}
def rows : MatrixRows 3 4 := ![[![2, 1, 1, 1, 1]], [![0, 1, 1, 0, 2], ![0, 1, 1, 2, 0]], [![0, 0, 1, 0, 2], ![0, 2, 1, 1, 0]], [![1, 2, 2, 2, 0], ![2, 2, 1, 1, 2]], [![0, 0, 2, 2, 1]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · exact ⟨![[2], [2, 2], [0, 0], [0, 0], [0]], by decide⟩
    · exact ⟨![[2], [0, 0], [0, 1], [2, 2], [0]], by decide⟩
    · exact ⟨![[0], [0, 1], [1, 2], [0, 2], [0]], by decide⟩
    · exact ⟨![[2], [0, 0], [0, 2], [0, 0], [1]], by decide⟩
    · exact ⟨![[2], [0, 0], [0, 0], [1, 1], [2]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨![1, 2, 0, 2, 0], by decide⟩
    · exact ⟨![1, 0, 2, 2, 0], by decide⟩
    · exact ⟨![1, 1, 0, 0, 0], by decide⟩
    · exact ⟨![1, 0, 0, 0, 0], by decide⟩
    · exact ⟨![1, 2, 0, 2, 2], by decide⟩
    · exact ⟨![1, 2, 2, 0, 2], by decide⟩

end L48

namespace L49

def sets : Finset (Finset Players) := {{0, 1}, {0, 2}, {1, 3}, {2, 4}}
def maximal : Finset (Finset Players) := {{1, 2}, {2, 3}, {1, 4}, {0, 3, 4}}
def rows : MatrixRows 2 2 := ![[![0, 1, 1], ![0, 0, 1]], [![1, 1, 0]], [![1, 1, 1]], [![0, 1, 0]], [![0, 1, 1]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl
    · exact ⟨![[1, 1], [1], [0], [0], [0]], by decide⟩
    · exact ⟨![[1, 0], [0], [1], [0], [0]], by decide⟩
    · exact ⟨![[0, 0], [1], [0], [1], [0]], by decide⟩
    · exact ⟨![[0, 0], [0], [1], [0], [1]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl
    · exact ⟨![1, 1, 0], by decide⟩
    · exact ⟨![1, 0, 1], by decide⟩
    · exact ⟨![1, 1, 1], by decide⟩
    · exact ⟨![1, 0, 0], by decide⟩

end L49

namespace L50

def sets : Finset (Finset Players) := {{0, 1, 2}, {0, 1, 3}, {1, 2, 3}, {0, 2, 4}, {1, 2, 4}, {0, 3, 4}}
def maximal : Finset (Finset Players) := {{1, 2}, {0, 2, 3}, {0, 1, 4}, {1, 3, 4}, {2, 3, 4}}
def rows : MatrixRows 3 4 := ![[![0, 0, 1, 2, 1]], [![0, 1, 2, 2, 2], ![2, 2, 1, 2, 2]], [![0, 2, 0, 0, 2], ![0, 0, 2, 1, 1]], [![0, 0, 0, 1, 2], ![0, 0, 1, 2, 2]], [![1, 0, 1, 2, 0]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨![[2], [0, 2], [1, 1], [0, 0], [0]], by decide⟩
    · exact ⟨![[1], [2, 2], [0, 0], [1, 2], [0]], by decide⟩
    · exact ⟨![[0], [1, 2], [2, 2], [2, 1], [0]], by decide⟩
    · exact ⟨![[1], [0, 0], [0, 2], [0, 0], [1]], by decide⟩
    · exact ⟨![[0], [0, 1], [2, 0], [0, 0], [2]], by decide⟩
    · exact ⟨![[1], [0, 0], [0, 0], [0, 1], [1]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · exact ⟨![1, 2, 1, 0, 1], by decide⟩
    · exact ⟨![1, 0, 0, 0, 0], by decide⟩
    · exact ⟨![1, 0, 2, 0, 1], by decide⟩
    · exact ⟨![1, 2, 1, 2, 2], by decide⟩
    · exact ⟨![1, 1, 1, 2, 2], by decide⟩

end L50

namespace L51

def sets : Finset (Finset Players) := {{0, 1}, {1, 2}, {0, 2, 3}, {1, 4}, {0, 2, 4}}
def maximal : Finset (Finset Players) := {{0, 2}, {1, 3}, {0, 3, 4}, {2, 3, 4}}
def rows : MatrixRows 2 3 := ![[![0, 1, 0, 1], ![0, 0, 1, 0]], [![1, 1, 1, 1]], [![1, 0, 1, 1], ![1, 1, 0, 0]], [![0, 1, 1, 0]], [![0, 1, 1, 0], ![0, 1, 1, 1]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · exact ⟨![[1, 1], [1], [0, 0], [0], [0, 0]], by decide⟩
    · exact ⟨![[0, 0], [1], [1, 1], [0], [0, 0]], by decide⟩
    · exact ⟨![[0, 1], [0], [0, 1], [1], [0, 0]], by decide⟩
    · exact ⟨![[0, 0], [1], [0, 0], [0], [0, 1]], by decide⟩
    · exact ⟨![[1, 0], [0], [0, 1], [0], [1, 1]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl
    · exact ⟨![1, 1, 0, 1], by decide⟩
    · exact ⟨![1, 1, 1, 1], by decide⟩
    · exact ⟨![1, 0, 0, 0], by decide⟩
    · exact ⟨![1, 1, 1, 0], by decide⟩

end L51

namespace L52

def sets : Finset (Finset Players) := {{0, 1}, {0, 2}, {1, 3}, {1, 4}, {0, 3, 4}}
def maximal : Finset (Finset Players) := {{1, 2}, {0, 3}, {0, 4}, {2, 3, 4}}
def rows : MatrixRows 2 2 := ![[![1, 1, 0]], [![0, 1, 0], ![0, 1, 1]], [![0, 1, 0]], [![1, 1, 1]], [![1, 0, 1]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · exact ⟨![[1], [1, 0], [0], [0], [0]], by decide⟩
    · exact ⟨![[1], [0, 0], [1], [0], [0]], by decide⟩
    · exact ⟨![[0], [0, 1], [0], [1], [0]], by decide⟩
    · exact ⟨![[0], [1, 1], [0], [0], [1]], by decide⟩
    · exact ⟨![[1], [0, 0], [0], [1], [1]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl
    · exact ⟨![1, 0, 0], by decide⟩
    · exact ⟨![1, 1, 0], by decide⟩
    · exact ⟨![1, 1, 1], by decide⟩
    · exact ⟨![1, 0, 1], by decide⟩

end L52

namespace L53

def sets : Finset (Finset Players) := {{0, 1}, {0, 2}, {1, 2, 3}, {1, 2, 4}, {0, 3, 4}}
def maximal : Finset (Finset Players) := {{1, 2}, {0, 3}, {0, 4}, {1, 3, 4}, {2, 3, 4}}
def rows : MatrixRows 2 3 := ![[![1, 1, 1, 1]], [![0, 0, 1, 1], ![0, 1, 0, 0]], [![0, 0, 0, 1], ![0, 1, 1, 0]], [![1, 0, 1, 0]], [![1, 1, 0, 1]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · exact ⟨![[1], [1, 1], [0, 0], [0], [0]], by decide⟩
    · exact ⟨![[1], [0, 0], [1, 1], [0], [0]], by decide⟩
    · exact ⟨![[0], [1, 0], [1, 0], [1], [0]], by decide⟩
    · exact ⟨![[0], [0, 1], [1, 0], [0], [1]], by decide⟩
    · exact ⟨![[1], [0, 0], [0, 0], [1], [1]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · exact ⟨![1, 0, 0, 0], by decide⟩
    · exact ⟨![1, 1, 1, 1], by decide⟩
    · exact ⟨![1, 1, 0, 0], by decide⟩
    · exact ⟨![1, 0, 1, 1], by decide⟩
    · exact ⟨![1, 1, 1, 0], by decide⟩

end L53

end Sharing.Five
