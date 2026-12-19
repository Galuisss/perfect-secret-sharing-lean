import Sharing.Five.LinearWitness

/-! Finite-field matrices for the labelled components in Khazaei, Tables 1 and 2.
The decoder and privacy vectors are verified by reduction in Lean. -/

open CsirmazAudit Sharing Finset

namespace Sharing.Five

namespace L1

def sets : Finset (Finset Players) := {{0}}
def maximal : Finset (Finset Players) := {{1, 2, 3, 4}}
def rows : MatrixRows 2 0 := ![[![1]], [], [], [], []]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    obtain rfl : A = _ := Finset.mem_singleton.mp hA
    exact ⟨![[1], [], [], [], []], by decide⟩
  · intro A hA
    obtain rfl : A = _ := Finset.mem_singleton.mp hA
    exact ⟨![1], by decide⟩

end L1

namespace L2

def sets : Finset (Finset Players) := {{0}, {2, 3, 4}}
def maximal : Finset (Finset Players) := {{1, 2, 3}, {1, 2, 4}, {1, 3, 4}}
def rows : MatrixRows 2 2 := ![[![1, 0, 0]], [], [![0, 0, 1]], [![0, 1, 1]], [![1, 1, 0]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact ⟨![[1], [], [0], [0], [0]], by decide⟩
    · exact ⟨![[0], [], [1], [1], [1]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact ⟨![1, 0, 0], by decide⟩
    · exact ⟨![1, 1, 0], by decide⟩
    · exact ⟨![1, 1, 1], by decide⟩

end L2

namespace L4

def sets : Finset (Finset Players) := {{2}}
def maximal : Finset (Finset Players) := {{0, 1, 3, 4}}
def rows : MatrixRows 2 0 := ![[], [], [![1]], [], []]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    obtain rfl : A = _ := Finset.mem_singleton.mp hA
    exact ⟨![[], [], [1], [], []], by decide⟩
  · intro A hA
    obtain rfl : A = _ := Finset.mem_singleton.mp hA
    exact ⟨![1], by decide⟩

end L4

namespace L5

def sets : Finset (Finset Players) := {{3}}
def maximal : Finset (Finset Players) := {{0, 1, 2, 4}}
def rows : MatrixRows 2 0 := ![[], [], [], [![1]], []]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    obtain rfl : A = _ := Finset.mem_singleton.mp hA
    exact ⟨![[], [], [], [1], []], by decide⟩
  · intro A hA
    obtain rfl : A = _ := Finset.mem_singleton.mp hA
    exact ⟨![1], by decide⟩

end L5

namespace L9

def sets : Finset (Finset Players) := {{2}, {3}}
def maximal : Finset (Finset Players) := {{0, 1, 4}}
def rows : MatrixRows 2 0 := ![[], [], [![1]], [![1]], []]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact ⟨![[], [], [1], [0], []], by decide⟩
    · exact ⟨![[], [], [0], [1], []], by decide⟩
  · intro A hA
    obtain rfl : A = _ := Finset.mem_singleton.mp hA
    exact ⟨![1], by decide⟩

end L9

namespace L23

def sets : Finset (Finset Players) := {{1, 2}, {1, 3}, {2, 3}}
def maximal : Finset (Finset Players) := {{0, 1, 4}, {0, 2, 4}, {0, 3, 4}}
def rows : MatrixRows 3 1 := ![[], [![0, 2]], [![1, 2]], [![2, 2]], []]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact ⟨![[], [2], [1], [0], []], by decide⟩
    · exact ⟨![[], [1], [0], [2], []], by decide⟩
    · exact ⟨![[], [0], [2], [1], []], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact ⟨![1, 0], by decide⟩
    · exact ⟨![1, 1], by decide⟩
    · exact ⟨![1, 2], by decide⟩

end L23

namespace L37

def sets : Finset (Finset Players) := {{0}, {1, 2}, {1, 3}, {2, 3, 4}}
def maximal : Finset (Finset Players) := {{2, 3}, {1, 4}, {2, 4}, {3, 4}}
def rows : MatrixRows 3 2 := ![[![1, 0, 0]], [![0, 1, 2], ![0, 0, 2]], [![1, 2, 0]], [![1, 1, 1]], [![0, 0, 1]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl
    · exact ⟨![[1], [0, 0], [0], [0], [0]], by decide⟩
    · exact ⟨![[0], [1, 2], [1], [0], [0]], by decide⟩
    · exact ⟨![[0], [2, 2], [0], [1], [0]], by decide⟩
    · exact ⟨![[0], [0, 0], [2], [2], [1]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl
    · exact ⟨![1, 1, 1], by decide⟩
    · exact ⟨![1, 0, 0], by decide⟩
    · exact ⟨![1, 1, 0], by decide⟩
    · exact ⟨![1, 2, 0], by decide⟩

end L37

namespace L42

def sets : Finset (Finset Players) := {{0, 2}, {1, 2}, {0, 3}, {1, 3}, {0, 4}, {2, 3, 4}}
def maximal : Finset (Finset Players) := {{0, 1}, {2, 3}, {1, 4}, {2, 4}, {3, 4}}
def rows : MatrixRows 3 3 := ![[![2, 1, 0, 2]], [![0, 2, 0, 2], ![1, 1, 1, 2]], [![0, 2, 0, 1], ![0, 1, 1, 0]], [![0, 0, 1, 0], ![0, 2, 2, 1]], [![0, 2, 0, 1], ![2, 2, 2, 2]]]

set_option maxRecDepth 4000 in
theorem witness :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  refine profile_for_component rows (by decide) sets maximal (by decide) ?_ ?_
  · intro A hA
    simp only [sets, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨![[2], [0, 0], [2, 0], [0, 0], [0, 0]], by decide⟩
    · exact ⟨![[0], [1, 1], [2, 2], [0, 0], [0, 0]], by decide⟩
    · exact ⟨![[2], [0, 0], [0, 0], [2, 2], [0, 0]], by decide⟩
    · exact ⟨![[0], [0, 1], [0, 0], [0, 1], [0, 0]], by decide⟩
    · exact ⟨![[2], [0, 0], [0, 0], [0, 0], [2, 0]], by decide⟩
    · exact ⟨![[0], [0, 0], [1, 1], [0, 2], [2, 2]], by decide⟩
  · intro A hA
    simp only [maximal, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · exact ⟨![1, 2, 1, 1], by decide⟩
    · exact ⟨![1, 0, 0, 0], by decide⟩
    · exact ⟨![1, 0, 2, 0], by decide⟩
    · exact ⟨![1, 2, 1, 2], by decide⟩
    · exact ⟨![1, 1, 0, 1], by decide⟩

end L42

end Sharing.Five
