import Sharing.Small.Catalogue
import Mathlib.Tactic.FinCases

namespace Sharing.Small
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
open SpanCode Finset

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace Case0
def R : Shares (ZMod 2) (Fin 4) 1 1 1 :=
  ![![![![1]]], ![![![0]]], ![![![0]]], ![![![0]]]]
def forbidden : Fin 1 → Finset (Fin 4) := ![{1, 2, 3}]

private theorem coverage : ∀ B, ¬(pattern 0) B → ∃ a, B ⊆ forbidden a := by decide

private theorem hides : ∀ a, Hides R (forbidden a) a := by decide

private theorem dec1 : ∃ d, Decodes R {0} d :=
  ⟨![![![1], ![0], ![0], ![0]]], by decide⟩

theorem witness : ∃ h, LinearScheme (pattern 0) h ∧ cost h ≤ 1/1 := by
  have hs : ∀ S ∈ basis 0, ∃ d, Decodes R S d := by
    intro S hS
    change S ∈ {{0}} at hS
    simp only [mem_singleton] at hS
    rcases hS with rfl
    · exact dec1
  have h := SpanCode.witness R (pattern 0) (by decide) (by decide)
    (fun _ ha ↦ by
      obtain ⟨S,hS,sub⟩ := ha
      exact ⟨S,sub,hs S hS⟩)
    (fun B hB ↦ by
      obtain ⟨a,ha⟩ := coverage B hB
      exact ⟨a,fun p hp ↦ hides a p (ha hp)⟩)
  simpa using h

end Case0

namespace Case1
def R : Shares (ZMod 2) (Fin 4) 1 1 1 :=
  ![![![![1]]], ![![![1]]], ![![![0]]], ![![![0]]]]
def forbidden : Fin 1 → Finset (Fin 4) := ![{2, 3}]

private theorem coverage : ∀ B, ¬(pattern 1) B → ∃ a, B ⊆ forbidden a := by decide

private theorem hides : ∀ a, Hides R (forbidden a) a := by decide

private theorem dec1 : ∃ d, Decodes R {0} d :=
  ⟨![![![1], ![0], ![0], ![0]]], by decide⟩
private theorem dec2 : ∃ d, Decodes R {1} d :=
  ⟨![![![0], ![1], ![0], ![0]]], by decide⟩

theorem witness : ∃ h, LinearScheme (pattern 1) h ∧ cost h ≤ 1/1 := by
  have hs : ∀ S ∈ basis 1, ∃ d, Decodes R S d := by
    intro S hS
    change S ∈ {{0}, {1}} at hS
    simp only [mem_insert,mem_singleton] at hS
    rcases hS with rfl|rfl
    · exact dec1
    · exact dec2
  have h := SpanCode.witness R (pattern 1) (by decide) (by decide)
    (fun _ ha ↦ by
      obtain ⟨S,hS,sub⟩ := ha
      exact ⟨S,sub,hs S hS⟩)
    (fun B hB ↦ by
      obtain ⟨a,ha⟩ := coverage B hB
      exact ⟨a,fun p hp ↦ hides a p (ha hp)⟩)
  simpa using h

end Case1

namespace Case2
def R : Shares (ZMod 2) (Fin 4) 1 1 1 :=
  ![![![![1]]], ![![![1]]], ![![![1]]], ![![![0]]]]
def forbidden : Fin 1 → Finset (Fin 4) := ![{3}]

private theorem coverage : ∀ B, ¬(pattern 2) B → ∃ a, B ⊆ forbidden a := by decide

private theorem hides : ∀ a, Hides R (forbidden a) a := by decide

private theorem dec1 : ∃ d, Decodes R {0} d :=
  ⟨![![![1], ![0], ![0], ![0]]], by decide⟩
private theorem dec2 : ∃ d, Decodes R {1} d :=
  ⟨![![![0], ![1], ![0], ![0]]], by decide⟩
private theorem dec4 : ∃ d, Decodes R {2} d :=
  ⟨![![![0], ![0], ![1], ![0]]], by decide⟩

theorem witness : ∃ h, LinearScheme (pattern 2) h ∧ cost h ≤ 1/1 := by
  have hs : ∀ S ∈ basis 2, ∃ d, Decodes R S d := by
    intro S hS
    change S ∈ {{0}, {1}, {2}} at hS
    simp only [mem_insert,mem_singleton] at hS
    rcases hS with rfl|rfl|rfl
    · exact dec1
    · exact dec2
    · exact dec4
  have h := SpanCode.witness R (pattern 2) (by decide) (by decide)
    (fun _ ha ↦ by
      obtain ⟨S,hS,sub⟩ := ha
      exact ⟨S,sub,hs S hS⟩)
    (fun B hB ↦ by
      obtain ⟨a,ha⟩ := coverage B hB
      exact ⟨a,fun p hp ↦ hides a p (ha hp)⟩)
  simpa using h

end Case2

namespace Case3
def R : Shares (ZMod 2) (Fin 4) 1 1 1 :=
  ![![![![1]]], ![![![1]]], ![![![1]]], ![![![1]]]]
def forbidden : Fin 1 → Finset (Fin 4) := ![∅]

private theorem coverage : ∀ B, ¬(pattern 3) B → ∃ a, B ⊆ forbidden a := by decide

private theorem hides : ∀ a, Hides R (forbidden a) a := by decide

private theorem dec1 : ∃ d, Decodes R {0} d :=
  ⟨![![![1], ![0], ![0], ![0]]], by decide⟩
private theorem dec2 : ∃ d, Decodes R {1} d :=
  ⟨![![![0], ![1], ![0], ![0]]], by decide⟩
private theorem dec4 : ∃ d, Decodes R {2} d :=
  ⟨![![![0], ![0], ![1], ![0]]], by decide⟩
private theorem dec8 : ∃ d, Decodes R {3} d :=
  ⟨![![![0], ![0], ![0], ![1]]], by decide⟩

theorem witness : ∃ h, LinearScheme (pattern 3) h ∧ cost h ≤ 1/1 := by
  have hs : ∀ S ∈ basis 3, ∃ d, Decodes R S d := by
    intro S hS
    change S ∈ {{0}, {1}, {2}, {3}} at hS
    simp only [mem_insert,mem_singleton] at hS
    rcases hS with rfl|rfl|rfl|rfl
    · exact dec1
    · exact dec2
    · exact dec4
    · exact dec8
  have h := SpanCode.witness R (pattern 3) (by decide) (by decide)
    (fun _ ha ↦ by
      obtain ⟨S,hS,sub⟩ := ha
      exact ⟨S,sub,hs S hS⟩)
    (fun B hB ↦ by
      obtain ⟨a,ha⟩ := coverage B hB
      exact ⟨a,fun p hp ↦ hides a p (ha hp)⟩)
  simpa using h

end Case3

namespace Case4
def R : Shares (ZMod 2) (Fin 4) 1 1 2 :=
  ![![![![1], ![1]]], ![![![1], ![1]]], ![![![0], ![1]]], ![![![1], ![0]]]]
def forbidden : Fin 2 → Finset (Fin 4) := ![{2}, {3}]

private theorem coverage : ∀ B, ¬(pattern 4) B → ∃ a, B ⊆ forbidden a := by decide

private theorem hides : ∀ a, Hides R (forbidden a) a := by decide

private theorem dec1 : ∃ d, Decodes R {0} d :=
  ⟨![![![1], ![0], ![0], ![0]]], by decide⟩
private theorem dec2 : ∃ d, Decodes R {1} d :=
  ⟨![![![0], ![1], ![0], ![0]]], by decide⟩
private theorem dec12 : ∃ d, Decodes R {2, 3} d :=
  ⟨![![![0], ![0], ![1], ![1]]], by decide⟩

theorem witness : ∃ h, LinearScheme (pattern 4) h ∧ cost h ≤ 1/1 := by
  have hs : ∀ S ∈ basis 4, ∃ d, Decodes R S d := by
    intro S hS
    change S ∈ {{0}, {1}, {2, 3}} at hS
    simp only [mem_insert,mem_singleton] at hS
    rcases hS with rfl|rfl|rfl
    · exact dec1
    · exact dec2
    · exact dec12
  have h := SpanCode.witness R (pattern 4) (by decide) (by decide)
    (fun _ ha ↦ by
      obtain ⟨S,hS,sub⟩ := ha
      exact ⟨S,sub,hs S hS⟩)
    (fun B hB ↦ by
      obtain ⟨a,ha⟩ := coverage B hB
      exact ⟨a,fun p hp ↦ hides a p (ha hp)⟩)
  simpa using h

end Case4

namespace Case5
def R : Shares (ZMod 2) (Fin 4) 1 1 2 :=
  ![![![![1], ![1]]], ![![![0], ![1]]], ![![![1], ![0]]], ![![![0], ![0]]]]
def forbidden : Fin 2 → Finset (Fin 4) := ![{1, 3}, {2, 3}]

private theorem coverage : ∀ B, ¬(pattern 5) B → ∃ a, B ⊆ forbidden a := by decide

private theorem hides : ∀ a, Hides R (forbidden a) a := by decide

private theorem dec1 : ∃ d, Decodes R {0} d :=
  ⟨![![![1], ![0], ![0], ![0]]], by decide⟩
private theorem dec6 : ∃ d, Decodes R {1, 2} d :=
  ⟨![![![0], ![1], ![1], ![0]]], by decide⟩

theorem witness : ∃ h, LinearScheme (pattern 5) h ∧ cost h ≤ 1/1 := by
  have hs : ∀ S ∈ basis 5, ∃ d, Decodes R S d := by
    intro S hS
    change S ∈ {{0}, {1, 2}} at hS
    simp only [mem_insert,mem_singleton] at hS
    rcases hS with rfl|rfl
    · exact dec1
    · exact dec6
  have h := SpanCode.witness R (pattern 5) (by decide) (by decide)
    (fun _ ha ↦ by
      obtain ⟨S,hS,sub⟩ := ha
      exact ⟨S,sub,hs S hS⟩)
    (fun B hB ↦ by
      obtain ⟨a,ha⟩ := coverage B hB
      exact ⟨a,fun p hp ↦ hides a p (ha hp)⟩)
  simpa using h

end Case5

namespace Case6
def R : Shares (ZMod 2) (Fin 4) 1 1 2 :=
  ![![![![1], ![1]]], ![![![0], ![1]]], ![![![1], ![0]]], ![![![1], ![0]]]]
def forbidden : Fin 2 → Finset (Fin 4) := ![{1}, {2, 3}]

private theorem coverage : ∀ B, ¬(pattern 6) B → ∃ a, B ⊆ forbidden a := by decide

private theorem hides : ∀ a, Hides R (forbidden a) a := by decide

private theorem dec1 : ∃ d, Decodes R {0} d :=
  ⟨![![![1], ![0], ![0], ![0]]], by decide⟩
private theorem dec6 : ∃ d, Decodes R {1, 2} d :=
  ⟨![![![0], ![1], ![1], ![0]]], by decide⟩
private theorem dec10 : ∃ d, Decodes R {1, 3} d :=
  ⟨![![![0], ![1], ![0], ![1]]], by decide⟩

theorem witness : ∃ h, LinearScheme (pattern 6) h ∧ cost h ≤ 1/1 := by
  have hs : ∀ S ∈ basis 6, ∃ d, Decodes R S d := by
    intro S hS
    change S ∈ {{0}, {1, 2}, {1, 3}} at hS
    simp only [mem_insert,mem_singleton] at hS
    rcases hS with rfl|rfl|rfl
    · exact dec1
    · exact dec6
    · exact dec10
  have h := SpanCode.witness R (pattern 6) (by decide) (by decide)
    (fun _ ha ↦ by
      obtain ⟨S,hS,sub⟩ := ha
      exact ⟨S,sub,hs S hS⟩)
    (fun B hB ↦ by
      obtain ⟨a,ha⟩ := coverage B hB
      exact ⟨a,fun p hp ↦ hides a p (ha hp)⟩)
  simpa using h

end Case6

namespace Case7
def R : Shares (ZMod 3) (Fin 4) 1 1 3 :=
  ![![![![1], ![1], ![1]]], ![![![0], ![2], ![1]]], ![![![1], ![0], ![2]]], ![![![2], ![1], ![0]]]]
def forbidden : Fin 3 → Finset (Fin 4) := ![{1}, {2}, {3}]

private theorem coverage : ∀ B, ¬(pattern 7) B → ∃ a, B ⊆ forbidden a := by decide

private theorem hides : ∀ a, Hides R (forbidden a) a := by decide

private theorem dec1 : ∃ d, Decodes R {0} d :=
  ⟨![![![1], ![0], ![0], ![0]]], by decide⟩
private theorem dec6 : ∃ d, Decodes R {1, 2} d :=
  ⟨![![![0], ![2], ![1], ![0]]], by decide⟩
private theorem dec10 : ∃ d, Decodes R {1, 3} d :=
  ⟨![![![0], ![1], ![0], ![2]]], by decide⟩
private theorem dec12 : ∃ d, Decodes R {2, 3} d :=
  ⟨![![![0], ![0], ![2], ![1]]], by decide⟩

theorem witness : ∃ h, LinearScheme (pattern 7) h ∧ cost h ≤ 1/1 := by
  have hs : ∀ S ∈ basis 7, ∃ d, Decodes R S d := by
    intro S hS
    change S ∈ {{0}, {1, 2}, {1, 3}, {2, 3}} at hS
    simp only [mem_insert,mem_singleton] at hS
    rcases hS with rfl|rfl|rfl|rfl
    · exact dec1
    · exact dec6
    · exact dec10
    · exact dec12
  have h := SpanCode.witness R (pattern 7) (by decide) (by decide)
    (fun _ ha ↦ by
      obtain ⟨S,hS,sub⟩ := ha
      exact ⟨S,sub,hs S hS⟩)
    (fun B hB ↦ by
      obtain ⟨a,ha⟩ := coverage B hB
      exact ⟨a,fun p hp ↦ hides a p (ha hp)⟩)
  simpa using h

end Case7

namespace Case8
def R : Shares (ZMod 2) (Fin 4) 1 1 3 :=
  ![![![![1], ![1], ![1]]], ![![![0], ![0], ![1]]], ![![![0], ![1], ![0]]], ![![![1], ![0], ![0]]]]
def forbidden : Fin 3 → Finset (Fin 4) := ![{1, 2}, {1, 3}, {2, 3}]

private theorem coverage : ∀ B, ¬(pattern 8) B → ∃ a, B ⊆ forbidden a := by decide

private theorem hides : ∀ a, Hides R (forbidden a) a := by decide

private theorem dec1 : ∃ d, Decodes R {0} d :=
  ⟨![![![1], ![0], ![0], ![0]]], by decide⟩
private theorem dec14 : ∃ d, Decodes R {1, 2, 3} d :=
  ⟨![![![0], ![1], ![1], ![1]]], by decide⟩

theorem witness : ∃ h, LinearScheme (pattern 8) h ∧ cost h ≤ 1/1 := by
  have hs : ∀ S ∈ basis 8, ∃ d, Decodes R S d := by
    intro S hS
    change S ∈ {{0}, {1, 2, 3}} at hS
    simp only [mem_insert,mem_singleton] at hS
    rcases hS with rfl|rfl
    · exact dec1
    · exact dec14
  have h := SpanCode.witness R (pattern 8) (by decide) (by decide)
    (fun _ ha ↦ by
      obtain ⟨S,hS,sub⟩ := ha
      exact ⟨S,sub,hs S hS⟩)
    (fun B hB ↦ by
      obtain ⟨a,ha⟩ := coverage B hB
      exact ⟨a,fun p hp ↦ hides a p (ha hp)⟩)
  simpa using h

end Case8

namespace Case9
def R : Shares (ZMod 2) (Fin 4) 1 1 2 :=
  ![![![![0], ![1]]], ![![![1], ![0]]], ![![![0], ![0]]], ![![![0], ![0]]]]
def forbidden : Fin 2 → Finset (Fin 4) := ![{0, 2, 3}, {1, 2, 3}]

private theorem coverage : ∀ B, ¬(pattern 9) B → ∃ a, B ⊆ forbidden a := by decide

private theorem hides : ∀ a, Hides R (forbidden a) a := by decide

private theorem dec3 : ∃ d, Decodes R {0, 1} d :=
  ⟨![![![1], ![1], ![0], ![0]]], by decide⟩

theorem witness : ∃ h, LinearScheme (pattern 9) h ∧ cost h ≤ 1/1 := by
  have hs : ∀ S ∈ basis 9, ∃ d, Decodes R S d := by
    intro S hS
    change S ∈ {{0, 1}} at hS
    simp only [mem_singleton] at hS
    rcases hS with rfl
    · exact dec3
  have h := SpanCode.witness R (pattern 9) (by decide) (by decide)
    (fun _ ha ↦ by
      obtain ⟨S,hS,sub⟩ := ha
      exact ⟨S,sub,hs S hS⟩)
    (fun B hB ↦ by
      obtain ⟨a,ha⟩ := coverage B hB
      exact ⟨a,fun p hp ↦ hides a p (ha hp)⟩)
  simpa using h

end Case9

namespace Case10
def R : Shares (ZMod 2) (Fin 4) 1 1 2 :=
  ![![![![0], ![1]]], ![![![1], ![0]]], ![![![1], ![0]]], ![![![0], ![0]]]]
def forbidden : Fin 2 → Finset (Fin 4) := ![{0, 3}, {1, 2, 3}]

private theorem coverage : ∀ B, ¬(pattern 10) B → ∃ a, B ⊆ forbidden a := by decide

private theorem hides : ∀ a, Hides R (forbidden a) a := by decide

private theorem dec3 : ∃ d, Decodes R {0, 1} d :=
  ⟨![![![1], ![1], ![0], ![0]]], by decide⟩
private theorem dec5 : ∃ d, Decodes R {0, 2} d :=
  ⟨![![![1], ![0], ![1], ![0]]], by decide⟩

theorem witness : ∃ h, LinearScheme (pattern 10) h ∧ cost h ≤ 1/1 := by
  have hs : ∀ S ∈ basis 10, ∃ d, Decodes R S d := by
    intro S hS
    change S ∈ {{0, 1}, {0, 2}} at hS
    simp only [mem_insert,mem_singleton] at hS
    rcases hS with rfl|rfl
    · exact dec3
    · exact dec5
  have h := SpanCode.witness R (pattern 10) (by decide) (by decide)
    (fun _ ha ↦ by
      obtain ⟨S,hS,sub⟩ := ha
      exact ⟨S,sub,hs S hS⟩)
    (fun B hB ↦ by
      obtain ⟨a,ha⟩ := coverage B hB
      exact ⟨a,fun p hp ↦ hides a p (ha hp)⟩)
  simpa using h

end Case10

namespace Case11
def R : Shares (ZMod 3) (Fin 4) 1 1 3 :=
  ![![![![0], ![2], ![1]]], ![![![2], ![0], ![1]]], ![![![1], ![2], ![0]]], ![![![0], ![0], ![0]]]]
def forbidden : Fin 3 → Finset (Fin 4) := ![{0, 3}, {1, 3}, {2, 3}]

private theorem coverage : ∀ B, ¬(pattern 11) B → ∃ a, B ⊆ forbidden a := by decide

private theorem hides : ∀ a, Hides R (forbidden a) a := by decide

private theorem dec3 : ∃ d, Decodes R {0, 1} d :=
  ⟨![![![2], ![2], ![0], ![0]]], by decide⟩
private theorem dec5 : ∃ d, Decodes R {0, 2} d :=
  ⟨![![![1], ![0], ![1], ![0]]], by decide⟩
private theorem dec6 : ∃ d, Decodes R {1, 2} d :=
  ⟨![![![0], ![1], ![2], ![0]]], by decide⟩

theorem witness : ∃ h, LinearScheme (pattern 11) h ∧ cost h ≤ 1/1 := by
  have hs : ∀ S ∈ basis 11, ∃ d, Decodes R S d := by
    intro S hS
    change S ∈ {{0, 1}, {0, 2}, {1, 2}} at hS
    simp only [mem_insert,mem_singleton] at hS
    rcases hS with rfl|rfl|rfl
    · exact dec3
    · exact dec5
    · exact dec6
  have h := SpanCode.witness R (pattern 11) (by decide) (by decide)
    (fun _ ha ↦ by
      obtain ⟨S,hS,sub⟩ := ha
      exact ⟨S,sub,hs S hS⟩)
    (fun B hB ↦ by
      obtain ⟨a,ha⟩ := coverage B hB
      exact ⟨a,fun p hp ↦ hides a p (ha hp)⟩)
  simpa using h

end Case11

namespace Case12
def R : Shares (ZMod 2) (Fin 4) 3 2 3 :=
  ![![![![0, 0], ![1, 0], ![1, 0]], ![![0, 0], ![0, 1], ![0, 1]], ![![0, 0], ![1, 1], ![0, 0]]], ![![![0, 1], ![0, 0], ![1, 0]], ![![1, 1], ![0, 0], ![0, 1]], ![![1, 1], ![0, 0], ![0, 0]]], ![![![1, 0], ![1, 1], ![0, 0]], ![![0, 1], ![1, 1], ![0, 0]], ![![0, 0], ![1, 0], ![0, 0]]], ![![![1, 0], ![0, 0], ![0, 0]], ![![0, 1], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]]]]
def forbidden : Fin 3 → Finset (Fin 4) := ![{0}, {1, 3}, {2, 3}]

private theorem coverage : ∀ B, ¬(pattern 12) B → ∃ a, B ⊆ forbidden a := by decide

private theorem hides : ∀ a, Hides R (forbidden a) a := by decide

private theorem dec3 : ∃ d, Decodes R {0, 1} d :=
  ⟨![![![0, 1, 1], ![1, 1, 0], ![0, 0, 0], ![0, 0, 0]], ![![1, 0, 1], ![1, 1, 1], ![0, 0, 0], ![0, 0, 0]]], by decide⟩
private theorem dec5 : ∃ d, Decodes R {0, 2} d :=
  ⟨![![![1, 0, 1], ![0, 0, 0], ![1, 0, 0], ![0, 0, 0]], ![![0, 1, 1], ![0, 0, 0], ![0, 1, 0], ![0, 0, 0]]], by decide⟩
private theorem dec6 : ∃ d, Decodes R {1, 2} d :=
  ⟨![![![0, 0, 0], ![1, 0, 0], ![1, 1, 1], ![0, 0, 0]], ![![0, 0, 0], ![0, 1, 0], ![1, 0, 1], ![0, 0, 0]]], by decide⟩
private theorem dec9 : ∃ d, Decodes R {0, 3} d :=
  ⟨![![![1, 0, 0], ![0, 0, 0], ![0, 0, 0], ![1, 0, 0]], ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0], ![0, 1, 0]]], by decide⟩

theorem witness : ∃ h, LinearScheme (pattern 12) h ∧ cost h ≤ 3/2 := by
  have hs : ∀ S ∈ basis 12, ∃ d, Decodes R S d := by
    intro S hS
    change S ∈ {{0, 1}, {0, 2}, {1, 2}, {0, 3}} at hS
    simp only [mem_insert,mem_singleton] at hS
    rcases hS with rfl|rfl|rfl|rfl
    · exact dec3
    · exact dec5
    · exact dec6
    · exact dec9
  have h := SpanCode.witness R (pattern 12) (by decide) (by decide)
    (fun _ ha ↦ by
      obtain ⟨S,hS,sub⟩ := ha
      exact ⟨S,sub,hs S hS⟩)
    (fun B hB ↦ by
      obtain ⟨a,ha⟩ := coverage B hB
      exact ⟨a,fun p hp ↦ hides a p (ha hp)⟩)
  simpa using h

end Case12

namespace Case13
def R : Shares (ZMod 3) (Fin 4) 1 1 3 :=
  ![![![![0], ![2], ![1]]], ![![![2], ![0], ![1]]], ![![![1], ![2], ![0]]], ![![![2], ![1], ![0]]]]
def forbidden : Fin 3 → Finset (Fin 4) := ![{0}, {1}, {2, 3}]

private theorem coverage : ∀ B, ¬(pattern 13) B → ∃ a, B ⊆ forbidden a := by decide

private theorem hides : ∀ a, Hides R (forbidden a) a := by decide

private theorem dec3 : ∃ d, Decodes R {0, 1} d :=
  ⟨![![![2], ![2], ![0], ![0]]], by decide⟩
private theorem dec5 : ∃ d, Decodes R {0, 2} d :=
  ⟨![![![1], ![0], ![1], ![0]]], by decide⟩
private theorem dec6 : ∃ d, Decodes R {1, 2} d :=
  ⟨![![![0], ![1], ![2], ![0]]], by decide⟩
private theorem dec9 : ∃ d, Decodes R {0, 3} d :=
  ⟨![![![1], ![0], ![0], ![2]]], by decide⟩
private theorem dec10 : ∃ d, Decodes R {1, 3} d :=
  ⟨![![![0], ![1], ![0], ![1]]], by decide⟩

theorem witness : ∃ h, LinearScheme (pattern 13) h ∧ cost h ≤ 1/1 := by
  have hs : ∀ S ∈ basis 13, ∃ d, Decodes R S d := by
    intro S hS
    change S ∈ {{0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}} at hS
    simp only [mem_insert,mem_singleton] at hS
    rcases hS with rfl|rfl|rfl|rfl|rfl
    · exact dec3
    · exact dec5
    · exact dec6
    · exact dec9
    · exact dec10
  have h := SpanCode.witness R (pattern 13) (by decide) (by decide)
    (fun _ ha ↦ by
      obtain ⟨S,hS,sub⟩ := ha
      exact ⟨S,sub,hs S hS⟩)
    (fun B hB ↦ by
      obtain ⟨a,ha⟩ := coverage B hB
      exact ⟨a,fun p hp ↦ hides a p (ha hp)⟩)
  simpa using h

end Case13

namespace Case14
def R : Shares (ZMod 5) (Fin 4) 1 1 4 :=
  ![![![![0], ![4], ![1], ![2]]], ![![![3], ![0], ![1], ![4]]], ![![![1], ![2], ![0], ![4]]], ![![![4], ![1], ![2], ![0]]]]
def forbidden : Fin 4 → Finset (Fin 4) := ![{0}, {1}, {2}, {3}]

private theorem coverage : ∀ B, ¬(pattern 14) B → ∃ a, B ⊆ forbidden a := by decide

private theorem hides : ∀ a, Hides R (forbidden a) a := by decide

private theorem dec3 : ∃ d, Decodes R {0, 1} d :=
  ⟨![![![4], ![2], ![0], ![0]]], by decide⟩
private theorem dec5 : ∃ d, Decodes R {0, 2} d :=
  ⟨![![![1], ![0], ![1], ![0]]], by decide⟩
private theorem dec6 : ∃ d, Decodes R {1, 2} d :=
  ⟨![![![0], ![1], ![3], ![0]]], by decide⟩
private theorem dec9 : ∃ d, Decodes R {0, 3} d :=
  ⟨![![![3], ![0], ![0], ![4]]], by decide⟩
private theorem dec10 : ∃ d, Decodes R {1, 3} d :=
  ⟨![![![0], ![4], ![0], ![1]]], by decide⟩
private theorem dec12 : ∃ d, Decodes R {2, 3} d :=
  ⟨![![![0], ![0], ![4], ![3]]], by decide⟩

theorem witness : ∃ h, LinearScheme (pattern 14) h ∧ cost h ≤ 1/1 := by
  have hs : ∀ S ∈ basis 14, ∃ d, Decodes R S d := by
    intro S hS
    change S ∈ {{0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {2, 3}} at hS
    simp only [mem_insert,mem_singleton] at hS
    rcases hS with rfl|rfl|rfl|rfl|rfl|rfl
    · exact dec3
    · exact dec5
    · exact dec6
    · exact dec9
    · exact dec10
    · exact dec12
  have h := SpanCode.witness R (pattern 14) (by decide) (by decide)
    (fun _ ha ↦ by
      obtain ⟨S,hS,sub⟩ := ha
      exact ⟨S,sub,hs S hS⟩)
    (fun B hB ↦ by
      obtain ⟨a,ha⟩ := coverage B hB
      exact ⟨a,fun p hp ↦ hides a p (ha hp)⟩)
  simpa using h

end Case14

namespace Case15
def R : Shares (ZMod 2) (Fin 4) 1 1 2 :=
  ![![![![0], ![1]]], ![![![1], ![0]]], ![![![1], ![0]]], ![![![1], ![0]]]]
def forbidden : Fin 2 → Finset (Fin 4) := ![{0}, {1, 2, 3}]

private theorem coverage : ∀ B, ¬(pattern 15) B → ∃ a, B ⊆ forbidden a := by decide

private theorem hides : ∀ a, Hides R (forbidden a) a := by decide

private theorem dec3 : ∃ d, Decodes R {0, 1} d :=
  ⟨![![![1], ![1], ![0], ![0]]], by decide⟩
private theorem dec5 : ∃ d, Decodes R {0, 2} d :=
  ⟨![![![1], ![0], ![1], ![0]]], by decide⟩
private theorem dec9 : ∃ d, Decodes R {0, 3} d :=
  ⟨![![![1], ![0], ![0], ![1]]], by decide⟩

theorem witness : ∃ h, LinearScheme (pattern 15) h ∧ cost h ≤ 1/1 := by
  have hs : ∀ S ∈ basis 15, ∃ d, Decodes R S d := by
    intro S hS
    change S ∈ {{0, 1}, {0, 2}, {0, 3}} at hS
    simp only [mem_insert,mem_singleton] at hS
    rcases hS with rfl|rfl|rfl
    · exact dec3
    · exact dec5
    · exact dec9
  have h := SpanCode.witness R (pattern 15) (by decide) (by decide)
    (fun _ ha ↦ by
      obtain ⟨S,hS,sub⟩ := ha
      exact ⟨S,sub,hs S hS⟩)
    (fun B hB ↦ by
      obtain ⟨a,ha⟩ := coverage B hB
      exact ⟨a,fun p hp ↦ hides a p (ha hp)⟩)
  simpa using h

end Case15

namespace Case16
def R : Shares (ZMod 2) (Fin 4) 3 2 4 :=
  ![![![![0, 0], ![1, 0], ![1, 0], ![1, 0]], ![![0, 0], ![0, 1], ![1, 0], ![0, 1]], ![![0, 0], ![1, 1], ![1, 1], ![0, 0]]], ![![![1, 1], ![0, 0], ![0, 0], ![1, 0]], ![![0, 0], ![0, 0], ![0, 0], ![0, 1]], ![![1, 0], ![0, 0], ![0, 0], ![0, 0]]], ![![![1, 0], ![0, 0], ![0, 0], ![0, 0]], ![![0, 1], ![0, 0], ![1, 1], ![0, 0]], ![![0, 0], ![0, 0], ![1, 0], ![0, 0]]], ![![![1, 1], ![1, 0], ![0, 0], ![0, 0]], ![![1, 0], ![0, 1], ![0, 0], ![0, 0]], ![![1, 0], ![0, 0], ![0, 0], ![0, 0]]]]
def forbidden : Fin 4 → Finset (Fin 4) := ![{0}, {1, 2}, {1, 3}, {2, 3}]

private theorem coverage : ∀ B, ¬(pattern 16) B → ∃ a, B ⊆ forbidden a := by decide

private theorem hides : ∀ a, Hides R (forbidden a) a := by decide

private theorem dec3 : ∃ d, Decodes R {0, 1} d :=
  ⟨![![![1, 0, 0], ![0, 0, 1], ![0, 0, 0], ![0, 0, 0]], ![![1, 0, 1], ![1, 1, 1], ![0, 0, 0], ![0, 0, 0]]], by decide⟩
private theorem dec5 : ∃ d, Decodes R {0, 2} d :=
  ⟨![![![1, 0, 0], ![0, 0, 0], ![1, 0, 0], ![0, 0, 0]], ![![0, 1, 0], ![0, 0, 0], ![0, 1, 0], ![0, 0, 0]]], by decide⟩
private theorem dec9 : ∃ d, Decodes R {0, 3} d :=
  ⟨![![![1, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 1]], ![![0, 1, 1], ![0, 0, 0], ![0, 0, 0], ![1, 1, 0]]], by decide⟩
private theorem dec14 : ∃ d, Decodes R {1, 2, 3} d :=
  ⟨![![![0, 0, 0], ![1, 0, 0], ![1, 0, 1], ![1, 0, 0]], ![![0, 0, 0], ![0, 1, 0], ![1, 1, 1], ![0, 1, 0]]], by decide⟩

theorem witness : ∃ h, LinearScheme (pattern 16) h ∧ cost h ≤ 3/2 := by
  have hs : ∀ S ∈ basis 16, ∃ d, Decodes R S d := by
    intro S hS
    change S ∈ {{0, 1}, {0, 2}, {0, 3}, {1, 2, 3}} at hS
    simp only [mem_insert,mem_singleton] at hS
    rcases hS with rfl|rfl|rfl|rfl
    · exact dec3
    · exact dec5
    · exact dec9
    · exact dec14
  have h := SpanCode.witness R (pattern 16) (by decide) (by decide)
    (fun _ ha ↦ by
      obtain ⟨S,hS,sub⟩ := ha
      exact ⟨S,sub,hs S hS⟩)
    (fun B hB ↦ by
      obtain ⟨a,ha⟩ := coverage B hB
      exact ⟨a,fun p hp ↦ hides a p (ha hp)⟩)
  simpa using h

end Case16

namespace Case17
def R : Shares (ZMod 2) (Fin 4) 3 2 3 :=
  ![![![![1, 0], ![0, 0], ![1, 0]], ![![0, 1], ![0, 0], ![0, 1]], ![![0, 0], ![0, 0], ![1, 1]]], ![![![0, 0], ![1, 0], ![1, 0]], ![![0, 0], ![0, 1], ![0, 1]], ![![0, 0], ![0, 0], ![1, 0]]], ![![![0, 0], ![1, 0], ![0, 0]], ![![0, 0], ![0, 1], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]]], ![![![1, 0], ![0, 0], ![0, 0]], ![![0, 1], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]]]]
def forbidden : Fin 3 → Finset (Fin 4) := ![{1, 2}, {0, 3}, {2, 3}]

private theorem coverage : ∀ B, ¬(pattern 17) B → ∃ a, B ⊆ forbidden a := by decide

private theorem hides : ∀ a, Hides R (forbidden a) a := by decide

private theorem dec3 : ∃ d, Decodes R {0, 1} d :=
  ⟨![![![1, 0, 0], ![1, 0, 1], ![0, 0, 0], ![0, 0, 0]], ![![0, 1, 1], ![0, 1, 1], ![0, 0, 0], ![0, 0, 0]]], by decide⟩
private theorem dec5 : ∃ d, Decodes R {0, 2} d :=
  ⟨![![![1, 0, 0], ![0, 0, 0], ![1, 0, 0], ![0, 0, 0]], ![![0, 1, 0], ![0, 0, 0], ![0, 1, 0], ![0, 0, 0]]], by decide⟩
private theorem dec10 : ∃ d, Decodes R {1, 3} d :=
  ⟨![![![0, 0, 0], ![1, 0, 0], ![0, 0, 0], ![1, 0, 0]], ![![0, 0, 0], ![0, 1, 0], ![0, 0, 0], ![0, 1, 0]]], by decide⟩

theorem witness : ∃ h, LinearScheme (pattern 17) h ∧ cost h ≤ 3/2 := by
  have hs : ∀ S ∈ basis 17, ∃ d, Decodes R S d := by
    intro S hS
    change S ∈ {{0, 1}, {0, 2}, {1, 3}} at hS
    simp only [mem_insert,mem_singleton] at hS
    rcases hS with rfl|rfl|rfl
    · exact dec3
    · exact dec5
    · exact dec10
  have h := SpanCode.witness R (pattern 17) (by decide) (by decide)
    (fun _ ha ↦ by
      obtain ⟨S,hS,sub⟩ := ha
      exact ⟨S,sub,hs S hS⟩)
    (fun B hB ↦ by
      obtain ⟨a,ha⟩ := coverage B hB
      exact ⟨a,fun p hp ↦ hides a p (ha hp)⟩)
  simpa using h

end Case17

namespace Case18
def R : Shares (ZMod 2) (Fin 4) 1 1 2 :=
  ![![![![1], ![0]]], ![![![0], ![1]]], ![![![0], ![1]]], ![![![1], ![0]]]]
def forbidden : Fin 2 → Finset (Fin 4) := ![{1, 2}, {0, 3}]

private theorem coverage : ∀ B, ¬(pattern 18) B → ∃ a, B ⊆ forbidden a := by decide

private theorem hides : ∀ a, Hides R (forbidden a) a := by decide

private theorem dec3 : ∃ d, Decodes R {0, 1} d :=
  ⟨![![![1], ![1], ![0], ![0]]], by decide⟩
private theorem dec5 : ∃ d, Decodes R {0, 2} d :=
  ⟨![![![1], ![0], ![1], ![0]]], by decide⟩
private theorem dec10 : ∃ d, Decodes R {1, 3} d :=
  ⟨![![![0], ![1], ![0], ![1]]], by decide⟩
private theorem dec12 : ∃ d, Decodes R {2, 3} d :=
  ⟨![![![0], ![0], ![1], ![1]]], by decide⟩

theorem witness : ∃ h, LinearScheme (pattern 18) h ∧ cost h ≤ 1/1 := by
  have hs : ∀ S ∈ basis 18, ∃ d, Decodes R S d := by
    intro S hS
    change S ∈ {{0, 1}, {0, 2}, {1, 3}, {2, 3}} at hS
    simp only [mem_insert,mem_singleton] at hS
    rcases hS with rfl|rfl|rfl|rfl
    · exact dec3
    · exact dec5
    · exact dec10
    · exact dec12
  have h := SpanCode.witness R (pattern 18) (by decide) (by decide)
    (fun _ ha ↦ by
      obtain ⟨S,hS,sub⟩ := ha
      exact ⟨S,sub,hs S hS⟩)
    (fun B hB ↦ by
      obtain ⟨a,ha⟩ := coverage B hB
      exact ⟨a,fun p hp ↦ hides a p (ha hp)⟩)
  simpa using h

end Case18

namespace Case19
def R : Shares (ZMod 2) (Fin 4) 3 2 4 :=
  ![![![![1, 0], ![0, 0], ![0, 1], ![1, 0]], ![![0, 1], ![0, 0], ![1, 0], ![0, 1]], ![![1, 1], ![0, 0], ![0, 0], ![0, 0]]], ![![![0, 0], ![0, 1], ![0, 0], ![1, 0]], ![![0, 0], ![1, 1], ![0, 0], ![0, 1]], ![![0, 0], ![1, 1], ![0, 0], ![0, 0]]], ![![![0, 0], ![1, 0], ![1, 1], ![0, 0]], ![![0, 0], ![0, 1], ![1, 1], ![0, 0]], ![![0, 0], ![0, 0], ![1, 0], ![0, 0]]], ![![![1, 0], ![0, 0], ![0, 0], ![0, 0]], ![![0, 1], ![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0], ![0, 0]]]]
def forbidden : Fin 4 → Finset (Fin 4) := ![{1, 2}, {0, 3}, {1, 3}, {2, 3}]

private theorem coverage : ∀ B, ¬(pattern 19) B → ∃ a, B ⊆ forbidden a := by decide

private theorem hides : ∀ a, Hides R (forbidden a) a := by decide

private theorem dec3 : ∃ d, Decodes R {0, 1} d :=
  ⟨![![![0, 1, 1], ![1, 1, 0], ![0, 0, 0], ![0, 0, 0]], ![![1, 0, 1], ![1, 1, 1], ![0, 0, 0], ![0, 0, 0]]], by decide⟩
private theorem dec5 : ∃ d, Decodes R {0, 2} d :=
  ⟨![![![1, 0, 0], ![0, 0, 0], ![1, 0, 0], ![0, 0, 0]], ![![0, 1, 0], ![0, 0, 0], ![0, 1, 0], ![0, 0, 0]]], by decide⟩
private theorem dec14 : ∃ d, Decodes R {1, 2, 3} d :=
  ⟨![![![0, 0, 0], ![1, 0, 0], ![1, 1, 1], ![1, 0, 0]], ![![0, 0, 0], ![0, 1, 0], ![1, 0, 1], ![0, 1, 0]]], by decide⟩

theorem witness : ∃ h, LinearScheme (pattern 19) h ∧ cost h ≤ 3/2 := by
  have hs : ∀ S ∈ basis 19, ∃ d, Decodes R S d := by
    intro S hS
    change S ∈ {{0, 1}, {0, 2}, {1, 2, 3}} at hS
    simp only [mem_insert,mem_singleton] at hS
    rcases hS with rfl|rfl|rfl
    · exact dec3
    · exact dec5
    · exact dec14
  have h := SpanCode.witness R (pattern 19) (by decide) (by decide)
    (fun _ ha ↦ by
      obtain ⟨S,hS,sub⟩ := ha
      exact ⟨S,sub,hs S hS⟩)
    (fun B hB ↦ by
      obtain ⟨a,ha⟩ := coverage B hB
      exact ⟨a,fun p hp ↦ hides a p (ha hp)⟩)
  simpa using h

end Case19

namespace Case20
def R : Shares (ZMod 2) (Fin 4) 1 1 4 :=
  ![![![![0], ![1], ![0], ![1]]], ![![![1], ![0], ![1], ![0]]], ![![![0], ![0], ![1], ![1]]], ![![![1], ![1], ![0], ![0]]]]
def forbidden : Fin 4 → Finset (Fin 4) := ![{0, 2}, {1, 2}, {0, 3}, {1, 3}]

private theorem coverage : ∀ B, ¬(pattern 20) B → ∃ a, B ⊆ forbidden a := by decide

private theorem hides : ∀ a, Hides R (forbidden a) a := by decide

private theorem dec3 : ∃ d, Decodes R {0, 1} d :=
  ⟨![![![1], ![1], ![0], ![0]]], by decide⟩
private theorem dec12 : ∃ d, Decodes R {2, 3} d :=
  ⟨![![![0], ![0], ![1], ![1]]], by decide⟩

theorem witness : ∃ h, LinearScheme (pattern 20) h ∧ cost h ≤ 1/1 := by
  have hs : ∀ S ∈ basis 20, ∃ d, Decodes R S d := by
    intro S hS
    change S ∈ {{0, 1}, {2, 3}} at hS
    simp only [mem_insert,mem_singleton] at hS
    rcases hS with rfl|rfl
    · exact dec3
    · exact dec12
  have h := SpanCode.witness R (pattern 20) (by decide) (by decide)
    (fun _ ha ↦ by
      obtain ⟨S,hS,sub⟩ := ha
      exact ⟨S,sub,hs S hS⟩)
    (fun B hB ↦ by
      obtain ⟨a,ha⟩ := coverage B hB
      exact ⟨a,fun p hp ↦ hides a p (ha hp)⟩)
  simpa using h

end Case20

namespace Case21
def R : Shares (ZMod 2) (Fin 4) 1 1 3 :=
  ![![![![0], ![0], ![1]]], ![![![1], ![1], ![0]]], ![![![0], ![1], ![0]]], ![![![1], ![0], ![0]]]]
def forbidden : Fin 3 → Finset (Fin 4) := ![{0, 2}, {0, 3}, {1, 2, 3}]

private theorem coverage : ∀ B, ¬(pattern 21) B → ∃ a, B ⊆ forbidden a := by decide

private theorem hides : ∀ a, Hides R (forbidden a) a := by decide

private theorem dec3 : ∃ d, Decodes R {0, 1} d :=
  ⟨![![![1], ![1], ![0], ![0]]], by decide⟩
private theorem dec13 : ∃ d, Decodes R {0, 2, 3} d :=
  ⟨![![![1], ![0], ![1], ![1]]], by decide⟩

theorem witness : ∃ h, LinearScheme (pattern 21) h ∧ cost h ≤ 1/1 := by
  have hs : ∀ S ∈ basis 21, ∃ d, Decodes R S d := by
    intro S hS
    change S ∈ {{0, 1}, {0, 2, 3}} at hS
    simp only [mem_insert,mem_singleton] at hS
    rcases hS with rfl|rfl
    · exact dec3
    · exact dec13
  have h := SpanCode.witness R (pattern 21) (by decide) (by decide)
    (fun _ ha ↦ by
      obtain ⟨S,hS,sub⟩ := ha
      exact ⟨S,sub,hs S hS⟩)
    (fun B hB ↦ by
      obtain ⟨a,ha⟩ := coverage B hB
      exact ⟨a,fun p hp ↦ hides a p (ha hp)⟩)
  simpa using h

end Case21

namespace Case22
def R : Shares (ZMod 3) (Fin 4) 1 1 5 :=
  ![![![![0], ![1], ![0], ![1], ![2]]], ![![![1], ![0], ![1], ![0], ![2]]], ![![![0], ![0], ![1], ![2], ![0]]], ![![![2], ![1], ![0], ![0], ![0]]]]
def forbidden : Fin 5 → Finset (Fin 4) := ![{0, 2}, {1, 2}, {0, 3}, {1, 3}, {2, 3}]

private theorem coverage : ∀ B, ¬(pattern 22) B → ∃ a, B ⊆ forbidden a := by decide

private theorem hides : ∀ a, Hides R (forbidden a) a := by decide

private theorem dec3 : ∃ d, Decodes R {0, 1} d :=
  ⟨![![![1], ![1], ![0], ![0]]], by decide⟩
private theorem dec13 : ∃ d, Decodes R {0, 2, 3} d :=
  ⟨![![![2], ![0], ![1], ![2]]], by decide⟩
private theorem dec14 : ∃ d, Decodes R {1, 2, 3} d :=
  ⟨![![![0], ![2], ![2], ![1]]], by decide⟩

theorem witness : ∃ h, LinearScheme (pattern 22) h ∧ cost h ≤ 1/1 := by
  have hs : ∀ S ∈ basis 22, ∃ d, Decodes R S d := by
    intro S hS
    change S ∈ {{0, 1}, {0, 2, 3}, {1, 2, 3}} at hS
    simp only [mem_insert,mem_singleton] at hS
    rcases hS with rfl|rfl|rfl
    · exact dec3
    · exact dec13
    · exact dec14
  have h := SpanCode.witness R (pattern 22) (by decide) (by decide)
    (fun _ ha ↦ by
      obtain ⟨S,hS,sub⟩ := ha
      exact ⟨S,sub,hs S hS⟩)
    (fun B hB ↦ by
      obtain ⟨a,ha⟩ := coverage B hB
      exact ⟨a,fun p hp ↦ hides a p (ha hp)⟩)
  simpa using h

end Case22

namespace Case23
def R : Shares (ZMod 2) (Fin 4) 1 1 3 :=
  ![![![![0], ![0], ![1]]], ![![![0], ![1], ![0]]], ![![![1], ![0], ![0]]], ![![![0], ![0], ![0]]]]
def forbidden : Fin 3 → Finset (Fin 4) := ![{0, 1, 3}, {0, 2, 3}, {1, 2, 3}]

private theorem coverage : ∀ B, ¬(pattern 23) B → ∃ a, B ⊆ forbidden a := by decide

private theorem hides : ∀ a, Hides R (forbidden a) a := by decide

private theorem dec7 : ∃ d, Decodes R {0, 1, 2} d :=
  ⟨![![![1], ![1], ![1], ![0]]], by decide⟩

theorem witness : ∃ h, LinearScheme (pattern 23) h ∧ cost h ≤ 1/1 := by
  have hs : ∀ S ∈ basis 23, ∃ d, Decodes R S d := by
    intro S hS
    change S ∈ {{0, 1, 2}} at hS
    simp only [mem_singleton] at hS
    rcases hS with rfl
    · exact dec7
  have h := SpanCode.witness R (pattern 23) (by decide) (by decide)
    (fun _ ha ↦ by
      obtain ⟨S,hS,sub⟩ := ha
      exact ⟨S,sub,hs S hS⟩)
    (fun B hB ↦ by
      obtain ⟨a,ha⟩ := coverage B hB
      exact ⟨a,fun p hp ↦ hides a p (ha hp)⟩)
  simpa using h

end Case23

namespace Case24
def R : Shares (ZMod 2) (Fin 4) 1 1 3 :=
  ![![![![0], ![0], ![1]]], ![![![0], ![1], ![0]]], ![![![1], ![0], ![0]]], ![![![1], ![0], ![0]]]]
def forbidden : Fin 3 → Finset (Fin 4) := ![{0, 1}, {0, 2, 3}, {1, 2, 3}]

private theorem coverage : ∀ B, ¬(pattern 24) B → ∃ a, B ⊆ forbidden a := by decide

private theorem hides : ∀ a, Hides R (forbidden a) a := by decide

private theorem dec7 : ∃ d, Decodes R {0, 1, 2} d :=
  ⟨![![![1], ![1], ![1], ![0]]], by decide⟩
private theorem dec11 : ∃ d, Decodes R {0, 1, 3} d :=
  ⟨![![![1], ![1], ![0], ![1]]], by decide⟩

theorem witness : ∃ h, LinearScheme (pattern 24) h ∧ cost h ≤ 1/1 := by
  have hs : ∀ S ∈ basis 24, ∃ d, Decodes R S d := by
    intro S hS
    change S ∈ {{0, 1, 2}, {0, 1, 3}} at hS
    simp only [mem_insert,mem_singleton] at hS
    rcases hS with rfl|rfl
    · exact dec7
    · exact dec11
  have h := SpanCode.witness R (pattern 24) (by decide) (by decide)
    (fun _ ha ↦ by
      obtain ⟨S,hS,sub⟩ := ha
      exact ⟨S,sub,hs S hS⟩)
    (fun B hB ↦ by
      obtain ⟨a,ha⟩ := coverage B hB
      exact ⟨a,fun p hp ↦ hides a p (ha hp)⟩)
  simpa using h

end Case24

namespace Case25
def R : Shares (ZMod 3) (Fin 4) 1 1 4 :=
  ![![![![0], ![0], ![0], ![1]]], ![![![0], ![2], ![1], ![0]]], ![![![1], ![0], ![2], ![0]]], ![![![2], ![1], ![0], ![0]]]]
def forbidden : Fin 4 → Finset (Fin 4) := ![{0, 1}, {0, 2}, {0, 3}, {1, 2, 3}]

private theorem coverage : ∀ B, ¬(pattern 25) B → ∃ a, B ⊆ forbidden a := by decide

private theorem hides : ∀ a, Hides R (forbidden a) a := by decide

private theorem dec7 : ∃ d, Decodes R {0, 1, 2} d :=
  ⟨![![![1], ![2], ![1], ![0]]], by decide⟩
private theorem dec11 : ∃ d, Decodes R {0, 1, 3} d :=
  ⟨![![![1], ![1], ![0], ![2]]], by decide⟩
private theorem dec13 : ∃ d, Decodes R {0, 2, 3} d :=
  ⟨![![![1], ![0], ![2], ![1]]], by decide⟩

theorem witness : ∃ h, LinearScheme (pattern 25) h ∧ cost h ≤ 1/1 := by
  have hs : ∀ S ∈ basis 25, ∃ d, Decodes R S d := by
    intro S hS
    change S ∈ {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}} at hS
    simp only [mem_insert,mem_singleton] at hS
    rcases hS with rfl|rfl|rfl
    · exact dec7
    · exact dec11
    · exact dec13
  have h := SpanCode.witness R (pattern 25) (by decide) (by decide)
    (fun _ ha ↦ by
      obtain ⟨S,hS,sub⟩ := ha
      exact ⟨S,sub,hs S hS⟩)
    (fun B hB ↦ by
      obtain ⟨a,ha⟩ := coverage B hB
      exact ⟨a,fun p hp ↦ hides a p (ha hp)⟩)
  simpa using h

end Case25

namespace Case26
def R : Shares (ZMod 5) (Fin 4) 1 1 6 :=
  ![![![![0], ![0], ![4], ![0], ![1], ![3]]], ![![![0], ![2], ![0], ![1], ![0], ![3]]], ![![![1], ![0], ![0], ![3], ![2], ![0]]], ![![![4], ![1], ![3], ![0], ![0], ![0]]]]
def forbidden : Fin 6 → Finset (Fin 4) := ![{0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {2, 3}]

private theorem coverage : ∀ B, ¬(pattern 26) B → ∃ a, B ⊆ forbidden a := by decide

private theorem hides : ∀ a, Hides R (forbidden a) a := by decide

private theorem dec7 : ∃ d, Decodes R {0, 1, 2} d :=
  ⟨![![![4], ![3], ![1], ![0]]], by decide⟩
private theorem dec11 : ∃ d, Decodes R {0, 1, 3} d :=
  ⟨![![![1], ![1], ![0], ![4]]], by decide⟩
private theorem dec13 : ∃ d, Decodes R {0, 2, 3} d :=
  ⟨![![![2], ![0], ![2], ![1]]], by decide⟩
private theorem dec14 : ∃ d, Decodes R {1, 2, 3} d :=
  ⟨![![![0], ![2], ![3], ![2]]], by decide⟩

theorem witness : ∃ h, LinearScheme (pattern 26) h ∧ cost h ≤ 1/1 := by
  have hs : ∀ S ∈ basis 26, ∃ d, Decodes R S d := by
    intro S hS
    change S ∈ {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} at hS
    simp only [mem_insert,mem_singleton] at hS
    rcases hS with rfl|rfl|rfl|rfl
    · exact dec7
    · exact dec11
    · exact dec13
    · exact dec14
  have h := SpanCode.witness R (pattern 26) (by decide) (by decide)
    (fun _ ha ↦ by
      obtain ⟨S,hS,sub⟩ := ha
      exact ⟨S,sub,hs S hS⟩)
    (fun B hB ↦ by
      obtain ⟨a,ha⟩ := coverage B hB
      exact ⟨a,fun p hp ↦ hides a p (ha hp)⟩)
  simpa using h

end Case26

namespace Case27
def R : Shares (ZMod 2) (Fin 4) 1 1 4 :=
  ![![![![0], ![0], ![0], ![1]]], ![![![0], ![0], ![1], ![0]]], ![![![0], ![1], ![0], ![0]]], ![![![1], ![0], ![0], ![0]]]]
def forbidden : Fin 4 → Finset (Fin 4) := ![{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}]

private theorem coverage : ∀ B, ¬(pattern 27) B → ∃ a, B ⊆ forbidden a := by decide

private theorem hides : ∀ a, Hides R (forbidden a) a := by decide

private theorem dec15 : ∃ d, Decodes R {0, 1, 2, 3} d :=
  ⟨![![![1], ![1], ![1], ![1]]], by decide⟩

theorem witness : ∃ h, LinearScheme (pattern 27) h ∧ cost h ≤ 1/1 := by
  have hs : ∀ S ∈ basis 27, ∃ d, Decodes R S d := by
    intro S hS
    change S ∈ {{0, 1, 2, 3}} at hS
    simp only [mem_singleton] at hS
    rcases hS with rfl
    · exact dec15
  have h := SpanCode.witness R (pattern 27) (by decide) (by decide)
    (fun _ ha ↦ by
      obtain ⟨S,hS,sub⟩ := ha
      exact ⟨S,sub,hs S hS⟩)
    (fun B hB ↦ by
      obtain ⟨a,ha⟩ := coverage B hB
      exact ⟨a,fun p hp ↦ hides a p (ha hp)⟩)
  simpa using h

end Case27

theorem catalogue_witness (i : Fin 28) : ∃ h, LinearScheme (pattern i) h ∧ cost h ≤ price i := by
  fin_cases i
  · change ∃ h, LinearScheme (pattern 0) h ∧ cost h ≤ price 0
    simpa [price,hard] using Case0.witness
  · change ∃ h, LinearScheme (pattern 1) h ∧ cost h ≤ price 1
    simpa [price,hard] using Case1.witness
  · change ∃ h, LinearScheme (pattern 2) h ∧ cost h ≤ price 2
    simpa [price,hard] using Case2.witness
  · change ∃ h, LinearScheme (pattern 3) h ∧ cost h ≤ price 3
    simpa [price,hard] using Case3.witness
  · change ∃ h, LinearScheme (pattern 4) h ∧ cost h ≤ price 4
    simpa [price,hard] using Case4.witness
  · change ∃ h, LinearScheme (pattern 5) h ∧ cost h ≤ price 5
    simpa [price,hard] using Case5.witness
  · change ∃ h, LinearScheme (pattern 6) h ∧ cost h ≤ price 6
    simpa [price,hard] using Case6.witness
  · change ∃ h, LinearScheme (pattern 7) h ∧ cost h ≤ price 7
    simpa [price,hard] using Case7.witness
  · change ∃ h, LinearScheme (pattern 8) h ∧ cost h ≤ price 8
    simpa [price,hard] using Case8.witness
  · change ∃ h, LinearScheme (pattern 9) h ∧ cost h ≤ price 9
    simpa [price,hard] using Case9.witness
  · change ∃ h, LinearScheme (pattern 10) h ∧ cost h ≤ price 10
    simpa [price,hard] using Case10.witness
  · change ∃ h, LinearScheme (pattern 11) h ∧ cost h ≤ price 11
    simpa [price,hard] using Case11.witness
  · change ∃ h, LinearScheme (pattern 12) h ∧ cost h ≤ price 12
    simpa [price,hard] using Case12.witness
  · change ∃ h, LinearScheme (pattern 13) h ∧ cost h ≤ price 13
    simpa [price,hard] using Case13.witness
  · change ∃ h, LinearScheme (pattern 14) h ∧ cost h ≤ price 14
    simpa [price,hard] using Case14.witness
  · change ∃ h, LinearScheme (pattern 15) h ∧ cost h ≤ price 15
    simpa [price,hard] using Case15.witness
  · change ∃ h, LinearScheme (pattern 16) h ∧ cost h ≤ price 16
    simpa [price,hard] using Case16.witness
  · change ∃ h, LinearScheme (pattern 17) h ∧ cost h ≤ price 17
    simpa [price,hard] using Case17.witness
  · change ∃ h, LinearScheme (pattern 18) h ∧ cost h ≤ price 18
    simpa [price,hard] using Case18.witness
  · change ∃ h, LinearScheme (pattern 19) h ∧ cost h ≤ price 19
    simpa [price,hard] using Case19.witness
  · change ∃ h, LinearScheme (pattern 20) h ∧ cost h ≤ price 20
    simpa [price,hard] using Case20.witness
  · change ∃ h, LinearScheme (pattern 21) h ∧ cost h ≤ price 21
    simpa [price,hard] using Case21.witness
  · change ∃ h, LinearScheme (pattern 22) h ∧ cost h ≤ price 22
    simpa [price,hard] using Case22.witness
  · change ∃ h, LinearScheme (pattern 23) h ∧ cost h ≤ price 23
    simpa [price,hard] using Case23.witness
  · change ∃ h, LinearScheme (pattern 24) h ∧ cost h ≤ price 24
    simpa [price,hard] using Case24.witness
  · change ∃ h, LinearScheme (pattern 25) h ∧ cost h ≤ price 25
    simpa [price,hard] using Case25.witness
  · change ∃ h, LinearScheme (pattern 26) h ∧ cost h ≤ price 26
    simpa [price,hard] using Case26.witness
  · change ∃ h, LinearScheme (pattern 27) h ∧ cost h ≤ price 27
    simpa [price,hard] using Case27.witness

end Sharing.Small
