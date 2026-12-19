import Sharing.Five.LinearBounds
import Sharing.Five.GroupExtra
import Sharing.Five.PMFData

open Finset Sharing

namespace Sharing.Five

/-! Rational interval certificates for all fifteen five-player constructions. -/

namespace Region_g28

def components : List (ℕ × Summary) :=
  [(19156, L1.summary), (76, L4.summary), (3648, L17.summary), (3171, L35.summary), (56, L39.summary), (4166, L41.summary), (26002, D3.summary)]

theorem certified : (mix components).Certified := by
  apply mix_certified
  intro x hx
  simp only [components, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact L1.certified
  · exact L4.certified
  · exact L17.certified
  · exact L35.certified
  · exact L39.certified
  · exact L41.certified
  · exact D3.certified

set_option maxRecDepth 35000 in
set_option maxHeartbeats 800000 in
theorem witness : ∃ h : Profile Players, Slice (auth .g28) h ∧
    (∑ i, (normal .g28 i : ℝ) * h {some i}) < (threshold .g28 : ℝ) :=
  separated_of_summary .g28 (mix components) certified (16072831/500) (3999927/200) (by decide +kernel)
    {{0}, {2, 3}, {1, 4}, {3, 4}} (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Region_g28

namespace Region_g28dual

def components : List (ℕ × Summary) :=
  [(30156, L1.summary), (8459, L2.summary), (5275, L3.summary), (5275, L4.summary), (8459, L9.summary), (6922, L30.summary), (13836, L36.summary), (8459, L39.summary), (23438, D9.summary), (23438, D10.summary)]

theorem certified : (mix components).Certified := by
  apply mix_certified
  intro x hx
  simp only [components, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact L1.certified
  · exact L2.certified
  · exact L3.certified
  · exact L4.certified
  · exact L9.certified
  · exact L30.certified
  · exact L36.certified
  · exact L39.certified
  · exact D9.certified
  · exact D10.certified

set_option maxRecDepth 35000 in
set_option maxHeartbeats 800000 in
theorem witness : ∃ h : Profile Players, Slice (auth .g28dual) h ∧
    (∑ i, (normal .g28dual i : ℝ) * h {some i}) < (threshold .g28dual : ℝ) :=
  separated_of_summary .g28dual (mix components) certified (30568843/1000) (4999973/100) (by decide +kernel)
    {{0, 2, 3}, {1, 2, 3}, {0, 1, 4}, {1, 2, 4}, {0, 3, 4}, {1, 3, 4}, {2, 3, 4}} (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Region_g28dual

namespace Region_g30

def components : List (ℕ × Summary) :=
  [(23457, L1.summary), (11365, L2.summary), (12226, L9.summary), (861, L20.summary), (861, L22.summary), (7404, L23.summary), (49020, N5.summary)]

theorem certified : (mix components).Certified := by
  apply mix_certified
  intro x hx
  simp only [components, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact L1.certified
  · exact L2.certified
  · exact L9.certified
  · exact L20.certified
  · exact L22.certified
  · exact L23.certified
  · exact N5.certified

set_option maxRecDepth 35000 in
set_option maxHeartbeats 800000 in
theorem witness : ∃ h : Profile Players, Slice (auth .g30) h ∧
    (∑ i, (normal .g30 i : ℝ) * h {some i}) < (threshold .g30 : ℝ) :=
  separated_of_summary .g30 (mix components) certified (36544001/1000) (29999793/1000) (by decide +kernel)
    {{0}, {2, 3}, {1, 4}, {2, 4}, {3, 4}} (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Region_g30

namespace Region_g30dual

def components : List (ℕ × Summary) :=
  [(30000, L1.summary), (23113, L3.summary), (8113, L4.summary), (3113, L7.summary), (6887, L12.summary), (8113, L14.summary), (8113, L22.summary), (3774, L23.summary), (11226, L28.summary), (15000, D1.summary)]

theorem certified : (mix components).Certified := by
  apply mix_certified
  intro x hx
  simp only [components, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact L1.certified
  · exact L3.certified
  · exact L4.certified
  · exact L7.certified
  · exact L12.certified
  · exact L14.certified
  · exact L22.certified
  · exact L23.certified
  · exact L28.certified
  · exact D1.certified

set_option maxRecDepth 35000 in
set_option maxHeartbeats 800000 in
theorem witness : ∃ h : Profile Players, Slice (auth .g30dual) h ∧
    (∑ i, (normal .g30dual i : ℝ) * h {some i}) < (threshold .g30dual : ℝ) :=
  separated_of_summary .g30dual (mix components) certified (30000219/1000) (1499989/50) (by decide +kernel)
    {{0, 1}, {1, 2, 3}, {0, 2, 4}, {1, 2, 4}, {0, 3, 4}, {1, 3, 4}, {2, 3, 4}} (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Region_g30dual

namespace Region_g40

def components : List (ℕ × Summary) :=
  [(2579, L2.summary), (8182, L3.summary), (9178, L4.summary), (1171, L6.summary), (7199, L8.summary), (4620, L11.summary), (6600, L13.summary), (628, L15.summary), (2414, L19.summary), (14661, D4.summary)]

theorem certified : (mix components).Certified := by
  apply mix_certified
  intro x hx
  simp only [components, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact L2.certified
  · exact L3.certified
  · exact L4.certified
  · exact L6.certified
  · exact L8.certified
  · exact L11.certified
  · exact L13.certified
  · exact L15.certified
  · exact L19.certified
  · exact D4.certified

set_option maxRecDepth 35000 in
set_option maxHeartbeats 800000 in
theorem witness : ∃ h : Profile Players, Slice (auth .g40) h ∧
    (∑ i, (normal .g40 i : ℝ) * h {some i}) < (threshold .g40 : ℝ) :=
  separated_of_summary .g40 (mix components) certified (24395289/1000) (19999423/1000) (by decide +kernel)
    {{1, 3}, {2, 3}, {0, 4}, {2, 4}, {3, 4}} (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Region_g40

namespace Region_g40dual

def components : List (ℕ × Summary) :=
  [(12734, L1.summary), (7264, L3.summary), (133, L4.summary), (11966, L12.summary), (3781, L20.summary), (2211, L21.summary), (15732, L24.summary), (15107, L46.summary), (16114, L47.summary), (14479, D5.summary)]

theorem certified : (mix components).Certified := by
  apply mix_certified
  intro x hx
  simp only [components, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact L1.certified
  · exact L3.certified
  · exact L4.certified
  · exact L12.certified
  · exact L20.certified
  · exact L21.certified
  · exact L24.certified
  · exact L46.certified
  · exact L47.certified
  · exact D5.certified

set_option maxRecDepth 35000 in
set_option maxHeartbeats 800000 in
theorem witness : ∃ h : Profile Players, Slice (auth .g40dual) h ∧
    (∑ i, (normal .g40dual i : ℝ) * h {some i}) < (threshold .g40dual : ℝ) :=
  separated_of_summary .g40dual (mix components) certified (19230861/1000) (6249906/125) (by decide +kernel)
    {{0, 1}, {1, 2, 3}, {0, 2, 4}, {0, 3, 4}, {1, 3, 4}, {2, 3, 4}} (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Region_g40dual

namespace Region_g53

def components : List (ℕ × Summary) :=
  [(1560, L4.summary), (7274, L6.summary), (2274, L7.summary), (3572, L12.summary), (1720, L15.summary), (1560, L16.summary), (5000, L45.summary), (11166, N4.summary)]

theorem certified : (mix components).Certified := by
  apply mix_certified
  intro x hx
  simp only [components, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact L4.certified
  · exact L6.certified
  · exact L7.certified
  · exact L12.certified
  · exact L15.certified
  · exact L16.certified
  · exact L45.certified
  · exact N4.certified

set_option maxRecDepth 35000 in
set_option maxHeartbeats 800000 in
theorem witness : ∃ h : Profile Players, Slice (auth .g53) h ∧
    (∑ i, (normal .g53 i : ℝ) * h {some i}) < (threshold .g53 : ℝ) :=
  separated_of_summary .g53 (mix components) certified (382307/25) (9999719/1000) (by decide +kernel)
    {{1, 2}, {1, 3}, {2, 3}, {0, 4}, {3, 4}} (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Region_g53

namespace Region_g53dual

def components : List (ℕ × Summary) :=
  [(1092, L4.summary), (8908, L7.summary), (13864, L10.summary), (3864, L14.summary), (2772, L20.summary), (3864, L22.summary), (10000, L28.summary), (13362, D1.summary)]

theorem certified : (mix components).Certified := by
  apply mix_certified
  intro x hx
  simp only [components, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact L4.certified
  · exact L7.certified
  · exact L10.certified
  · exact L14.certified
  · exact L20.certified
  · exact L22.certified
  · exact L28.certified
  · exact D1.certified

set_option maxRecDepth 35000 in
set_option maxHeartbeats 800000 in
theorem witness : ∃ h : Profile Players, Slice (auth .g53dual) h ∧
    (∑ i, (normal .g53dual i : ℝ) * h {some i}) < (threshold .g53dual : ℝ) :=
  separated_of_summary .g53dual (mix components) certified (13864001/1000) (9998999/500) (by decide +kernel)
    {{0, 1}, {1, 2, 3}, {0, 2, 4}, {1, 2, 4}, {0, 3, 4}, {1, 3, 4}} (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Region_g53dual

namespace Region_g75

def components : List (ℕ × Summary) :=
  [(8638, L1.summary), (256, L7.summary), (4700, L9.summary), (5810, L16.summary), (5810, L25.summary), (5858, L40.summary), (5810, L52.summary), (19142, D2.summary)]

theorem certified : (mix components).Certified := by
  apply mix_certified
  intro x hx
  simp only [components, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact L1.certified
  · exact L7.certified
  · exact L9.certified
  · exact L16.certified
  · exact L25.certified
  · exact L40.certified
  · exact L52.certified
  · exact D2.certified

set_option maxRecDepth 35000 in
set_option maxHeartbeats 800000 in
theorem witness : ∃ h : Profile Players, Slice (auth .g75) h ∧
    (∑ i, (normal .g75 i : ℝ) * h {some i}) < (threshold .g75 : ℝ) :=
  separated_of_summary .g75 (mix components) certified (14448001/1000) (4000199/200) (by decide +kernel)
    {{1, 2}, {0, 3}, {0, 4}, {1, 4}, {2, 3, 4}} (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Region_g75

namespace Region_g75dual

def components : List (ℕ × Summary) :=
  [(8882, L3.summary), (400, L6.summary), (1004, L19.summary), (4348, L34.summary), (1422, L43.summary), (9092, L51.summary), (186520, D8.summary)]

theorem certified : (mix components).Certified := by
  apply mix_certified
  intro x hx
  simp only [components, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact L3.certified
  · exact L6.certified
  · exact L19.certified
  · exact L34.certified
  · exact L43.certified
  · exact L51.certified
  · exact D8.certified

set_option maxRecDepth 35000 in
set_option maxHeartbeats 800000 in
theorem witness : ∃ h : Profile Players, Slice (auth .g75dual) h ∧
    (∑ i, (normal .g75dual i : ℝ) * h {some i}) < (threshold .g75dual : ℝ) :=
  separated_of_summary .g75dual (mix components) certified (9886803/1000) (19999549/1000) (by decide +kernel)
    {{0, 2}, {1, 3}, {1, 2, 4}, {0, 3, 4}, {2, 3, 4}} (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Region_g75dual

namespace Region_g76

def components : List (ℕ × Summary) :=
  [(4542, L3.summary), (142, L4.summary), (260, L20.summary), (6742, L26.summary), (3844, L27.summary), (4104, L29.summary), (8717, L33.summary), (1348, L38.summary), (3844, L49.summary), (43970, D7.summary)]

theorem certified : (mix components).Certified := by
  apply mix_certified
  intro x hx
  simp only [components, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact L3.certified
  · exact L4.certified
  · exact L20.certified
  · exact L26.certified
  · exact L27.certified
  · exact L29.certified
  · exact L33.certified
  · exact L38.certified
  · exact L49.certified
  · exact D7.certified

set_option maxRecDepth 35000 in
set_option maxHeartbeats 800000 in
theorem witness : ∃ h : Profile Players, Slice (auth .g76) h ∧
    (∑ i, (normal .g76 i : ℝ) * h {some i}) < (threshold .g76 : ℝ) :=
  separated_of_summary .g76 (mix components) certified (823801/50) (19999277/1000) (by decide +kernel)
    {{1, 2}, {0, 3}, {2, 3}, {0, 4}, {1, 4}, {2, 4}, {3, 4}} (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Region_g76

namespace Region_g76dual

def components : List (ℕ × Summary) :=
  [(3267, L1.summary), (2451, L3.summary), (7154, L18.summary), (5668, L19.summary), (965, L22.summary), (554, L27.summary), (7112, L31.summary), (4703, L34.summary), (5734, L43.summary), (8044, D6.summary)]

theorem certified : (mix components).Certified := by
  apply mix_certified
  intro x hx
  simp only [components, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact L1.certified
  · exact L3.certified
  · exact L18.certified
  · exact L19.certified
  · exact L22.certified
  · exact L27.certified
  · exact L31.certified
  · exact L34.certified
  · exact L43.certified
  · exact D6.certified

set_option maxRecDepth 35000 in
set_option maxHeartbeats 800000 in
theorem witness : ∃ h : Profile Players, Slice (auth .g76dual) h ∧
    (∑ i, (normal .g76dual i : ℝ) * h {some i}) < (threshold .g76dual : ℝ) :=
  separated_of_summary .g76dual (mix components) certified (3807819/250) (19998913/1000) (by decide +kernel)
    {{0, 1}, {0, 2}, {1, 3}, {1, 2, 4}, {0, 3, 4}, {2, 3, 4}} (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Region_g76dual

namespace Region_g82

def components : List (ℕ × Summary) :=
  [(3691, L7.summary), (3691, L32.summary), (10000, L44.summary), (10000, L53.summary), (16309, N2.summary)]

theorem certified : (mix components).Certified := by
  apply mix_certified
  intro x hx
  simp only [components, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact L7.certified
  · exact L32.certified
  · exact L44.certified
  · exact L53.certified
  · exact N2.certified

set_option maxRecDepth 35000 in
set_option maxHeartbeats 800000 in
theorem witness : ∃ h : Profile Players, Slice (auth .g82) h ∧
    (∑ i, (normal .g82 i : ℝ) * h {some i}) < (threshold .g82 : ℝ) :=
  separated_of_summary .g82 (mix components) certified (10000183/1000) (19999999/1000) (by decide +kernel)
    {{1, 2}, {0, 3}, {1, 3}, {0, 4}, {1, 4}, {2, 3, 4}} (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Region_g82

namespace Region_g82dual

def components : List (ℕ × Summary) :=
  [(4526, L1.summary), (4526, L8.summary), (7738, L48.summary), (4526, L50.summary), (7738, L53.summary), (20000, N1.summary)]

theorem certified : (mix components).Certified := by
  apply mix_certified
  intro x hx
  simp only [components, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact L1.certified
  · exact L8.certified
  · exact L48.certified
  · exact L50.certified
  · exact L53.certified
  · exact N1.certified

set_option maxRecDepth 35000 in
set_option maxHeartbeats 800000 in
theorem witness : ∃ h : Profile Players, Slice (auth .g82dual) h ∧
    (∑ i, (normal .g82dual i : ℝ) * h {some i}) < (threshold .g82dual : ℝ) :=
  separated_of_summary .g82dual (mix components) certified (12264001/1000) (20000111/1000) (by decide +kernel)
    {{0, 2}, {1, 2}, {0, 3}, {0, 4}, {1, 3, 4}, {2, 3, 4}} (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Region_g82dual

namespace Region_g88

def components : List (ℕ × Summary) :=
  [(20000, L1.summary), (7382, L7.summary), (7382, L32.summary), (32618, N2.summary)]

theorem certified : (mix components).Certified := by
  apply mix_certified
  intro x hx
  simp only [components, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact L1.certified
  · exact L7.certified
  · exact L32.certified
  · exact N2.certified

set_option maxRecDepth 35000 in
set_option maxHeartbeats 800000 in
theorem witness : ∃ h : Profile Players, Slice (auth .g88) h ∧
    (∑ i, (normal .g88 i : ℝ) * h {some i}) < (threshold .g88 : ℝ) :=
  separated_of_summary .g88 (mix components) certified (10000183/500) (19999633/1000) (by decide +kernel)
    {{0, 3}, {1, 3}, {0, 4}, {1, 2, 4}, {2, 3, 4}} (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Region_g88

theorem all_fifteen_witnesses (t : Target) : ∃ h : Profile Players, Slice (auth t) h ∧
    (∑ i, (normal t i : ℝ) * h {some i}) < (threshold t : ℝ) := by
  cases t with
  | g28 => exact Region_g28.witness
  | g28dual => exact Region_g28dual.witness
  | g30 => exact Region_g30.witness
  | g30dual => exact Region_g30dual.witness
  | g40 => exact Region_g40.witness
  | g40dual => exact Region_g40dual.witness
  | g53 => exact Region_g53.witness
  | g53dual => exact Region_g53dual.witness
  | g75 => exact Region_g75.witness
  | g75dual => exact Region_g75dual.witness
  | g76 => exact Region_g76.witness
  | g76dual => exact Region_g76dual.witness
  | g82 => exact Region_g82.witness
  | g82dual => exact Region_g82dual.witness
  | g88 => exact Region_g88.witness

end Sharing.Five
