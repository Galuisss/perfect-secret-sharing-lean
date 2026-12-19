import Sharing.Five.Facet

/-! Multipliers from Zenodo 21871835. Every row is interpreted by Facet.cert. -/
open Sharing.Nine
namespace Sharing.Five.Facet

def commonForms (a b : ℕ) : ℕ → Form
  | 0 => [(64 ||| a,1),(a,-1)]
  | 1 => [(64 ||| b,1),(b,-1)]
  | _ => [(64,1),(a,-1),(b,-1),(a ||| b,1)]

def akForms : ℕ → Form
  | 0 => [(88,1),(24,-1)]
  | 1 => [(72,1),(64,-1),(40,-1),(32,1)]
  | 2 => [(80,1),(64,-1),(48,-1),(32,1)]
  | _ => [(88,1),(64,-1),(56,-1),(32,1)]

def pair : Target → ℕ × ℕ
  | .g28 => (3, 4)
  | .g28dual => (3, 12)
  | .g30 => (8, 32)
  | .g30dual => (7, 32)
  | .g40 => (8, 48)
  | .g40dual => (7, 8)
  | .g53 => (4, 8)
  | .g53dual => (5, 10)
  | .g75 => (4, 8)
  | .g75dual => (2, 5)
  | .g76 => (6, 32)
  | .g76dual => (3, 24)
  | .g82 => (4, 8)
  | .g82dual => (3, 4)
  | .g88 => (4, 8)

def linearRows : Target → List (Row × ℤ)
  | .g28 => [
    (.mono 125, 4), (.mono 123, 1), (.mono 119, 1), (.mono 63, 7),
    (.sub 125 126, 4), (.sub 99 102, 2), (.sub 119 126, 1), (.sub 73 88, 1),
    (.sub 111 126, 2), (.sub 81 112, 2), (.sub 13 76, 1), (.sub 21 84, 1),
    (.sub 2 4, 1), (.sub 75 77, 1), (.sub 83 85, 2), (.sub 98 100, 2),
    (.sub 115 117, 1), (.sub 2 8, 1), (.sub 119 125, 4), (.sub 2 16, 2),
    (.sub 103 117, 2), (.sub 2 32, 2), (.sub 87 117, 1), (.sub 91 121, 1),
    (.sub 47 109, 2), (.sub 62 124, 4), (.sub 68 72, 1), (.sub 119 123, 1),
    (.sub 68 80, 1), (.sub 95 123, 1), (.sub 61 121, 4), (.sub 79 87, 1),
    (.sub 24 48, 1), (.sub 11 67, 1), (.sub 24 80, 1), (.sub 45 101, 2),
    (.sub 57 113, 3), (.sub 62 118, 1), (.sub 19 67, 2), (.sub 23 71, 1),
    (.sub 48 96, 2), (.sub 62 110, 2), (.sub 35 67, 2), (.sub 36 68, 2),
    (.sub 55 87, 1), (.sub 57 89, 2), (.port 2, -2), (.port 6, -1),
    (.port 10, -1), (.port 12, -1), (.port 18, -2), (.port 20, -1),
    (.port 24, -2), (.port 34, -2), (.port 36, -2), (.port 46, -2),
    (.port 48, -3), (.port 54, -1), (.port 56, -1), (.port 60, -4),
    (.port 62, 7), (.aux 0, -5), (.aux 1, -4), (.aux 2, 2)]
  | .g28dual => [
    (.mono 125, 4), (.mono 123, 1), (.mono 119, 1), (.mono 63, 9),
    (.sub 125 126, 2), (.sub 107 110, 2), (.sub 123 126, 1), (.sub 67 74, 1),
    (.sub 87 94, 1), (.sub 119 126, 1), (.sub 75 90, 1), (.sub 99 114, 1),
    (.sub 111 126, 4), (.sub 67 98, 1), (.sub 95 126, 2), (.sub 15 78, 2),
    (.sub 63 126, 2), (.sub 2 4, 2), (.sub 74 76, 2), (.sub 106 108, 2),
    (.sub 123 125, 1), (.sub 2 8, 1), (.sub 34 40, 2), (.sub 55 61, 1),
    (.sub 66 72, 2), (.sub 86 92, 1), (.sub 2 16, 1), (.sub 6 20, 1),
    (.sub 111 125, 2), (.sub 2 32, 2), (.sub 31 61, 2), (.sub 26 88, 1),
    (.sub 47 109, 2), (.sub 50 112, 1), (.sub 62 124, 4), (.sub 6 10, 1),
    (.sub 116 120, 1), (.sub 6 18, 1), (.sub 92 120, 1), (.sub 7 67, 1),
    (.sub 31 91, 1), (.sub 61 121, 1), (.sub 62 122, 1), (.sub 15 23, 1),
    (.sub 24 48, 1), (.sub 11 67, 2), (.sub 59 115, 1), (.sub 62 118, 1),
    (.sub 23 71, 1), (.sub 28 76, 2), (.sub 56 104, 2), (.sub 62 110, 4),
    (.sub 43 75, 2), (.sub 44 76, 2), (.sub 47 79, 2), (.sub 52 84, 1),
    (.sub 62 94, 2), (.port 6, -1), (.port 14, -3), (.port 22, -2),
    (.port 26, -1), (.port 28, -2), (.port 30, -2), (.port 42, -2),
    (.port 44, -2), (.port 46, -4), (.port 50, -1), (.port 52, -1),
    (.port 54, -1), (.port 56, -1), (.port 58, -1), (.port 60, -4),
    (.port 62, 10), (.aux 0, -5), (.aux 1, -6), (.aux 2, 2)]
  | .g30 => [
    (.mono 125, 1), (.mono 123, 1), (.mono 119, 1), (.mono 63, 3),
    (.sub 117 118, 2), (.sub 125 126, 1), (.sub 123 126, 2), (.sub 119 126, 1),
    (.sub 69 100, 1), (.sub 13 76, 1), (.sub 21 84, 1), (.sub 57 120, 1),
    (.sub 43 45, 1), (.sub 51 53, 1), (.sub 2 8, 1), (.sub 119 125, 1),
    (.sub 46 60, 1), (.sub 2 32, 1), (.sub 27 89, 1), (.sub 54 116, 2),
    (.sub 62 124, 1), (.sub 68 72, 1), (.sub 119 123, 1), (.sub 68 80, 1),
    (.sub 93 121, 1), (.sub 4 64, 1), (.sub 36 96, 1), (.sub 62 122, 2),
    (.sub 77 85, 1), (.sub 11 35, 1), (.sub 88 112, 1), (.sub 59 115, 1),
    (.sub 62 118, 1), (.sub 24 72, 1), (.sub 48 96, 1), (.sub 53 101, 1),
    (.sub 59 91, 1), (.port 2, -1), (.port 10, -1), (.port 12, -1),
    (.port 20, -1), (.port 24, -1), (.port 34, -1), (.port 36, -1),
    (.port 40, -1), (.port 44, -1), (.port 46, 1), (.port 48, -1),
    (.port 52, -2), (.port 54, 1), (.port 56, -1), (.port 58, -2),
    (.port 62, 3), (.aux 0, -2), (.aux 1, -2), (.aux 2, 1)]
  | .g30dual => [
    (.mono 125, 1), (.mono 123, 1), (.mono 111, 1), (.mono 63, 3),
    (.sub 125 126, 1), (.sub 119 126, 1), (.sub 111 126, 2), (.sub 75 106, 1),
    (.sub 83 114, 1), (.sub 95 126, 1), (.sub 27 90, 1), (.sub 10 12, 1),
    (.sub 18 20, 1), (.sub 2 8, 1), (.sub 2 16, 1), (.sub 47 61, 1),
    (.sub 31 61, 1), (.sub 66 96, 1), (.sub 50 112, 1), (.sub 62 124, 1),
    (.sub 119 123, 1), (.sub 4 16, 1), (.sub 79 91, 1), (.sub 6 34, 1),
    (.sub 87 115, 1), (.sub 47 107, 1), (.sub 55 115, 1), (.sub 74 82, 1),
    (.sub 15 71, 1), (.sub 42 98, 1), (.sub 62 118, 1), (.sub 28 44, 1),
    (.sub 23 71, 1), (.sub 48 96, 1), (.sub 62 110, 2), (.sub 62 94, 1),
    (.port 6, -1), (.port 14, -1), (.port 22, -1), (.port 26, -1),
    (.port 28, -1), (.port 30, -1), (.port 38, -1), (.port 42, -1),
    (.port 44, -1), (.port 46, -2), (.port 50, -1), (.port 54, -1),
    (.port 60, -2), (.port 62, 5), (.aux 0, -2), (.aux 1, -2),
    (.aux 2, 1)]
  | .g40 => [
    (.mono 125, 1), (.mono 123, 3), (.mono 119, 1), (.mono 63, 6),
    (.sub 125 126, 1), (.sub 123 126, 2), (.sub 119 126, 1), (.sub 69 84, 1),
    (.sub 111 126, 2), (.sub 67 98, 1), (.sub 95 126, 1), (.sub 11 74, 1),
    (.sub 13 76, 1), (.sub 33 96, 1), (.sub 63 126, 3), (.sub 2 4, 1),
    (.sub 27 29, 1), (.sub 122 124, 2), (.sub 66 72, 1), (.sub 118 124, 1),
    (.sub 2 16, 1), (.sub 30 60, 1), (.sub 23 85, 1), (.sub 34 96, 1),
    (.sub 47 109, 1), (.sub 62 124, 4), (.sub 4 8, 1), (.sub 53 57, 1),
    (.sub 68 72, 1), (.sub 87 91, 1), (.sub 7 19, 1), (.sub 45 57, 2),
    (.sub 4 32, 2), (.sub 95 123, 1), (.sub 20 80, 1), (.sub 31 91, 1),
    (.sub 37 97, 1), (.sub 39 99, 1), (.sub 60 120, 5), (.sub 75 83, 1),
    (.sub 104 112, 2), (.sub 13 37, 1), (.sub 77 101, 1), (.sub 88 112, 1),
    (.sub 47 103, 1), (.sub 60 116, 1), (.sub 24 72, 1), (.sub 62 110, 2),
    (.sub 40 72, 2), (.sub 62 94, 1), (.port 2, -1), (.port 4, -1),
    (.port 6, -1), (.port 10, -1), (.port 12, -2), (.port 18, -1),
    (.port 20, -1), (.port 24, -1), (.port 28, -1), (.port 34, -1),
    (.port 36, -2), (.port 40, -2), (.port 46, -2), (.port 48, -1),
    (.port 52, -1), (.port 56, -3), (.port 60, 3), (.port 62, 3),
    (.aux 0, -5), (.aux 1, -3), (.aux 2, 2)]
  | .g40dual => [
    (.mono 125, 1), (.mono 123, 2), (.mono 95, 1), (.mono 63, 6),
    (.sub 123 126, 1), (.sub 65 72, 1), (.sub 103 110, 1), (.sub 119 126, 2),
    (.sub 101 116, 1), (.sub 111 126, 2), (.sub 83 114, 1), (.sub 95 126, 2),
    (.sub 1 64, 1), (.sub 45 108, 1), (.sub 63 126, 1), (.sub 2 4, 2),
    (.sub 123 125, 1), (.sub 82 88, 1), (.sub 103 109, 1), (.sub 6 20, 1),
    (.sub 6 36, 1), (.sub 31 61, 1), (.sub 11 73, 1), (.sub 42 104, 1),
    (.sub 55 117, 1), (.sub 59 121, 1), (.sub 68 72, 1), (.sub 87 91, 1),
    (.sub 102 106, 1), (.sub 4 16, 1), (.sub 111 123, 1), (.sub 4 32, 1),
    (.sub 6 34, 1), (.sub 28 56, 1), (.sub 20 80, 1), (.sub 30 90, 1),
    (.sub 47 107, 1), (.sub 55 115, 1), (.sub 62 122, 1), (.sub 76 100, 1),
    (.sub 62 118, 2), (.sub 30 46, 1), (.sub 23 71, 1), (.sub 24 72, 1),
    (.sub 27 75, 1), (.sub 50 98, 1), (.sub 62 110, 2), (.sub 39 71, 2),
    (.sub 40 72, 1), (.sub 52 84, 1), (.sub 62 94, 3), (.port 6, -1),
    (.port 8, -1), (.port 14, -1), (.port 22, -1), (.port 26, -1),
    (.port 28, -1), (.port 30, -1), (.port 38, -2), (.port 42, -1),
    (.port 44, -1), (.port 46, -1), (.port 50, -1), (.port 52, -1),
    (.port 54, -2), (.port 56, -1), (.port 58, -1), (.port 60, -1),
    (.port 62, 6), (.aux 0, -3), (.aux 1, -4), (.aux 2, 1)]
  | .g53 => [
    (.mono 125, 1), (.mono 119, 1), (.mono 95, 1), (.mono 63, 3),
    (.sub 125 126, 2), (.sub 119 126, 1), (.sub 97 112, 1), (.sub 37 100, 1),
    (.sub 41 104, 1), (.sub 63 126, 1), (.sub 27 29, 1), (.sub 2 8, 1),
    (.sub 87 93, 1), (.sub 2 16, 1), (.sub 15 45, 1), (.sub 30 60, 1),
    (.sub 55 117, 1), (.sub 62 124, 3), (.sub 84 88, 1), (.sub 101 105, 1),
    (.sub 68 96, 1), (.sub 53 113, 1), (.sub 11 19, 1), (.sub 8 32, 1),
    (.sub 95 119, 1), (.sub 29 85, 1), (.sub 62 118, 1), (.sub 95 111, 1),
    (.sub 20 68, 1), (.sub 24 72, 1), (.sub 61 109, 1), (.sub 40 72, 1),
    (.sub 47 79, 1), (.sub 48 80, 1), (.sub 60 92, 1), (.port 2, -1),
    (.port 10, -1), (.port 12, -1), (.port 18, -1), (.port 20, -1),
    (.port 24, -1), (.port 28, -2), (.port 30, 1), (.port 36, -1),
    (.port 40, -1), (.port 48, -1), (.port 54, -1), (.port 60, -1),
    (.port 62, 2), (.aux 0, -2), (.aux 1, -2), (.aux 2, 1)]
  | .g53dual => [
    (.mono 125, 1), (.mono 123, 1), (.mono 111, 1), (.mono 63, 3),
    (.sub 69 70, 1), (.sub 123 126, 1), (.sub 99 106, 1), (.sub 119 126, 1),
    (.sub 83 114, 1), (.sub 95 126, 1), (.sub 27 90, 1), (.sub 2 4, 1),
    (.sub 34 36, 1), (.sub 66 68, 1), (.sub 6 12, 1), (.sub 2 16, 1),
    (.sub 111 125, 1), (.sub 95 125, 1), (.sub 31 93, 1), (.sub 39 101, 1),
    (.sub 87 91, 1), (.sub 103 107, 1), (.sub 6 18, 1), (.sub 111 123, 1),
    (.sub 4 32, 1), (.sub 55 115, 1), (.sub 62 122, 1), (.sub 74 82, 1),
    (.sub 62 118, 1), (.sub 28 44, 1), (.sub 23 71, 1), (.sub 50 98, 1),
    (.sub 59 107, 1), (.sub 61 109, 1), (.sub 37 69, 1), (.sub 42 74, 1),
    (.sub 62 94, 1), (.port 6, -1), (.port 14, -1), (.port 22, -1),
    (.port 26, -1), (.port 28, -1), (.port 30, -1), (.port 38, -1),
    (.port 42, -1), (.port 44, -1), (.port 50, -1), (.port 54, -1),
    (.port 58, -1), (.port 60, -1), (.port 62, 3), (.aux 0, -2),
    (.aux 1, -2), (.aux 2, 1)]
  | .g75 => [
    (.mono 125, 2), (.mono 111, 1), (.mono 63, 3), (.sub 125 126, 1),
    (.sub 65 68, 1), (.sub 123 126, 1), (.sub 113 120, 1), (.sub 111 126, 1),
    (.sub 9 72, 1), (.sub 33 96, 1), (.sub 63 126, 1), (.sub 2 4, 1),
    (.sub 115 117, 1), (.sub 2 8, 1), (.sub 103 109, 1), (.sub 34 48, 1),
    (.sub 79 93, 1), (.sub 110 124, 1), (.sub 67 97, 1), (.sub 95 125, 1),
    (.sub 7 69, 1), (.sub 11 73, 1), (.sub 46 108, 1), (.sub 59 121, 1),
    (.sub 62 124, 1), (.sub 71 75, 1), (.sub 100 112, 1), (.sub 62 122, 1),
    (.sub 111 119, 1), (.sub 60 116, 1), (.sub 16 32, 1), (.sub 51 99, 1),
    (.sub 53 101, 1), (.sub 56 104, 1), (.sub 62 110, 1), (.sub 36 68, 1),
    (.sub 40 72, 1), (.sub 45 77, 1), (.port 4, -1), (.port 6, -1),
    (.port 10, -1), (.port 12, -1), (.port 32, 1), (.port 34, -1),
    (.port 36, -1), (.port 44, -1), (.port 50, -1), (.port 52, -1),
    (.port 56, -1), (.port 58, -1), (.port 62, 2), (.aux 0, -2),
    (.aux 1, -2), (.aux 2, 1)]
  | .g75dual => [
    (.mono 123, 2), (.mono 111, 1), (.mono 63, 3), (.sub 113 114, 1),
    (.sub 125 126, 1), (.sub 123 126, 2), (.sub 69 76, 1), (.sub 119 126, 1),
    (.sub 111 126, 1), (.sub 89 120, 1), (.sub 27 90, 1), (.sub 2 4, 1),
    (.sub 59 61, 1), (.sub 91 93, 1), (.sub 74 88, 1), (.sub 62 124, 1),
    (.sub 68 72, 1), (.sub 117 121, 1), (.sub 4 16, 2), (.sub 15 27, 1),
    (.sub 20 48, 1), (.sub 94 122, 1), (.sub 30 90, 1), (.sub 55 115, 1),
    (.sub 62 122, 1), (.sub 12 20, 1), (.sub 10 66, 1), (.sub 56 112, 1),
    (.sub 62 118, 1), (.sub 95 111, 1), (.sub 21 69, 1), (.sub 29 77, 1),
    (.sub 50 98, 1), (.sub 62 110, 1), (.sub 34 66, 1), (.sub 47 79, 1),
    (.sub 53 85, 1), (.port 6, -1), (.port 10, -1), (.port 12, -1),
    (.port 26, -2), (.port 28, -1), (.port 30, 1), (.port 46, -1),
    (.port 50, -1), (.port 52, -1), (.port 54, -1), (.port 56, -1),
    (.port 58, -1), (.port 60, -1), (.port 62, 4), (.aux 0, -2),
    (.aux 1, -2), (.aux 2, 1)]
  | .g76 => [
    (.mono 125, 1), (.mono 123, 2), (.mono 119, 1), (.mono 63, 4),
    (.sub 125 126, 1), (.sub 123 126, 4), (.sub 119 126, 2), (.sub 111 126, 1),
    (.sub 65 96, 1), (.sub 7 70, 1), (.sub 17 80, 1), (.sub 51 114, 1),
    (.sub 57 120, 1), (.sub 2 4, 2), (.sub 122 124, 1), (.sub 2 8, 1),
    (.sub 115 121, 1), (.sub 71 85, 1), (.sub 15 45, 1), (.sub 82 112, 1),
    (.sub 34 96, 1), (.sub 39 101, 1), (.sub 59 121, 1), (.sub 7 11, 1),
    (.sub 118 122, 2), (.sub 4 16, 1), (.sub 39 51, 1), (.sub 23 51, 1),
    (.sub 69 97, 1), (.sub 70 98, 1), (.sub 21 81, 1), (.sub 62 122, 3),
    (.sub 46 54, 1), (.sub 12 36, 1), (.sub 47 103, 1), (.sub 57 113, 1),
    (.sub 58 114, 2), (.sub 62 118, 1), (.sub 18 66, 1), (.sub 48 96, 1),
    (.sub 54 102, 1), (.sub 62 110, 1), (.sub 55 87, 1), (.port 2, -1),
    (.port 6, -2), (.port 10, -1), (.port 12, -1), (.port 18, -1),
    (.port 20, -1), (.port 34, -1), (.port 36, -1), (.port 38, -1),
    (.port 44, -1), (.port 48, -1), (.port 50, -3), (.port 54, 1),
    (.port 56, -1), (.port 58, -1), (.port 62, 4), (.aux 0, -2),
    (.aux 1, -3), (.aux 2, 1)]
  | .g76dual => [
    (.mono 125, 1), (.mono 123, 2), (.mono 111, 1), (.mono 63, 4),
    (.sub 117 118, 1), (.sub 123 126, 2), (.sub 119 126, 2), (.sub 99 114, 1),
    (.sub 111 126, 1), (.sub 67 98, 1), (.sub 95 126, 1), (.sub 29 92, 1),
    (.sub 63 126, 1), (.sub 2 4, 1), (.sub 59 61, 2), (.sub 82 88, 1),
    (.sub 87 93, 1), (.sub 6 20, 1), (.sub 66 80, 1), (.sub 111 125, 1),
    (.sub 10 40, 1), (.sub 47 109, 1), (.sub 50 112, 1), (.sub 62 124, 1),
    (.sub 4 8, 1), (.sub 116 120, 1), (.sub 4 16, 1), (.sub 36 48, 1),
    (.sub 44 56, 1), (.sub 4 32, 1), (.sub 94 122, 1), (.sub 7 67, 1),
    (.sub 28 88, 1), (.sub 30 90, 2), (.sub 55 115, 1), (.sub 62 122, 1),
    (.sub 12 20, 1), (.sub 62 118, 1), (.sub 27 43, 1), (.sub 23 71, 1),
    (.sub 62 110, 1), (.sub 53 85, 1), (.sub 56 88, 1), (.sub 62 94, 2),
    (.port 10, -1), (.port 20, -1), (.port 22, -1), (.port 26, -2),
    (.port 28, -1), (.port 42, -1), (.port 44, -1), (.port 46, -1),
    (.port 50, -1), (.port 52, -1), (.port 54, -1), (.port 56, -2),
    (.port 58, -1), (.port 60, -2), (.port 62, 5), (.aux 0, -2),
    (.aux 1, -3), (.aux 2, 1)]
  | .g82 => [
    (.mono 125, 2), (.mono 95, 1), (.mono 63, 3), (.sub 125 126, 1),
    (.sub 115 118, 1), (.sub 65 72, 1), (.sub 119 126, 1), (.sub 67 82, 1),
    (.sub 95 126, 2), (.sub 1 64, 1), (.sub 7 70, 1), (.sub 63 126, 1),
    (.sub 59 61, 1), (.sub 66 68, 1), (.sub 2 8, 1), (.sub 114 120, 1),
    (.sub 2 16, 1), (.sub 15 29, 1), (.sub 2 32, 1), (.sub 23 53, 1),
    (.sub 95 125, 1), (.sub 11 73, 1), (.sub 18 80, 1), (.sub 31 93, 1),
    (.sub 54 116, 1), (.sub 62 124, 1), (.sub 71 75, 1), (.sub 84 112, 1),
    (.sub 62 122, 1), (.sub 94 118, 1), (.sub 30 86, 1), (.sub 18 34, 1),
    (.sub 20 68, 1), (.sub 24 72, 1), (.sub 31 79, 1), (.sub 51 83, 1),
    (.sub 56 88, 1), (.sub 62 94, 2), (.port 6, -1), (.port 8, -1),
    (.port 10, -1), (.port 12, -1), (.port 18, -1), (.port 20, -1),
    (.port 22, -1), (.port 30, -1), (.port 50, -1), (.port 52, -1),
    (.port 54, 1), (.port 56, -1), (.port 58, -1), (.port 60, -1),
    (.port 62, 3), (.aux 0, -2), (.aux 1, -2), (.aux 2, 1)]
  | .g82dual => [
    (.mono 125, 2), (.mono 95, 1), (.mono 63, 3), (.sub 125 126, 1),
    (.sub 107 110, 1), (.sub 113 116, 1), (.sub 65 72, 1), (.sub 119 126, 1),
    (.sub 111 126, 1), (.sub 59 122, 1), (.sub 2 4, 1), (.sub 115 117, 1),
    (.sub 123 125, 1), (.sub 67 73, 1), (.sub 119 125, 1), (.sub 34 48, 1),
    (.sub 106 120, 1), (.sub 2 32, 2), (.sub 95 125, 1), (.sub 46 108, 1),
    (.sub 55 117, 1), (.sub 62 124, 1), (.sub 76 104, 1), (.sub 61 121, 1),
    (.sub 10 34, 1), (.sub 12 68, 1), (.sub 56 112, 1), (.sub 62 118, 1),
    (.sub 29 45, 1), (.sub 19 67, 1), (.sub 20 68, 1), (.sub 62 110, 1),
    (.sub 43 75, 1), (.sub 51 83, 1), (.sub 52 84, 1), (.sub 61 93, 1),
    (.port 6, -1), (.port 10, -1), (.port 12, -1), (.port 42, -1),
    (.port 44, -1), (.port 50, -1), (.port 52, -1), (.port 54, -1),
    (.port 56, -1), (.port 58, -1), (.port 60, -1), (.port 62, 3),
    (.aux 0, -2), (.aux 1, -2), (.aux 2, 1)]
  | .g88 => [
    (.mono 126, 1), (.mono 125, 2), (.mono 95, 1), (.mono 63, 3),
    (.sub 125 126, 1), (.sub 65 68, 1), (.sub 123 126, 1), (.sub 113 120, 1),
    (.sub 119 126, 2), (.sub 95 126, 2), (.sub 11 74, 1), (.sub 17 80, 1),
    (.sub 23 86, 1), (.sub 53 116, 1), (.sub 2 4, 1), (.sub 115 117, 1),
    (.sub 66 72, 1), (.sub 118 124, 1), (.sub 67 81, 1), (.sub 79 93, 1),
    (.sub 2 32, 1), (.sub 87 117, 1), (.sub 95 125, 1), (.sub 2 64, 1),
    (.sub 7 69, 1), (.sub 15 77, 1), (.sub 54 116, 1), (.sub 59 121, 1),
    (.sub 71 75, 1), (.sub 84 112, 1), (.sub 62 122, 1), (.sub 94 118, 1),
    (.sub 62 118, 1), (.sub 18 34, 1), (.sub 20 68, 1), (.sub 24 72, 1),
    (.sub 31 79, 1), (.sub 51 83, 1), (.sub 53 85, 1), (.sub 56 88, 1),
    (.sub 62 94, 1), (.port 4, -1), (.port 6, -1), (.port 10, -1),
    (.port 12, -1), (.port 16, 1), (.port 18, -1), (.port 20, -1),
    (.port 22, -1), (.port 30, -1), (.port 50, -1), (.port 52, -2),
    (.port 56, -1), (.port 58, -1), (.port 62, 3), (.aux 0, -2),
    (.aux 1, -2), (.aux 2, 1)]

def lowerRows : List (Row × ℤ) := [
    (.mono 125, 2), (.mono 123, 3), (.mono 119, 3), (.mono 111, 1),
    (.mono 63, 3), (.sub 109 110, 2), (.sub 123 126, 3), (.sub 119 126, 3),
    (.sub 69 100, 1), (.sub 13 76, 1), (.sub 17 80, 1), (.sub 61 124, 1),
    (.sub 43 45, 2), (.sub 107 109, 1), (.sub 123 125, 2), (.sub 2 8, 2),
    (.sub 115 121, 3), (.sub 111 125, 3), (.sub 2 32, 2), (.sub 46 108, 2),
    (.sub 51 113, 3), (.sub 4 8, 2), (.sub 68 72, 1), (.sub 118 122, 3),
    (.sub 4 16, 3), (.sub 111 123, 1), (.sub 29 57, 2), (.sub 93 121, 1),
    (.sub 21 81, 1), (.sub 36 96, 1), (.sub 54 114, 3), (.sub 60 120, 1),
    (.sub 13 21, 2), (.sub 77 85, 1), (.sub 104 112, 1), (.sub 11 35, 2),
    (.sub 45 101, 1), (.sub 62 118, 3), (.sub 57 105, 1), (.sub 61 109, 1),
    (.sub 40 72, 1), (.sub 48 80, 1), (.sub 57 89, 1), (.port 2, -2),
    (.port 4, -2), (.port 10, -2), (.port 12, -3), (.port 20, -3),
    (.port 24, -3), (.port 34, -2), (.port 36, -1), (.port 40, -3),
    (.port 44, -2), (.port 46, 2), (.port 48, -3), (.port 50, -3),
    (.port 56, -4), (.port 62, 3), (.aux 0, -3), (.aux 1, -2),
    (.aux 2, -2), (.aux 3, 3)]

def targetForm (t : Target) : Form :=
  [(1, -(threshold t : ℤ)), (2, normal t 0), (4, normal t 1), (8, normal t 2),
    (16, normal t 3), (32, normal t 4)]

def lowerForm : Form := [(1,-14),(2,2),(4,3),(8,3),(16,1)]

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem lower_check :
    lowerRows.all (fun r ↦ r.1.valid r.2) = true ∧
    Form.normalize (lowerRows.flatMap (scaled .g30 akForms)) = lowerForm := by
  decide

def linearCheck (t : Target) : Prop :=
  (linearRows t).all (fun r ↦ r.1.valid r.2) = true ∧
    Form.normalize ((linearRows t).flatMap (scaled t (commonForms (pair t).1 (pair t).2))) =
      Form.normalize (targetForm t)

instance (t : Target) : Decidable (linearCheck t) := by unfold linearCheck; infer_instance

private theorem check_g28 : linearCheck .g28 := by decide
private theorem check_g28dual : linearCheck .g28dual := by decide
private theorem check_g30 : linearCheck .g30 := by decide
private theorem check_g30dual : linearCheck .g30dual := by decide
private theorem check_g40 : linearCheck .g40 := by decide
private theorem check_g40dual : linearCheck .g40dual := by decide
private theorem check_g53 : linearCheck .g53 := by decide
private theorem check_g53dual : linearCheck .g53dual := by decide
private theorem check_g75 : linearCheck .g75 := by decide
private theorem check_g75dual : linearCheck .g75dual := by decide
private theorem check_g76 : linearCheck .g76 := by decide
private theorem check_g76dual : linearCheck .g76dual := by decide
private theorem check_g82 : linearCheck .g82 := by decide
private theorem check_g82dual : linearCheck .g82dual := by decide
private theorem check_g88 : linearCheck .g88 := by decide

theorem linear_check : ∀ t : Target, linearCheck t
  | .g28 => check_g28
  | .g28dual => check_g28dual
  | .g30 => check_g30
  | .g30dual => check_g30dual
  | .g40 => check_g40
  | .g40dual => check_g40dual
  | .g53 => check_g53
  | .g53dual => check_g53dual
  | .g75 => check_g75
  | .g75dual => check_g75dual
  | .g76 => check_g76
  | .g76dual => check_g76dual
  | .g82 => check_g82
  | .g82dual => check_g82dual
  | .g88 => check_g88

end Sharing.Five.Facet
