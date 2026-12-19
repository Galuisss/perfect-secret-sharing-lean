import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! The algebraic obstruction in the Fano and non-Fano contractions. -/
namespace Sharing.Nine

structure NormalizedTernary (S : Type*) where
  origin : S
  value : S → S → S → S
  axisX : ∀ x, value x origin origin = x
  axisY : ∀ y, value origin y origin = y
  axisZ : ∀ z, value origin origin z = z
  throughXY : ∀ x y z, value x y z = value (value x y origin) origin z
  throughYZ : ∀ x y z, value x y z = value x (value origin y z) origin
  throughXZ : ∀ x y z, value x y z = value (value x origin z) y origin
  sectionX : ∀ y z, Function.Surjective (fun x => value x y z)

namespace NormalizedTernary

variable {S : Type*} (T : NormalizedTernary S)

def plus (x y : S) : S := T.value x y T.origin

theorem xz (x z : S) : T.value x T.origin z = T.plus x z := by
  rw [T.throughYZ, T.axisZ]
  rfl

theorem yz (y z : S) : T.value T.origin y z = T.plus y z := by
  rw [T.throughXY, T.axisY, T.xz]

theorem expands (x y z : S) : T.value x y z = T.plus (T.plus x y) z := by
  rw [T.throughXY, T.xz]
  rfl

theorem plus_assoc (x y z : S) : T.plus (T.plus x y) z = T.plus x (T.plus y z) := by
  rw [← T.expands, T.throughYZ, T.yz]
  rfl

theorem plus_comm (x y : S) : T.plus x y = T.plus y x := by
  rw [← T.yz, T.throughXZ, T.axisZ]
  rfl

@[instance_reducible] noncomputable def group : AddCommGroup S := by
  letI : Add S := ⟨T.plus⟩
  letI : Zero S := ⟨T.origin⟩
  letI : Neg S := ⟨fun x => Classical.choose (T.sectionX x T.origin T.origin)⟩
  letI : AddGroup S := AddGroup.ofLeftAxioms T.plus_assoc T.axisY
    (fun x => Classical.choose_spec (T.sectionX x T.origin T.origin))
  exact AddCommGroup.mk T.plus_comm

theorem even_card [Fintype S] [Nontrivial S]
    (hf : ∀ x : S, T.plus x x = T.origin) : Even (Fintype.card S) := by
  let : AddCommGroup S := T.group
  have hz (x : S) : (2 : ℕ) • x = 0 := by
    rw [two_nsmul]
    exact hf x
  obtain ⟨x,hx⟩ := exists_ne (0 : S)
  have hdiv : addOrderOf x ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hz x)
  have hne : addOrderOf x ≠ 1 := mt AddMonoid.addOrderOf_eq_one_iff.mp hx
  have hx₂ : addOrderOf x = 2 := by
    have hpos := Nat.pos_of_dvd_of_pos hdiv (by decide)
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hdiv
    omega
  rw [even_iff_two_dvd, ← hx₂]
  exact addOrderOf_dvd_card

theorem odd_card [Fintype S]
    (hn : Function.Surjective fun x : S => T.plus x x) : Odd (Fintype.card S) := by
  let : AddCommGroup S := T.group
  have hin : Function.Injective (fun x : S => x + x) := Finite.injective_iff_surjective.mpr hn
  by_contra ho
  have he : 2 ∣ Fintype.card S := (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ho))
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card 2 he
  have hd := addOrderOf_nsmul_eq_zero x
  rw [hx,two_nsmul] at hd
  have h0 : x = 0 := hin (by simpa using hd)
  simp [h0] at hx

end NormalizedTernary

theorem fano_nonfano_incompatible {S T : Type*} [Fintype S] [Fintype T] [Nontrivial S]
    (F : NormalizedTernary S) (N : NormalizedTernary T)
    (hF : ∀ x : S, F.plus x x = F.origin)
    (hN : Function.Surjective (fun x : T => N.plus x x))
    (hc : Fintype.card S = Fintype.card T) : False := by
  have he := F.even_card hF
  rw [hc] at he
  exact (Nat.not_even_iff_odd.mpr (N.odd_card hN)) he

end Sharing.Nine
