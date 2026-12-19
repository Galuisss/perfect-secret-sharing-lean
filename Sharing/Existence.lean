import Sharing.Spec
import Mathlib.Algebra.Group.Fin.Basic

/-! A finite perfect scheme for every finite access structure. -/
open Finset CsirmazAudit

namespace Sharing

noncomputable section

private theorem balanced_joint {Ω Y : Type} [Fintype Ω] [DecidableEq Y]
    (p : Ω → ℝ) (x : Ω → Fin 2) (u : Ω → Y) (e : Ω ≃ Ω)
    (hp : ∀ z, p (e z) = p z) (hx : ∀ z, x (e z) = x z + 1)
    (hu : ∀ z, u (e z) = u z) (s : Fin 2) (v : Y) :
    margin (fun z => (x z, u z)) p (s, v) = margin u p v / 2 := by
  classical
  let f (c : Fin 2) := margin (fun z => (x z, u z)) p (c, v)
  have hsame : f 0 = f 1 := by
    unfold f margin
    calc
      _ = ∑ z, if (x (e z), u (e z)) = (0, v) then p (e z) else 0 :=
        (e.sum_comp _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro z _
        rw [hx, hu, hp]
        have he : x z + 1 = 0 ↔ x z = 1 := by
          have h : x z = 0 ∨ x z = 1 := by omega
          rcases h with h0 | h1
          · rw [h0]; decide
          · rw [h1]; decide
        simp [he]
  have hsum : f 0 + f 1 = margin u p v := by
    simp only [f, margin, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    have h : x z = 0 ∨ x z = 1 := by omega
    rcases h with h0 | h1
    · simp [h0]
    · simp [h1]
  change f s = _
  have h : s = 0 ∨ s = 1 := by omega
  rcases h with rfl | rfl <;> linarith

variable {P : Type} [Fintype P] [DecidableEq P] {auth : Finset P → Prop}

private abbrev Unauthorized (auth : Finset P → Prop) := {A : Finset P // ¬auth A}

private def parity [Fintype (Unauthorized auth)] (x : Unauthorized auth → Fin 2) : Fin 2 :=
  ∑ j, x j

private def shares (p : P) (x : Unauthorized auth → Fin 2) (j : Unauthorized auth) : Fin 2 :=
  if p ∈ j.val then 0 else x j

private def flip (j : Unauthorized auth) :
    (Unauthorized auth → Fin 2) ≃ (Unauthorized auth → Fin 2) := by
  classical
  exact Equiv.piCongrRight fun i => if i = j then Equiv.addRight 1 else Equiv.refl _

omit [Fintype P] in
private theorem flip_apply (j i : Unauthorized auth) (x : Unauthorized auth → Fin 2) :
    flip j x i = x i + (if i = j then 1 else 0) := by
  classical
  by_cases h : i = j <;> simp [flip, h]

omit [Fintype P] in
private theorem parity_flip [Fintype (Unauthorized auth)] (j : Unauthorized auth)
    (x : Unauthorized auth → Fin 2) : parity (flip j x) = parity x + 1 := by
  classical
  simp [parity, flip_apply, Finset.sum_add_distrib]

private def uniformLaw (Ω : Type) [Fintype Ω] [Nonempty Ω] : FiniteLaw Ω where
  prob := fun _ => 1 / (Fintype.card Ω : ℝ)
  nonneg := fun _ => by positivity
  total := by
    have h : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [h]

/-- Give each player the independent bits indexed by unauthorized sets omitting that player.
The secret is the parity of all the bits. -/
theorem perfect_scheme_exists (ha : Access auth) :
    ∃ D : FiniteScheme P, D.perfect auth ∧ D.k = 2 ∧ D.secretEntropy = Real.log 2 := by
  classical
  let J := Unauthorized auth
  have j₀ : J := ⟨∅, ha.empty⟩
  let D : FiniteScheme P :=
    { Outcome := J → Fin 2
      finiteOutcome := inferInstance
      k := 2
      law := uniformLaw _
      secret := parity
      Alphabet := fun _ => J → Fin 2
      finiteAlphabet := fun _ => inferInstance
      decidableAlphabet := fun _ => inferInstance
      share := shares }
  have hunif (s : Fin D.k) : margin D.secret D.law.prob s = 1 / 2 := by
    have h := balanced_joint D.law.prob D.secret (fun _ => ()) (flip j₀)
      (fun _ => rfl) (parity_flip j₀) (fun _ => rfl) s ()
    simpa [margin, D.law.total] using h
  refine ⟨D, ⟨by change 2 ≤ 2; exact le_rfl, ?_, ?_⟩, rfl, ?_⟩
  · intro S hS
    have hout (j : J) : ∃ p : P, p ∈ S ∧ p ∉ j.val := by
      by_contra! h
      exact j.property (ha.mono (fun p hp => h p hp) hS)
    let player (j : J) : S := ⟨(hout j).choose, (hout j).choose_spec.1⟩
    refine ⟨fun v => ∑ j : J, v (player j) j, ?_⟩
    intro x _
    change (∑ j : J, shares (player j).val x j) = ∑ j : J, x j
    exact Finset.sum_congr rfl fun j _ => by simp [shares, player, (hout j).choose_spec.2]
  · intro S hS s v
    let j : J := ⟨S, hS⟩
    have hobs (z : D.Outcome) : D.observe S (flip j z) = D.observe S z := by
      funext p i
      change shares p.val (flip j z) i = shares p.val z i
      by_cases hi : i = j
      · subst i
        simp [shares, j, p.property]
      · simp [shares, flip_apply, hi]
    rw [balanced_joint D.law.prob D.secret (D.observe S) (flip j)
      (fun _ => rfl) (parity_flip j) hobs, hunif]
    ring
  · rw [FiniteScheme.secretEntropy, funext hunif]
    exact entropy_uniform 2 (by decide)

end
end Sharing
