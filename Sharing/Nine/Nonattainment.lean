import Sharing.Nine.RankConfiguration
import Sharing.Nine.IdealRank
import Sharing.Nine.Reduction

open CsirmazAudit Finset

namespace Sharing.Nine

noncomputable section

private def fano : ConfigurationData :=
  { K := {0,1,2}, x := 3, y := 4, z := 9, s := 6, u := 8, v := 7, w := 5 }

private def nonfano : ConfigurationData :=
  { K := {7,8,9}, x := 0, y := 3, z := 4, s := 6, u := 5, v := 2, w := 1 }

private theorem fano_valid : fano.Valid := by constructor <;> decide
private theorem nonfano_valid : nonfano.Valid := by constructor <;> decide

private theorem fano_line : DeterminesOver fano.K {fano.u,fano.v} fano.w := by decide
private theorem nonfano_basis : FullTriple nonfano.K nonfano.u nonfano.v nonfano.w := by decide

private theorem nonempty_positive_row (D : ObservationLaw E) : ∃ x, 0 < D.law.prob x := by
  by_contra! h
  have he (x) : D.law.prob x = 0 := le_antisymm (h x) (D.law.nonneg x)
  simpa [he] using D.law.total

private theorem nontrivial_symbols {D : ObservationLaw E} (i : E)
    (h : 0 < D.profile {i}) : Nontrivial (Symbols D i) := by
  classical
  rw [D.profile_singleton] at h
  by_contra! hnt
  let : Subsingleton (Symbols D i) := hnt
  let q := pushLaw (D.coordinate i) D.law
  obtain ⟨x,hx⟩ := nonempty_positive_row D
  let a := D.coordinate i x
  have ha : 0 < q.prob a := margin_pos_of_row _ _ hx
  have hzero (b : D.Alphabet i) (hb : b ≠ a) : q.prob b = 0 := by
    by_contra hn
    have hp : 0 < q.prob b := lt_of_le_of_ne (q.nonneg b) (fun e => hn e.symm)
    exact hb (congrArg Subtype.val
      (@Subsingleton.elim (Symbols D i) hnt ⟨b,hp⟩ ⟨a,ha⟩))
  have hsum := q.total
  rw [Finset.sum_eq_single a] at hsum
  · have hH : entropy q.prob = 0 := by
      unfold entropy
      rw [Finset.sum_eq_single a]
      · simp [hsum]
      · intro b _ hb
        simp [hzero b hb]
      · simp
    exact (not_lt_of_ge hH.le) h
  · exact fun b _ hb => hzero b hb
  · simp

private theorem rankN_not_entropic {D : ObservationLaw E} {c : ℝ} (hD : RankLaw D c) : False := by
  let F := fano
  let N := nonfano
  have fvalid := fano_valid
  have nvalid := nonfano_valid
  obtain ⟨r,hr⟩ := nonempty_positive_row D
  let f := sevenPoint hD hr F fvalid
  let n := sevenPoint hD hr N nvalid
  let rf : conditionedRows D F.K r := ⟨r,hr,rfl⟩
  let rn : conditionedRows D N.K r := ⟨r,hr,rfl⟩
  let fT := f.normalized (symbolAt rf F.x) (symbolAt rf F.y) (symbolAt rf F.z)
  let nT := n.normalized (symbolAt rn N.x) (symbolAt rn N.y) (symbolAt rn N.z)
  have hf (a b d) :
      f.w b d = pairRead hD hr fvalid.uv F.w (f.u a b) (f.v a d) := by
    let rr := Classical.choose (triple_rows hD hr fvalid.xyz a b d)
    have he := Classical.choose_spec (triple_rows hD hr fvalid.xyz a b d)
    change pairRead hD hr fvalid.yz F.w b d =
      pairRead hD hr fvalid.uv F.w (pairRead hD hr fvalid.xy F.u a b)
        (pairRead hD hr fvalid.xz F.v a d)
    rw [pairRead_agree hD hr fvalid.dW rr he.2.1.symm he.2.2.symm,
      pairRead_agree hD hr fvalid.dU rr he.1.symm he.2.1.symm,
      pairRead_agree hD hr fvalid.dV rr he.1.symm he.2.2.symm,
      pairRead_agree hD hr fano_line rr rfl rfl]
  have hn (u v w) : ∃ a b d, n.u a b = u ∧ n.v a d = v ∧ n.w b d = w := by
    obtain ⟨rr,hu,hv,hw⟩ := triple_rows hD hr nonfano_basis u v w
    exact ⟨symbolAt rr N.x, symbolAt rr N.y, symbolAt rr N.z,
      (pairRead_agree hD hr (hp := nvalid.xy) nvalid.dU rr rfl rfl).trans hu,
      (pairRead_agree hD hr (hp := nvalid.xz) nvalid.dV rr rfl rfl).trans hv,
      (pairRead_agree hD hr (hp := nvalid.yz) nvalid.dW rr rfl rfl).trans hw⟩
  have hu : D.profile {F.s} > 0 := by
    rw [hD.rank, show rankN {F.s} = 1 by decide, Nat.cast_one, mul_one]
    exact hD.positive
  let : Nontrivial (Symbols D F.s) := nontrivial_symbols F.s hu
  exact fano_nonfano_incompatible fT nT
    (f.fano_doubles _ _ _ _ hf) (n.nonfano_doubles _ _ _ hn) rfl

private theorem normalized_ideal {D : FiniteScheme Players} (hp : D.perfect portN)
    (hs : 0 < D.secretEntropy) (hcost : cost (normalized D) = 1) :
    IdealPort (fun A => normalized D (A.image role)) := by
  have hsl := normalized_slice hp hs
  refine ⟨hsl.cone.reindex role,?_,?_,?_⟩
  · intro i
    by_cases hi : i = dealer
    · subst i
      simp [hsl.unit]
    · have he : role i = some (⟨i,hi⟩ : Players) := role_player (⟨i,hi⟩ : Players)
      rw [Finset.image_singleton, he, ← hcost]
      exact le_cost _ _
  · simp [hsl.unit]
  · intro A ha
    let C := coalition A
    have hA : playerSet C = A := playerSet_coalition ha
    rw [← hA, Finset.image_insert, role_dealer, image_role_players]
    change cond (normalized D) C = (rankN (insert dealer (playerSet C)) : ℝ) - rankN (playerSet C)
    by_cases hc : portN C
    · rw [hsl.qualified C hc]
      change rankN (insert dealer (playerSet C)) = rankN (playerSet C) at hc
      rw [hc, sub_self]
    · rw [hsl.forbidden C hc]
      have hmin := rankN_mono (Finset.subset_insert dealer (playerSet C))
      have hmax := rankN_insert_le (playerSet C) dealer
      change rankN (insert dealer (playerSet C)) ≠ rankN (playerSet C) at hc
      have heq : rankN (insert dealer (playerSet C)) = rankN (playerSet C) + 1 := by omega
      rw [heq, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]

/-- Complexity one is unattained for the port of N on nine participants. -/
theorem nonattainment (D : FiniteScheme Players) (hp : D.perfect portN)
    (hs : 0 < D.secretEntropy) : cost (normalized D) ≠ 1 := by
  intro hc
  have hi := normalized_ideal hp hs hc
  apply rankN_not_entropic (D := D.observations.reindex role) (c := D.secretEntropy)
  refine ⟨hs,fun A => ?_⟩
  rw [ObservationLaw.profile_reindex]
  have he := ideal_rank hi A
  change D.observations.profile (A.image role) / D.secretEntropy = rankN A at he
  exact ((div_eq_iff hs.ne').mp he).trans (mul_comm _ _)

end
end Sharing.Nine
