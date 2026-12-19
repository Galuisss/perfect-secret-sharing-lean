import Sharing.Five.Orbit
import Sharing.Five.Intervals
import Sharing.Five.PartialWitness
import Mathlib.Data.Fin.Tuple.Basic

open CsirmazAudit Finset Real Equiv
open scoped BigOperators

namespace Sharing.Five

structure GroupEncoding (n : ℕ) where
  group : Subgroup (Perm (Fin n))
  encoded : Option (Finset (List (Fin n)))

namespace GroupEncoding
variable {n : ℕ} (d : GroupEncoding n)

def contains (x : List (Fin n)) : Prop :=
  match d.encoded with
  | none => True
  | some s => x ∈ s

instance (x : List (Fin n)) : Decidable (d.contains x) := by
  unfold contains
  split <;> infer_instance

structure Valid : Prop where
  mem (g : Perm (Fin n)) : g ∈ d.group ↔ d.contains (permKey g)
  lift {s : Finset (List (Fin n))} (hs : d.encoded = some s) {x} (hx : x ∈ s) :
    ∃ g ∈ d.group, permKey g = x

def top (n : ℕ) : GroupEncoding n := ⟨⊤,none⟩

theorem top_valid (n : ℕ) : (top n).Valid where
  mem _ := by simp [top, contains]
  lift h := by simp [top] at h

def ofOrbit (T : OrbitTable n) : GroupEncoding n := ⟨T.group,some T.encoded⟩

theorem ofOrbit_valid (T : OrbitTable n) (ok : T.Valid) : (ofOrbit T).Valid where
  mem g := T.group_mem ok g
  lift := by
    intro s hs x hx
    have e : T.encoded = _ := Option.some.inj hs
    rw [← e] at hx
    exact T.lift_encoded ok hx

end GroupEncoding

def indices : List (Option Players) := [none, some 0, some 1, some 2, some 3, some 4]

theorem index_mem (i : Option Players) : i ∈ indices := by
  cases i with
  | none => decide
  | some p => fin_cases p <;> decide

variable {n : ℕ} (D : Option Players → GroupEncoding n)

def activePick (C : Finset (Option Players)) : Option (Option Players) :=
  indices.find? fun i ↦ decide (i ∈ C) && (D i).encoded.isSome

theorem activePick_mem {C : Finset (Option Players)} {i : Option Players}
    (h : activePick D C = some i) : i ∈ C ∧ (D i).encoded.isSome := by
  have e := List.find?_some (p := fun j ↦ decide (j ∈ C) && (D j).encoded.isSome) h
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using e

def intersectionSize (C : Finset (Option Players)) : ℕ :=
  match activePick D C with
  | none => n.factorial
  | some i => ((D i).encoded.getD ∅ |>.filter fun g ↦ ∀ j ∈ C, (D j).contains g).card

theorem intersectionSize_eq (valid : ∀ i, (D i).Valid) (C : Finset (Option Players)) :
    Nat.card (meet (fun j ↦ (D j).group) C) = intersectionSize D C := by
  classical
  cases hp : activePick D C with
  | none =>
    have all (i : Option Players) (hi : i ∈ C) : (D i).encoded = none := by
      have h := List.find?_eq_none.mp hp i (index_mem i)
      simpa only [decide_eq_true hi, Bool.true_and, Option.not_isSome_iff_eq_none] using h
    have hr : meet (fun j ↦ (D j).group) C = ⊤ := by
      ext g
      rw [mem_meet]
      simp only [Subgroup.mem_top, iff_true]
      intro i hi
      exact ((valid i).mem g).mpr (by simp [GroupEncoding.contains, all i hi])
    rw [intersectionSize, hp, hr, Subgroup.card_top, Nat.card_perm,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  | some i =>
    obtain ⟨hi,hencoded⟩ := activePick_mem D hp
    obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp hencoded
    let F := meet (fun j ↦ (D j).group) C
    let G := s.filter fun g ↦ ∀ j ∈ C, (D j).contains g
    have e (g : Perm (Fin n)) : g ∈ F ↔ permKey g ∈ G := by
      simp only [F, mem_meet, fun j ↦ (valid j).mem g, G, Finset.mem_filter]
      exact ⟨fun hh ↦ ⟨by simpa [GroupEncoding.contains,hs] using hh i hi, hh⟩, And.right⟩
    let f (g : F) : G := ⟨permKey g.val,(e g.val).mp g.property⟩
    have inj : Function.Injective f := fun _ _ he ↦ Subtype.ext (permKey_inj (congrArg Subtype.val he))
    have surj : Function.Surjective f := by
      intro x
      obtain ⟨g,_,hxg⟩ := (valid i).lift hs ((Finset.mem_filter.mp x.property).1)
      have hg : permKey g ∈ G := by rw [hxg]; exact x.property
      exact ⟨⟨g,(e g).mpr hg⟩,Subtype.ext hxg⟩
    rw [intersectionSize, hp]
    change Nat.card F = (((D i).encoded.getD ∅).filter fun g ↦ ∀ j ∈ C, (D j).contains g).card
    rw [hs, Option.getD_some]
    change Nat.card F = G.card
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)

def groupLow (C : Finset (Option Players)) : ℚ :=
  logLow n.factorial - logHigh (intersectionSize D C)

def groupHigh (C : Finset (Option Players)) : ℚ :=
  logHigh n.factorial - logLow (intersectionSize D C)

def groupSummary : Summary := rawSummary (groupLow D) (groupHigh D)

theorem groupSummary_certified (valid : ∀ i, (D i).Valid) (hpos : 0 < groupLow D {none}) :
    (groupSummary D).Certified := by
  classical
  let V := cosetLaw fun i ↦ (D i).group
  refine rawSummary_certified (groupLow D) (groupHigh D) V.profile
    (entropyApproximable_profile V) hpos fun C ↦ ?_
  have eq : V.profile C = log (n.factorial : ℝ) - log (intersectionSize D C : ℝ) := by
    rw [show V.profile C = (cosetLaw (fun i ↦ (D i).group)).profile C from rfl,
      cosetLaw_profile, intersectionSize_eq D valid, Fintype.card_perm, Fintype.card_fin]
  rw [groupLow, groupHigh, eq]
  push_cast
  exact ⟨sub_le_sub (log_interval _).1 (log_interval _).2, sub_le_sub (log_interval _).2 (log_interval _).1⟩

end Sharing.Five
