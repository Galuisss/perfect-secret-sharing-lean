import Sharing.Five.Groups
import Mathlib.GroupTheory.Perm.List
import Mathlib.Data.List.OfFn

open Equiv Finset
open scoped Pointwise

namespace Sharing.Five

def permKey {n : ℕ} (p : Perm (Fin n)) : List (Fin n) := List.ofFn p

theorem permKey_inj {n : ℕ} : Function.Injective (permKey (n := n)) :=
  fun _ _ h ↦ Equiv.ext fun i ↦ congrFun (List.ofFn_injective h) i

theorem permKey_mul {n : ℕ} (p g : Perm (Fin n)) : permKey (p * g) = (permKey g).map p := by
  unfold permKey
  rw [List.map_ofFn]
  rfl

/-- The orbit table records the predecessor and the two outgoing generator
steps of each permutation. States are given as their lists of images. -/
structure OrbitTable (n : ℕ) where
  first : List (List (Fin n))
  second : List (List (Fin n))
  states : List (List (Fin n))
  prev : List (ℕ × Bool)
  nextA : List ℕ
  nextB : List ℕ

private theorem getD_of_lt {A : Type} {l : List A} {i : ℕ} {a : A} (h : i < l.length) :
    l.getD i a = l[i] := by simp [List.getD, h]

namespace OrbitTable
variable {n : ℕ} (d : OrbitTable n)

def a : Perm (Fin n) := (d.first.map List.formPerm).prod
def b : Perm (Fin n) := (d.second.map List.formPerm).prod
def group : Subgroup (Perm (Fin n)) := Subgroup.closure {d.a,d.b}
def encoded : Finset (List (Fin n)) := d.states.toFinset

def Step (p : Perm (Fin n)) (next : List ℕ) : Prop :=
  ∀ i : Fin d.states.length,
    let j := next.getD i.val 0
    j < d.states.length ∧ d.states.getD j [] = (d.states.get i).map p

instance (p : Perm (Fin n)) (next : List ℕ) : Decidable (d.Step p next) :=
  Fintype.decidableForallFintype

def Linked : Prop :=
  ∀ i : Fin d.states.length, i.val = 0 ∨
    let ⟨j,b⟩ := d.prev.getD i.val ⟨0,false⟩
    j < i.val ∧ d.states.get i = (d.states.getD j []).map (if b then d.b else d.a)

instance : Decidable d.Linked := Fintype.decidableForallFintype

structure Valid : Prop where
  nonempty : 0 < d.states.length
  start : d.states.getD 0 [] = permKey 1
  linked : d.Linked
  next_a : d.Step d.a d.nextA
  next_b : d.Step d.b d.nextB

private theorem exists_mem_group (valid : d.Valid) (k : ℕ) (hk : k < d.states.length) :
    ∃ g ∈ d.group, permKey g = d.states.getD k [] := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hp := valid.linked (⟨k,hk⟩ : Fin d.states.length)
    change k = 0 ∨
      (d.prev.getD k (0,false)).1 < k ∧
      d.states[k] = (d.states.getD (d.prev.getD k (0,false)).1 []).map
        (if (d.prev.getD k (0,false)).2 then d.b else d.a) at hp
    rcases hp with h0 | hl
    · have e : k = 0 := h0
      subst k
      exact ⟨1,d.group.one_mem,valid.start.symm⟩
    · obtain ⟨hj,eq⟩ := hl
      obtain ⟨g,hg,hkey⟩ := ih _ hj (hj.trans hk)
      let p := if (d.prev.getD k (0,false)).2 then d.b else d.a
      have hp : p ∈ d.group := by
        dsimp [p,group]
        split <;> exact Subgroup.subset_closure (by simp)
      refine ⟨p * g, d.group.mul_mem hp hg, ?_⟩
      rw [permKey_mul, hkey, getD_of_lt hk, eq]
      congr 1
      funext x
      dsimp [p]
      split <;> rfl

private noncomputable def carrier (d : OrbitTable n) : Finset (Perm (Fin n)) :=
  (Finset.univ : Finset (Perm (Fin n))).filter fun g ↦ permKey g ∈ d.states

private theorem carrier_mem (g : Perm (Fin n)) : g ∈ d.carrier ↔ permKey g ∈ d.states := by
  simp [carrier]

private theorem stable (p : Perm (Fin n)) (next : List ℕ) (s : d.Step p next) :
    d.carrier.image (p * ·) = d.carrier := by
  apply Finset.eq_of_subset_of_card_le
  · intro h hh
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((d.carrier_mem g).mp hg)
    rw [d.carrier_mem, permKey_mul, ← hi, ← (s i).2]
    exact List.mem_iff_get.mpr ⟨⟨_,(s i).1⟩, (getD_of_lt (a := []) (s i).1).symm⟩
  · rw [Finset.card_image_of_injective _ (mul_right_injective p)]

theorem group_mem (valid : d.Valid) (g : Perm (Fin n)) :
    g ∈ d.group ↔ permKey g ∈ d.encoded := by
  constructor
  · intro hg
    have h₁ : (1 : Perm (Fin n)) ∈ d.carrier := by
      rw [d.carrier_mem]
      refine List.mem_iff_get.mpr ⟨⟨0,valid.nonempty⟩, ?_⟩
      exact (getD_of_lt (a := []) valid.nonempty).symm.trans valid.start
    have sub : d.group ≤ MulAction.stabilizer (Perm (Fin n)) d.carrier := by
      refine (Subgroup.closure_le _).mpr ?_
      intro x hx
      rcases (Set.mem_insert_iff.mp hx) with rfl | hx
      · exact MulAction.mem_stabilizer_iff.mpr (d.stable _ _ valid.next_a)
      · rw [Set.mem_singleton_iff] at hx
        subst x
        exact MulAction.mem_stabilizer_iff.mpr (d.stable _ _ valid.next_b)
    have he := MulAction.mem_stabilizer_iff.mp (sub hg)
    have hmem : g ∈ d.carrier := by
      rw [← he]
      exact Finset.mem_image.mpr ⟨1,h₁,mul_one _⟩
    exact List.mem_toFinset.mpr ((d.carrier_mem g).mp hmem)
  · intro hg
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hg)
    obtain ⟨r,hr,e⟩ := d.exists_mem_group valid i.val i.isLt
    rw [getD_of_lt (h := i.isLt)] at e
    exact permKey_inj (e.trans hi) ▸ hr

theorem lift_encoded (valid : d.Valid) {x : List (Fin n)} (hx : x ∈ d.encoded) :
    ∃ g ∈ d.group, permKey g = x := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hx)
  obtain ⟨r,hr,e⟩ := d.exists_mem_group valid i.val i.isLt
  rw [getD_of_lt (h := i.isLt)] at e
  exact ⟨r,hr,e.trans hi⟩

end OrbitTable

theorem encoded_meet_card {E : Type} {n : ℕ} (D : E → OrbitTable n)
    (valid : ∀ i, (D i).Valid) (C : Finset E) (i : E) (hi : i ∈ C) :
    Nat.card (meet (fun j ↦ (D j).group) C) =
      (intersectionFinset (fun j ↦ (D j).encoded) i C).card := by
  classical
  let F := meet (fun j ↦ (D j).group) C
  let G := intersectionFinset (fun j ↦ (D j).encoded) i C
  have e (g : Perm (Fin n)) : g ∈ F ↔ permKey g ∈ G := by
    simp only [F, G, mem_meet, intersectionFinset, Finset.mem_filter]
    simp only [OrbitTable.group_mem _ (valid _)]
    exact ⟨fun h ↦ ⟨h i hi,h⟩,And.right⟩
  let f (g : F) : G := ⟨permKey g.val,(e g.val).mp g.property⟩
  have inj : Function.Injective f := fun _ _ h ↦ Subtype.ext (permKey_inj (congrArg Subtype.val h))
  have surj : Function.Surjective f := by
    intro x
    have hx : x.val ∈ (D i).encoded := (Finset.mem_filter.mp x.property).1
    obtain ⟨g,_,hxg⟩ := (D i).lift_encoded (valid i) hx
    have hg : permKey g ∈ G := by rw [hxg]; exact x.property
    exact ⟨⟨g,(e g).mpr hg⟩, Subtype.ext hxg⟩
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)

end Sharing.Five
