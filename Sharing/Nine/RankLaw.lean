import Sharing.Nine.EntropySupport
import Sharing.Nine.Ports

open CsirmazAudit Finset

namespace Sharing.Nine

noncomputable section

theorem full_tuple_support {I : Type} [Fintype I] [DecidableEq I] (D : ObservationLaw I) (A : Finset I)
    (hA : D.profile A = ∑ i ∈ A, D.profile {i})
    (u : (i : A) → D.Alphabet i.val)
    (hu : ∀ i : A, 0 < margin (D.coordinate i.val) D.law.prob (u i)) :
    ∃ x, 0 < D.law.prob x ∧ D.restrict A x = u := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    have he : 0 < margin (D.restrict ∅) D.law.prob u := by
      have eq : ∀ x, D.restrict ∅ x = u := fun _ => funext fun i => isEmptyElim i
      simp [margin,eq,D.law.total]
    exact exists_row_of_margin_pos D.law (D.restrict ∅) he
  | @insert i S hi ih =>
    have hsub : D.profile (insert i S) ≤ D.profile {i} + D.profile S := by
      simpa only [Finset.singleton_union] using
        cone_subadd (entropyApproximable_profile D) {i} S
    have hsum : D.profile S ≤ ∑ j ∈ S, D.profile {j} :=
      cone_sum (entropyApproximable_profile D) S
    rw [Finset.sum_insert hi] at hA
    have htail : D.profile S = ∑ j ∈ S, D.profile {j} := le_antisymm hsum (by linarith)
    let us : (j : S) → D.Alphabet j.val := fun j => u ⟨j.val, Finset.mem_insert_of_mem j.property⟩
    let ui := u ⟨i,Finset.mem_insert_self _ _⟩
    obtain ⟨y,hy,hey⟩ := ih htail us (fun j => hu ⟨j.val,Finset.mem_insert_of_mem j.property⟩)
    have hpos : 0 < margin (D.restrict S) D.law.prob us := by
      rw [← hey]
      exact margin_pos_of_row _ _ hy
    have he : entropy (margin (fun x => (D.restrict S x, D.coordinate i x)) D.law.prob) =
        entropy (margin (D.restrict S) D.law.prob) + entropy (margin (D.coordinate i) D.law.prob) := by
      rw [← D.profile_insert S i, ← D.profile_singleton]
      change D.profile (insert i S) = D.profile S + D.profile {i}
      linarith
    obtain ⟨x,hx,hs,hi'⟩ := full_pair_support D.law (D.restrict S) (D.coordinate i)
      he hpos (hu ⟨i,Finset.mem_insert_self _ _⟩)
    refine ⟨x,hx,?_⟩
    funext j
    obtain ⟨j,hj⟩ := j
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact hi'
    · exact congrFun hs ⟨j,hj'⟩

structure RankLaw (D : ObservationLaw E) (c : ℝ) : Prop where
  positive : 0 < c
  rank (S : Finset E) : D.profile S = c * rankN S

def Symbols (D : ObservationLaw E) (i : E) :=
  {s : D.Alphabet i // 0 < margin (D.coordinate i) D.law.prob s}

instance (D : ObservationLaw E) (i : E) : Fintype (Symbols D i) := by
  classical
  unfold Symbols
  infer_instance

def conditionedRows (D : ObservationLaw E) (K : Finset E) (root : D.Row) :=
  {x : D.Row // 0 < D.law.prob x ∧ D.restrict K x = D.restrict K root}

def symbolAt {D : ObservationLaw E} {K : Finset E} {root : D.Row}
    (x : conditionedRows D K root) (i : E) : Symbols D i :=
  ⟨D.coordinate i x.val, margin_pos_of_row _ _ x.property.1⟩

private theorem rank_singleton (i : E) : rankN {i} = 1 := by fin_cases i <;> decide

theorem independent_rows {D : ObservationLaw E} {c : ℝ} (hD : RankLaw D c)
    {K A : Finset E} {root : D.Row} (hr : 0 < D.law.prob root)
    (hdisj : Disjoint K A) (hA : rankN (K ∪ A) = (K ∪ A).card)
    (u : (i : E) → Symbols D i) :
    ∃ x : conditionedRows D K root, ∀ i ∈ A, symbolAt x i = u i := by
  classical
  let want (i : (K ∪ A : Finset E)) : D.Alphabet i.val :=
    if i.val ∈ K then D.coordinate i.val root else (u i.val).val
  have hsum : D.profile (K ∪ A) = ∑ i ∈ K ∪ A, D.profile {i} := by
    simp [hD.rank, hA, rank_singleton, mul_comm]
  have hp (i : (K ∪ A : Finset E)) :
      0 < margin (D.coordinate i.val) D.law.prob (want i) := by
    unfold want
    split
    · exact margin_pos_of_row _ _ hr
    · exact (u i.val).property
  obtain ⟨x,hx,he⟩ := full_tuple_support D _ hsum want hp
  have hK : D.restrict K x = D.restrict K root := by
    funext i
    have h := congrFun he ⟨i.val,Finset.mem_union_left _ i.property⟩
    simpa [ObservationLaw.restrict, want, i.property] using h
  refine ⟨⟨x, hx,hK⟩,?_⟩
  intro i hi
  apply Subtype.ext
  have hh : i ∉ K := fun h => Finset.disjoint_left.mp hdisj h hi
  simpa [symbolAt, ObservationLaw.restrict, want, hh] using congrFun he ⟨i,Finset.mem_union_right _ hi⟩

theorem rank_determines {D : ObservationLaw E} {c : ℝ} (hD : RankLaw D c)
    {K A : Finset E} {root : D.Row} {i : E}
    (hdep : rankN (insert i (K ∪ A)) = rankN (K ∪ A)) (x y : conditionedRows D K root)
    (he : ∀ j ∈ A, symbolAt x j = symbolAt y j) : symbolAt x i = symbolAt y i := by
  apply Subtype.ext
  have hf : D.restrict (K ∪ A) x.val = D.restrict (K ∪ A) y.val := by
    funext j
    rcases Finset.mem_union.mp j.property with hj | hj
    · exact congrFun (x.property.2.trans y.property.2.symm) ⟨j.val,hj⟩
    · exact congrArg Subtype.val (he j.val hj)
  have hchain : entropy (margin (fun x => (D.coordinate i x, D.restrict (K ∪ A) x)) D.law.prob) =
      entropy (margin (D.restrict (K ∪ A)) D.law.prob) := by
    let e : (D.Alphabet i × ((j : (K ∪ A : Finset E)) → D.Alphabet j.val)) ↪
        (((j : (K ∪ A : Finset E)) → D.Alphabet j.val) × D.Alphabet i) :=
      (Equiv.prodComm _ _).toEmbedding
    rw [← entropy_margin_embedding _ e]
    change entropy (margin (fun x => (D.restrict (K ∪ A) x,D.coordinate i x)) D.law.prob) =
      D.profile (K ∪ A)
    rw [← D.profile_insert, hD.rank, hD.rank, hdep]
  exact determined_on_support D.law (D.restrict (K ∪ A)) (D.coordinate i) hchain
    x.property.1 y.property.1 hf

end
end Sharing.Nine
