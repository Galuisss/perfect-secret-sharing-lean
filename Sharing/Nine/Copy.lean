import Sharing.Cone

/-! Conditional copies of tuples in a finite law. -/
open CsirmazAudit Finset

namespace Sharing.Nine

noncomputable section

variable {Ω C A B : Type} [Fintype Ω] [DecidableEq C]

def copyLaw (p : FiniteLaw Ω) (k : Ω → C) : FiniteLaw (Ω × Ω) where
  prob ab := p.prob ab.1 * (p.condition k (k ab.1)).prob ab.2
  nonneg ab := mul_nonneg (p.nonneg _) ((p.condition k _).nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, FiniteLaw.total, mul_one]

theorem copy_margin_fst (p : FiniteLaw Ω) (k : Ω → C) (f : Ω → A) [DecidableEq A] :
    margin (f ∘ Prod.fst) (copyLaw p k).prob = margin f p.prob := by
  funext a
  unfold margin
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  change (∑ y, if f x = a then p.prob x * (p.condition k (k x)).prob y else 0) =
    if f x = a then p.prob x else 0
  split_ifs
  · rw [← Finset.mul_sum, FiniteLaw.total, mul_one]
  · simp

private theorem condition_prob {V W : Type} [Fintype V] [DecidableEq W]
    (p : FiniteLaw V) (k : V → W) (c : W) (hc : margin k p.prob c ≠ 0) (v : V) :
    (p.condition k c).prob v = (if k v = c then p.prob v else 0) / margin k p.prob c := by
  unfold FiniteLaw.condition
  rw [dite_eq_right hc]

theorem copy_condition (p : FiniteLaw Ω) (k : Ω → C) (c : C)
    (hc : margin k p.prob c ≠ 0) :
    (copyLaw p k).condition (k ∘ Prod.fst) c =
      (p.condition k c).prod (p.condition k c) := by
  apply (show ∀ p q : FiniteLaw (Ω × Ω), p.prob = q.prob → p = q from by
    rintro ⟨f, _, _⟩ ⟨g, _, _⟩ h
    cases h
    rfl)
  funext ⟨a,b⟩
  have hc' : margin (k ∘ Prod.fst) (copyLaw p k).prob c ≠ 0 := by
    rw [copy_margin_fst]
    exact hc
  rw [condition_prob _ _ _ hc', copy_margin_fst]
  change (if k a = c then p.prob a * (p.condition k (k a)).prob b else 0) /
        margin k p.prob c = (p.condition k c).prob a * (p.condition k c).prob b
  rw [condition_prob _ _ _ hc a]
  by_cases ha : k a = c
  · simp [ha, div_mul_eq_mul_div]
  · simp [ha]

private theorem margin_snd_prod (p q : FiniteLaw Ω) (g : Ω → B) [DecidableEq B] :
    margin (g ∘ Prod.snd) (p.prod q).prob = margin g q.prob := by
  funext b
  unfold margin
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  change (∑ x, if g y = b then p.prob x * q.prob y else 0) = if g y = b then q.prob y else 0
  split_ifs
  · rw [← Finset.sum_mul, FiniteLaw.total, one_mul]
  · simp

theorem copy_margin_pair [DecidableEq B]
    (p : FiniteLaw Ω) (k : Ω → C) (g : Ω → B) :
    margin (fun ab : Ω × Ω => (g ab.2, k ab.1)) (copyLaw p k).prob =
      margin (fun a : Ω => (g a, k a)) p.prob := by
  funext ⟨b,c⟩
  change margin (fun ab : Ω × Ω => ((g ∘ Prod.snd) ab, (k ∘ Prod.fst) ab))
      (copyLaw p k).prob (b,c) = _
  rw [conditional_margin, conditional_margin, copy_margin_fst]
  by_cases hc : margin k p.prob c = 0
  · simp [hc]
  · rw [copy_condition p k c hc, margin_snd_prod]

theorem copy_entropy_pair [Fintype C] [Fintype B] [DecidableEq B]
    (p : FiniteLaw Ω) (k : Ω → C) (g : Ω → B) :
    entropy (margin (fun ab : Ω × Ω => (g ab.2, k ab.1)) (copyLaw p k).prob) =
      entropy (margin (fun a : Ω => (g a, k a)) p.prob) := by
  rw [copy_margin_pair]

theorem copy_entropy_triple [Fintype C] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (p : FiniteLaw Ω) (k : Ω → C)
    (f : Ω → A) (g : Ω → B) :
    entropy (margin (fun ab : Ω × Ω => ((f ab.1, g ab.2), k ab.1)) (copyLaw p k).prob) +
      entropy (margin k p.prob) =
      entropy (margin (fun a : Ω => (f a, k a)) p.prob) +
      entropy (margin (fun a : Ω => (g a, k a)) p.prob) := by
  rw [show (fun ab : Ω × Ω => ((f ab.1, g ab.2), k ab.1)) =
      (fun ab : Ω × Ω => (Prod.map f g ab, (k ∘ Prod.fst) ab)) from rfl,
    entropy_chain, copy_margin_fst, entropy_chain, entropy_chain]
  have hp :
      (∑ c, margin k p.prob c *
          entropy (margin (Prod.map f g) ((copyLaw p k).condition (k ∘ Prod.fst) c).prob)) =
        ∑ c, (margin k p.prob c * entropy (margin f (p.condition k c).prob) +
          margin k p.prob c * entropy (margin g (p.condition k c).prob)) := by
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : margin k p.prob c = 0
    · simp [hc]
    · rw [copy_condition p k c hc]
      let pc := p.condition k c
      have hprod : margin (Prod.map f g) (pc.prod pc).prob =
          fun z => margin f pc.prob z.1 * margin g pc.prob z.2 := by
        funext ⟨u,v⟩
        exact margin_prod f g pc.prob pc.prob u v
      change margin k p.prob c * entropy (margin (Prod.map f g) (pc.prod pc).prob) = _
      rw [hprod, entropy_prod _ _ ((margin_total _ _).trans pc.total)
        ((margin_total _ _).trans pc.total), mul_add]
  rw [hp, Finset.sum_add_distrib]
  ring


def leftSet {E : Type} (S : Finset E) : Finset (E ⊕ E) :=
  S.map Function.Embedding.inl

def rightSet {E : Type} (S : Finset E) : Finset (E ⊕ E) :=
  S.map Function.Embedding.inr

def copyObservations {E : Type} (D : ObservationLaw E) (K : Finset E) :
    ObservationLaw (E ⊕ E) where
  Row := D.Row × D.Row
  finiteRow := inferInstance
  law := copyLaw D.law (D.restrict K)
  Alphabet := Sum.elim D.Alphabet D.Alphabet
  finiteAlphabet i := by cases i <;> exact D.finiteAlphabet _
  eqAlphabet i := by cases i <;> exact D.eqAlphabet _
  coordinate i ab := match i with
    | .inl j => D.coordinate j ab.1
    | .inr j => D.coordinate j ab.2

private def leftProject {E : Type} (D : ObservationLaw E) (K S : Finset E) :
    ((i : leftSet S) → (copyObservations D K).Alphabet i.val) ↪ ((i : S) → D.Alphabet i.val) where
  toFun v i := v ⟨Sum.inl i.val, Finset.mem_map.mpr ⟨i.val,i.property,rfl⟩⟩
  inj' v w h := by
    funext i
    obtain ⟨j,hj,e⟩ := Finset.mem_map.mp i.property
    have he : (⟨Sum.inl j, Finset.mem_map.mpr ⟨j,hj,rfl⟩⟩ : leftSet S) = i := Subtype.ext e
    exact he ▸ congrFun h ⟨j,hj⟩

private def rightProject {E : Type} (D : ObservationLaw E) (K S : Finset E) :
    ((i : rightSet S) → (copyObservations D K).Alphabet i.val) ↪ ((i : S) → D.Alphabet i.val) where
  toFun v i := v ⟨Sum.inr i.val, Finset.mem_map.mpr ⟨i.val,i.property,rfl⟩⟩
  inj' v w h := by
    funext i
    obtain ⟨j,hj,e⟩ := Finset.mem_map.mp i.property
    have he : (⟨Sum.inr j, Finset.mem_map.mpr ⟨j,hj,rfl⟩⟩ : rightSet S) = i := Subtype.ext e
    exact he ▸ congrFun h ⟨j,hj⟩

private def pairProject {E : Type} [DecidableEq E] (D : ObservationLaw E) (K S T : Finset E) :
    ((i : (leftSet S ∪ rightSet T : Finset (E ⊕ E))) → (copyObservations D K).Alphabet i.val) ↪
      (((i : S) → D.Alphabet i.val) × ((i : T) → D.Alphabet i.val)) where
  toFun v :=
    (leftProject D K S (fun i => v ⟨i.val, Finset.mem_union_left _ i.property⟩),
      rightProject D K T (fun i => v ⟨i.val, Finset.mem_union_right _ i.property⟩))
  inj' v w h := by
    funext i
    rcases Finset.mem_union.mp i.property with hi | hi
    · exact congrFun ((leftProject D K S).injective (congrArg Prod.fst h)) ⟨i,hi⟩
    · exact congrFun ((rightProject D K T).injective (congrArg Prod.snd h)) ⟨i,hi⟩

theorem copy_profile_left {E : Type} [DecidableEq E] (D : ObservationLaw E) (K A : Finset E) :
    (copyObservations D K).profile (leftSet A) = D.profile A := by
  unfold ObservationLaw.profile
  rw [← entropy_margin_embedding _ (leftProject D K A)]
  change entropy (margin (D.restrict A ∘ Prod.fst) (copyLaw D.law (D.restrict K)).prob) = _
  rw [copy_margin_fst]

theorem copy_profile_pair_of_subset {E : Type} [DecidableEq E] (D : ObservationLaw E)
    {K T : Finset E} (hT : T ⊆ K) (B : Finset E) :
    (copyObservations D K).profile (rightSet B ∪ leftSet T) = D.profile (B ∪ T) := by
  rw [ObservationLaw.profile_union, ObservationLaw.profile_union]
  rw [← entropy_margin_embedding _ ((rightProject D K B).prodMap (leftProject D K T))]
  let forget : ((i : K) → D.Alphabet i.val) → ((i : T) → D.Alphabet i.val) :=
    fun v i => v ⟨i.val, hT i.property⟩
  let g := Prod.map (id : ((i : B) → D.Alphabet i.val) → _) forget
  change entropy (margin (g ∘ fun ab : D.Row × D.Row => (D.restrict B ab.2, D.restrict K ab.1))
    (copyLaw D.law (D.restrict K)).prob) =
      entropy (margin (g ∘ fun a : D.Row => (D.restrict B a, D.restrict K a)) D.law.prob)
  rw [← margin_comp, ← margin_comp, copy_margin_pair]

theorem copy_profile_pair {E : Type} [DecidableEq E] (D : ObservationLaw E) (K B : Finset E) :
    (copyObservations D K).profile (rightSet B ∪ leftSet K) = D.profile (B ∪ K) :=
  copy_profile_pair_of_subset D (Finset.Subset.refl K) B

theorem copy_profile_triple {E : Type} [DecidableEq E] (D : ObservationLaw E) (K A B : Finset E) :
    (copyObservations D K).profile ((leftSet A ∪ rightSet B) ∪ leftSet K) +
      (copyObservations D K).profile (leftSet K) =
      (copyObservations D K).profile (leftSet (A ∪ K)) +
      (copyObservations D K).profile (rightSet B ∪ leftSet K) := by
  rw [copy_profile_left, copy_profile_left, copy_profile_pair,
    ObservationLaw.profile_union, ObservationLaw.profile_union D A K,
    ObservationLaw.profile_union D B K]
  rw [← entropy_margin_embedding _ ((pairProject D K A B).prodMap (leftProject D K K))]
  exact copy_entropy_triple D.law (D.restrict K) (D.restrict A) (D.restrict B)

end
end Sharing.Nine
