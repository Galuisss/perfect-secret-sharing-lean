import Sharing.Nine.RankLaw
import Sharing.Nine.Configuration

open CsirmazAudit Finset

namespace Sharing.Nine

noncomputable section

def IndependentOver (K A : Finset E) : Prop :=
  Disjoint K A ∧ rankN (K ∪ A) = (K ∪ A).card

def DeterminesOver (K A : Finset E) (i : E) : Prop :=
  rankN (insert i (K ∪ A)) = rankN (K ∪ A)

def FullPair (K : Finset E) (i j : E) : Prop :=
  i ≠ j ∧ IndependentOver K {i,j}

def FullTriple (K : Finset E) (i j k : E) : Prop :=
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ IndependentOver K {i,j,k}

instance (K A : Finset E) : Decidable (IndependentOver K A) := by
  unfold IndependentOver
  infer_instance

instance (K A : Finset E) (i : E) : Decidable (DeterminesOver K A i) := by
  unfold DeterminesOver
  infer_instance

instance (K : Finset E) (i j : E) : Decidable (FullPair K i j) := by
  unfold FullPair
  infer_instance

instance (K : Finset E) (i j k : E) : Decidable (FullTriple K i j k) := by
  unfold FullTriple
  infer_instance

variable {D : ObservationLaw E} {c : ℝ} (hD : RankLaw D c)
  {K : Finset E} {root : D.Row} (hr : 0 < D.law.prob root)

include hD hr in
theorem pair_rows {i j : E} (h : FullPair K i j) (a : Symbols D i) (b : Symbols D j) :
    ∃ r : conditionedRows D K root, symbolAt r i = a ∧ symbolAt r j = b := by
  let baseline := symbolAt (⟨root,hr,rfl⟩ : conditionedRows D K root)
  let u := Function.update (Function.update baseline i a) j b
  obtain ⟨r,he⟩ := independent_rows hD hr h.2.1 h.2.2 u
  refine ⟨r, ?_, ?_⟩
  · simpa [u, Function.update_of_ne h.1] using he i (by simp)
  · simpa [u] using he j (by simp)

include hD hr in
theorem triple_rows {i j k : E} (h : FullTriple K i j k)
    (a : Symbols D i) (b : Symbols D j) (d : Symbols D k) :
    ∃ r : conditionedRows D K root,
      symbolAt r i = a ∧ symbolAt r j = b ∧ symbolAt r k = d := by
  let baseline := symbolAt (⟨root,hr,rfl⟩ : conditionedRows D K root)
  let u := Function.update (Function.update (Function.update baseline i a) j b) k d
  obtain ⟨r,he⟩ := independent_rows hD hr h.2.2.2.1 h.2.2.2.2 u
  refine ⟨r, ?_, ?_, ?_⟩
  · simpa [u, Function.update_of_ne h.1, Function.update_of_ne h.2.1] using he i (by simp)
  · simpa [u, Function.update_of_ne h.2.2.1] using he j (by simp)
  · simpa [u] using he k (by simp)

include hD in
theorem determined_from_pair {i j k : E} (h : DeterminesOver K {i,j} k)
    {a b : conditionedRows D K root} (hi : symbolAt a i = symbolAt b i)
    (hj : symbolAt a j = symbolAt b j) : symbolAt a k = symbolAt b k := by
  apply rank_determines hD h a b
  intro l hl
  rcases Finset.mem_insert.mp hl with rfl | hl
  · exact hi
  · obtain rfl := Finset.mem_singleton.mp hl
    exact hj

include hD in
theorem determined_from_triple {i j k t : E} (h : DeterminesOver K {i,j,k} t)
    {a b : conditionedRows D K root} (hi : symbolAt a i = symbolAt b i)
    (hj : symbolAt a j = symbolAt b j) (hk : symbolAt a k = symbolAt b k) :
    symbolAt a t = symbolAt b t := by
  apply rank_determines hD h a b
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl
  · exact hi
  · exact hj
  · exact hk

def pairRead {i j : E} (h : FullPair K i j) (t : E) (a : Symbols D i) (b : Symbols D j) :
    Symbols D t :=
  symbolAt (Classical.choose (pair_rows hD hr h a b)) t

theorem pairRead_agree {i j t : E} {hp : FullPair K i j} (hd : DeterminesOver K {i,j} t)
    {a : Symbols D i} {b : Symbols D j}
    (r : conditionedRows D K root) (he₁ : a = symbolAt r i) (he₂ : b = symbolAt r j) :
    pairRead hD hr hp t a b = symbolAt r t := by
  unfold pairRead
  exact determined_from_pair hD hd
    ((Classical.choose_spec (pair_rows hD hr hp a b)).1.trans he₁)
    ((Classical.choose_spec (pair_rows hD hr hp a b)).2.trans he₂)

theorem pairRead_injective_left {i j t : E} {hp : FullPair K i j} (hd : DeterminesOver K {t,j} i)
    (b : Symbols D j) : Function.Injective (fun a => pairRead hD hr hp t a b) := by
  intro a₁ a₂ he
  let r₁ := Classical.choose (pair_rows hD hr hp a₁ b)
  let r₂ := Classical.choose (pair_rows hD hr hp a₂ b)
  have h₁ := Classical.choose_spec (pair_rows hD hr hp a₁ b)
  have h₂ := Classical.choose_spec (pair_rows hD hr hp a₂ b)
  have hr' : symbolAt r₁ t = symbolAt r₂ t := he
  exact h₁.1.symm.trans ((determined_from_pair hD hd hr' (h₁.2.trans h₂.2.symm)).trans h₂.1)

def tripleRead {i j k : E} (h : FullTriple K i j k) (t : E)
    (a : Symbols D i) (b : Symbols D j) (d : Symbols D k) : Symbols D t :=
  symbolAt (Classical.choose (triple_rows hD hr h a b d)) t

theorem tripleRead_agree {i j k t : E} {hp : FullTriple K i j k}
    (hd : DeterminesOver K {i,j,k} t) {a : Symbols D i} {b : Symbols D j} {d : Symbols D k}
    (r : conditionedRows D K root) (he₁ : a = symbolAt r i) (he₂ : b = symbolAt r j)
    (he₃ : d = symbolAt r k) : tripleRead hD hr hp t a b d = symbolAt r t := by
  unfold tripleRead
  have hs := Classical.choose_spec (triple_rows hD hr hp a b d)
  exact determined_from_triple hD hd (hs.1.trans he₁) (hs.2.1.trans he₂) (hs.2.2.trans he₃)

structure ConfigurationData where
  K : Finset E
  x : E
  y : E
  z : E
  s : E
  u : E
  v : E
  w : E

structure ConfigurationData.Valid (Q : ConfigurationData) : Prop where
  xy : FullPair Q.K Q.x Q.y
  xz : FullPair Q.K Q.x Q.z
  yz : FullPair Q.K Q.y Q.z
  uz : FullPair Q.K Q.u Q.z
  vy : FullPair Q.K Q.v Q.y
  wx : FullPair Q.K Q.w Q.x
  uv : FullPair Q.K Q.u Q.v
  xyz : FullTriple Q.K Q.x Q.y Q.z
  syz : FullTriple Q.K Q.s Q.y Q.z
  xsz : FullTriple Q.K Q.x Q.s Q.z
  xys : FullTriple Q.K Q.x Q.y Q.s
  dU : DeterminesOver Q.K {Q.x,Q.y} Q.u
  dV : DeterminesOver Q.K {Q.x,Q.z} Q.v
  dW : DeterminesOver Q.K {Q.y,Q.z} Q.w
  throughUZ : DeterminesOver Q.K {Q.u,Q.z} Q.s
  throughVY : DeterminesOver Q.K {Q.v,Q.y} Q.s
  throughWX : DeterminesOver Q.K {Q.w,Q.x} Q.s
  recoverU : DeterminesOver Q.K {Q.s,Q.z} Q.u
  recoverV : DeterminesOver Q.K {Q.s,Q.y} Q.v
  recoverW : DeterminesOver Q.K {Q.s,Q.x} Q.w
  recoverS : DeterminesOver Q.K {Q.x,Q.y,Q.z} Q.s
  recoverX : DeterminesOver Q.K {Q.s,Q.y,Q.z} Q.x
  recoverY : DeterminesOver Q.K {Q.x,Q.s,Q.z} Q.y
  recoverZ : DeterminesOver Q.K {Q.x,Q.y,Q.s} Q.z

def sevenPoint (Q : ConfigurationData) (hq : Q.Valid) :
    SevenPoint (Symbols D Q.x) (Symbols D Q.y) (Symbols D Q.z) (Symbols D Q.s)
      (Symbols D Q.u) (Symbols D Q.v) (Symbols D Q.w) where
  t := tripleRead hD hr hq.xyz Q.s
  u := pairRead hD hr hq.xy Q.u
  v := pairRead hD hr hq.xz Q.v
  w := pairRead hD hr hq.yz Q.w
  fromU := pairRead hD hr hq.uz Q.s
  fromV := pairRead hD hr hq.vy Q.s
  fromW := pairRead hD hr hq.wx Q.s
  factorU a b d := by
    let r := Classical.choose (triple_rows hD hr hq.xyz a b d)
    have he := Classical.choose_spec (triple_rows hD hr hq.xyz a b d)
    change symbolAt r Q.s = _
    rw [pairRead_agree hD hr hq.dU r he.1.symm he.2.1.symm]
    exact (pairRead_agree hD hr hq.throughUZ r rfl he.2.2.symm).symm
  factorV a b d := by
    let r := Classical.choose (triple_rows hD hr hq.xyz a b d)
    have he := Classical.choose_spec (triple_rows hD hr hq.xyz a b d)
    change symbolAt r Q.s = _
    rw [pairRead_agree hD hr hq.dV r he.1.symm he.2.2.symm]
    exact (pairRead_agree hD hr hq.throughVY r rfl he.2.1.symm).symm
  factorW a b d := by
    let r := Classical.choose (triple_rows hD hr hq.xyz a b d)
    have he := Classical.choose_spec (triple_rows hD hr hq.xyz a b d)
    change symbolAt r Q.s = _
    rw [pairRead_agree hD hr hq.dW r he.2.1.symm he.2.2.symm]
    exact (pairRead_agree hD hr hq.throughWX r rfl he.1.symm).symm
  injectU := pairRead_injective_left hD hr hq.recoverU
  injectV := pairRead_injective_left hD hr hq.recoverV
  injectW := pairRead_injective_left hD hr hq.recoverW
  bijX b d := by
    constructor
    · intro a₁ a₂ h
      let r₁ := Classical.choose (triple_rows hD hr hq.xyz a₁ b d)
      let r₂ := Classical.choose (triple_rows hD hr hq.xyz a₂ b d)
      have h₁ := Classical.choose_spec (triple_rows hD hr hq.xyz a₁ b d)
      have h₂ := Classical.choose_spec (triple_rows hD hr hq.xyz a₂ b d)
      have h' : symbolAt r₁ Q.s = symbolAt r₂ Q.s := h
      exact h₁.1.symm.trans ((determined_from_triple hD hq.recoverX h'
        (h₁.2.1.trans h₂.2.1.symm) (h₁.2.2.trans h₂.2.2.symm)).trans h₂.1)
    · intro s
      obtain ⟨r,hs,hb,hd⟩ := triple_rows hD hr hq.syz s b d
      exact ⟨symbolAt r Q.x, (tripleRead_agree hD hr hq.recoverS r rfl hb.symm hd.symm).trans hs⟩
  bijY a d := by
    constructor
    · intro b₁ b₂ h
      let r₁ := Classical.choose (triple_rows hD hr hq.xyz a b₁ d)
      let r₂ := Classical.choose (triple_rows hD hr hq.xyz a b₂ d)
      have h₁ := Classical.choose_spec (triple_rows hD hr hq.xyz a b₁ d)
      have h₂ := Classical.choose_spec (triple_rows hD hr hq.xyz a b₂ d)
      have h' : symbolAt r₁ Q.s = symbolAt r₂ Q.s := h
      exact h₁.2.1.symm.trans ((determined_from_triple hD hq.recoverY
        (h₁.1.trans h₂.1.symm) h' (h₁.2.2.trans h₂.2.2.symm)).trans h₂.2.1)
    · intro s
      obtain ⟨r,ha,hs,hd⟩ := triple_rows hD hr hq.xsz a s d
      exact ⟨symbolAt r Q.y, (tripleRead_agree hD hr hq.recoverS r ha.symm rfl hd.symm).trans hs⟩
  bijZ a b := by
    constructor
    · intro d₁ d₂ h
      let r₁ := Classical.choose (triple_rows hD hr hq.xyz a b d₁)
      let r₂ := Classical.choose (triple_rows hD hr hq.xyz a b d₂)
      have h₁ := Classical.choose_spec (triple_rows hD hr hq.xyz a b d₁)
      have h₂ := Classical.choose_spec (triple_rows hD hr hq.xyz a b d₂)
      have h' : symbolAt r₁ Q.s = symbolAt r₂ Q.s := h
      exact h₁.2.2.symm.trans ((determined_from_triple hD hq.recoverZ
        (h₁.1.trans h₂.1.symm) (h₁.2.1.trans h₂.2.1.symm) h').trans h₂.2.2)
    · intro s
      obtain ⟨r,ha,hb,hs⟩ := triple_rows hD hr hq.xys a b s
      exact ⟨symbolAt r Q.z, (tripleRead_agree hD hr hq.recoverS r ha.symm hb.symm rfl).trans hs⟩

end
end Sharing.Nine
