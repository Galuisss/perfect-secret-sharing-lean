import Sharing.Realize.Additive
import Sharing.Spec

open CsirmazAudit Real Finset
open scoped BigOperators

namespace Sharing
noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P]
variable {auth : Finset P → Prop} [DecidablePred auth]

/-- The labels for one recovering coalition distinguish old secrets within its view. -/
structure SplitData (D : ObservationLaw (Option P)) (auth : Finset P → Prop) where
  size : {A : Finset P // auth A} → ℕ
  pos : ∀ A, 0 < size A
  pivot : ∀ A : {A : Finset P // auth A}, ↥A.val
  label : (A : {A : Finset P // auth A}) → D.Row → Fin (size A)
  distinguishes : ∀ (A : {A : Finset P // auth A}) x y, D.restrict (A.val.image some) x = D.restrict (A.val.image some) y →
    label A x = label A y → D.coordinate none x = D.coordinate none y

namespace SplitData
variable {D : ObservationLaw (Option P)} (d : SplitData D auth)

instance (A : {A : Finset P // auth A}) : NeZero (d.size A) := ⟨(d.pos A).ne'⟩

abbrev Seed := (A : {A : Finset P // auth A}) → Split ↥A.val (Fin (d.size A)) 0

abbrev Assignments := (A : {A : Finset P // auth A}) → ↥A.val → Fin (d.size A)

def splits (x : D.Row) (z : d.Seed) : d.Assignments :=
  fun A ↦ (Split.translate (d.pivot A) 0 (d.label A x) (z A)).val

def extra (z : d.Assignments) (p : P) (A : {A : Finset P // auth A}) : Fin (d.size A) :=
  if h : p ∈ A.val then z A ⟨p, h⟩ else 0

omit [Fintype P] [DecidablePred auth] in
theorem sum_splits (x : D.Row) (z : d.Seed) (A : {A : Finset P // auth A}) :
    ∑ i : ↥A.val, d.splits x z A i = d.label A x :=
  (Split.translate (d.pivot A) 0 (d.label A x) (z A)).property

instance : Nonempty d.Seed := ⟨fun _ ↦ Classical.choice inferInstance⟩

def joint (μ : FiniteLaw D.Row) : FiniteLaw (D.Row × d.Seed) where
  prob x := μ.prob x.1 / Fintype.card d.Seed
  nonneg x := div_nonneg (μ.nonneg x.1) (Nat.cast_nonneg _)
  total := by
    have hcount : (Fintype.card d.Seed : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [mul_div_cancel₀ _ hcount, μ.total]

theorem joint_rational (μ : FiniteLaw D.Row) (hrat : ∀ x, ∃ q : ℚ, μ.prob x = q) (x : D.Row × d.Seed) :
    ∃ q : ℚ, (d.joint μ).prob x = q := by
  obtain ⟨q, eq⟩ := hrat x.1
  exact ⟨q / Fintype.card d.Seed, by simp [joint, eq]⟩

abbrev scheme {K : ℕ} (μ : FiniteLaw D.Row) (g : D.Alphabet none → Fin K) : FiniteScheme P where
  Outcome := D.Row × d.Seed
  finiteOutcome := inferInstance
  k := K
  law := d.joint μ
  secret x := g (D.coordinate none x.1)
  Alphabet p := D.Alphabet (some p) × ((A : {A : Finset P // auth A}) → Fin (d.size A))
  finiteAlphabet _ := inferInstance
  decidableAlphabet _ := inferInstance
  share p x := (D.coordinate (some p) x.1, d.extra (d.splits x.1 x.2) p)

/-- Summing over the independent seed leaves the distribution on old rows. -/
theorem joint_margin {V : Type} [DecidableEq V] (μ : FiniteLaw D.Row) (f : D.Row → V) (v : V) :
    margin (fun x : D.Row × d.Seed ↦ f x.1) (d.joint μ).prob v = margin f μ.prob v := by
  unfold margin
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : f x = v
  · have hcount : (Fintype.card d.Seed : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [h, ite_true, joint, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ hcount]
  · simp [h]

theorem recovery {K : ℕ} (kpos : 0 < K) (μ : FiniteLaw D.Row) (g : D.Alphabet none → Fin K)
    (A : Finset P) (hA : auth A) :
    ∃ decode : ((p : A) → (d.scheme μ g).Alphabet p.val) → Fin K,
      ∀ x, decode ((d.scheme μ g).observe A x) = (d.scheme μ g).secret x := by
  classical
  let S := d.scheme μ g
  have same (x y : S.Outcome) (eq : S.observe A x = S.observe A y) : S.secret x = S.secret y := by
    have view : D.restrict (A.image some) x.1 = D.restrict (A.image some) y.1 := by
      funext i
      obtain ⟨p, hp, hpi⟩ := Finset.mem_image.mp i.property
      have hi : i = (⟨some p, Finset.mem_image_of_mem some hp⟩ : A.image some) := Subtype.ext hpi.symm
      rw [hi]
      exact congrArg Prod.fst (congrFun eq (⟨p, hp⟩ : A))
    have extra (p : A) : d.splits x.1 x.2 ⟨A, hA⟩ p = d.splits y.1 y.2 ⟨A, hA⟩ p := by
      have hh := congrFun (congrArg Prod.snd (congrFun eq p)) (⟨A, hA⟩ : {A : Finset P // auth A})
      change d.extra (d.splits x.1 x.2) p.val ⟨A, hA⟩ =
        d.extra (d.splits y.1 y.2) p.val ⟨A, hA⟩ at hh
      simpa [SplitData.extra, p.property] using hh
    have labels : d.label ⟨A, hA⟩ x.1 = d.label ⟨A, hA⟩ y.1 := by
      rw [← d.sum_splits x.1 x.2 ⟨A, hA⟩, ← d.sum_splits y.1 y.2 ⟨A, hA⟩]
      exact Finset.sum_congr rfl fun i _ ↦ extra i
    exact congrArg g (d.distinguishes ⟨A, hA⟩ x.1 y.1 view labels)
  let decode (v : (p : A) → S.Alphabet p.val) : Fin K :=
    if hv : ∃ x, S.observe A x = v then S.secret (Classical.choose hv) else ⟨0, kpos⟩
  refine ⟨decode, fun x ↦ ?_⟩
  have hx : ∃ y, S.observe A y = S.observe A x := ⟨x, rfl⟩
  dsimp only [decode]
  rw [dite_eq_left hx]
  exact same _ _ (Classical.choose_spec hx)

def _root_.Sharing.shareView (D : ObservationLaw (Option P)) (B : Finset P) (x : D.Row) : (p : B) → D.Alphabet (some p.val) :=
  fun p ↦ D.coordinate (some p.val) x

/-- For a forbidden coalition, the actual shares can be replaced by the
zero-sum seeds after a permutation of the seed space that may depend on the row. -/
def hide (access : Access auth) (B : Finset P) (hB : ¬auth B) (x : D.Row) : d.Seed ≃ d.Seed :=
  Equiv.piCongrRight fun A ↦
    let j : A.val := Classical.choose (show ∃ p : A.val, p.val ∉ B by
      by_contra! h
      exact hB (access.mono (fun p hp ↦ h ⟨p,hp⟩) A.property))
    (Split.translate (d.pivot A) 0 (d.label A x)).trans
      (Split.translate j (d.label A x) 0)

omit [DecidablePred auth] in
theorem hide_extra (access : Access auth) (B : Finset P) (hB : ¬auth B) (x : D.Row)
    (z : d.Seed) (p : B) (A : {A : Finset P // auth A}) :
    d.extra (fun A ↦ (d.hide access B hB x z A).val) p.val A =
      d.extra (d.splits x z) p.val A := by
  unfold extra
  split
  · rename_i hp
    unfold hide
    dsimp only [Equiv.piCongrRight_apply, Equiv.trans_apply]
    apply Split.translate_apply_of_ne
    intro e
    have h := Classical.choose_spec (show ∃ p : A.val, p.val ∉ B by
      by_contra! h
      exact hB (access.mono (fun p hp ↦ h ⟨p,hp⟩) A.property))
    exact h (congrArg Subtype.val e ▸ p.property)
  · rfl

/-- A forbidden view is equivalent in law to the raw view together with a
function of a uniform independent seed. -/
theorem hidden_margin {T : Type} [DecidableEq T] (access : Access auth) (B : Finset P) (hB : ¬auth B)
    {K : ℕ} (μ : FiniteLaw D.Row) (g : D.Alphabet none → Fin K)
    (f : D.Row → T) (t : T) (v : (p : B) → (d.scheme μ g).Alphabet p.val) :
    margin (fun x : D.Row × d.Seed ↦ (f x.1, (d.scheme μ g).observe B x)) (d.joint μ).prob (t,v) =
      margin (fun x ↦ (f x, shareView D B x)) μ.prob (t, fun p ↦ (v p).1) *
      ((∑ z : d.Seed, if (fun p : B ↦ d.extra (fun A ↦ (z A).val) p.val) =
        (fun p ↦ (v p).2) then (1 : ℝ) else 0) / Fintype.card d.Seed) := by
  classical
  unfold margin
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  let raw : Prop := (f x, shareView D B x) = (t, fun p ↦ (v p).1)
  let ext (z : d.Seed) : Prop := (fun p : B ↦ d.extra (fun A ↦ (z A).val) p.val) = (fun p ↦ (v p).2)
  have eq (z : d.Seed) : (f x, (d.scheme μ g).observe B (x,z)) = (t,v) ↔
      raw ∧ ext (d.hide access B hB x z) := by

    simp only [Prod.mk.injEq, raw, ext]
    rw [and_assoc]
    apply and_congr_right'
    constructor
    · intro h
      refine ⟨funext fun p ↦ congrArg Prod.fst (congrFun h p), funext fun p ↦ ?_⟩
      funext A
      rw [d.hide_extra]
      exact congrFun (congrArg Prod.snd (congrFun h p)) A
    · rintro ⟨h₁,h₂⟩
      funext p
      refine Prod.ext (congrFun h₁ p) (funext fun A ↦ ?_)
      change d.extra (d.splits x z) p.val A = _
      rw [← d.hide_extra access B hB x z p A]
      exact congrFun (congrFun h₂ p) A
  simp only [eq, joint]
  let e := d.hide access B hB x
  change (∑ z : d.Seed, if raw ∧ ext (e z) then _ else _) =
    (if raw then μ.prob x else 0) * ((∑ z : d.Seed, if ext z then (1 : ℝ) else 0) / _)
  rw [e.sum_comp (fun z ↦ if raw ∧ ext z then μ.prob x / (Fintype.card d.Seed : ℝ) else 0)]
  by_cases h : raw
  · simp only [h, true_and, ite_true]
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    by_cases h' : ext z <;> simp only [h', ite_true, ite_false] <;> ring
  · simp only [h, false_and, ite_false, Finset.sum_const_zero, zero_mul]

theorem privacy {K : ℕ} (access : Access auth) (B : Finset P) (hB : ¬auth B)
    (μ : FiniteLaw D.Row) (g : D.Alphabet none → Fin K)
    (h : ∀ s v,
      margin (fun x ↦ (g (D.coordinate none x), shareView D B x)) μ.prob (s,v) =
        margin (g ∘ D.coordinate none) μ.prob s * margin (shareView D B) μ.prob v)
    (s : Fin K) (v : (p : B) → (d.scheme μ g).Alphabet p.val) :
    margin (fun x ↦ ((d.scheme μ g).secret x, (d.scheme μ g).observe B x))
      (d.scheme μ g).law.prob (s,v) =
      margin (d.scheme μ g).secret (d.scheme μ g).law.prob s *
        margin ((d.scheme μ g).observe B) (d.scheme μ g).law.prob v := by
  have view := d.hidden_margin access B hB μ g (fun _ ↦ ()) () v
  have unit_margin {A V : Type} [Fintype A] [DecidableEq V] (f : A → V) (q : A → ℝ) (v : V) :
      margin (fun x ↦ ((), f x)) q ((), v) = margin f q v := by simp [margin]
  simp only [unit_margin] at view
  change margin (fun x ↦ ((g ∘ D.coordinate none) x.1, (d.scheme μ g).observe B x))
    (d.joint μ).prob (s,v) = margin (fun x ↦ (g ∘ D.coordinate none) x.1)
    (d.joint μ).prob s * margin ((d.scheme μ g).observe B) (d.joint μ).prob v
  rw [d.hidden_margin access B hB, d.joint_margin, view]
  simp only [Function.comp_apply]
  rw [h, mul_assoc]

end SplitData
end
end Sharing
