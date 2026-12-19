import Sharing.Realize.FlatCount
import UniformTypes
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic

open CsirmazAudit Real Finset Filter
open scoped BigOperators Matrix

namespace Sharing.Five
noncomputable section

abbrev Players := Fin 5

def generatedAccess (sets : Finset (Finset Players)) (A : Finset Players) : Prop :=
  ∃ B ∈ sets, B ⊆ A

instance (sets : Finset (Finset Players)) : DecidablePred (generatedAccess sets) :=
  fun _ ↦ Finset.decidableExistsAndFinset

theorem generatedAccess_valid (sets : Finset (Finset Players)) (h₁ : sets.Nonempty)
    (h₂ : ∅ ∉ sets) : Access (generatedAccess sets) where
  mono := by
    intro A B h
    rintro ⟨C,hC,sub⟩
    exact ⟨C,hC,sub.trans h⟩
  full := by obtain ⟨C,hC⟩ := h₁; exact ⟨C,hC,Finset.subset_univ _⟩
  empty := by rintro ⟨C,hC,sub⟩; exact h₂ ((Finset.subset_empty.mp sub) ▸ hC)

variable {q d : ℕ} [NeZero q]

abbrev Vec (q d : ℕ) := Fin (d + 1) → ZMod q

def basis (q d : ℕ) : Vec q d := fun i ↦ if i = 0 then 1 else 0

abbrev MatrixRows (q d : ℕ) := Players → List (Vec q d)

variable (rows : MatrixRows q d)

def form (p : Players) (j : Fin ((rows p).length)) : Vec q d := (rows p).get j

def weighted (A : Finset Players) (coeff : Players → List (ZMod q)) : Vec q d :=
  ∑ p : A, ∑ j : Fin (rows p.val).length, (coeff p.val).getD j.val 0 • form rows p.val j

abbrev linearScheme : FiniteScheme Players where
  Outcome := Vec q d
  finiteOutcome := inferInstance
  k := q
  law := uniformLaw _
  secret r := (ZMod.finEquiv q).symm (r 0)
  Alphabet p := Fin ((rows p).length) → ZMod q
  finiteAlphabet _ := inferInstance
  decidableAlphabet _ := inferInstance
  share p r j := form rows p j ⬝ᵥ r

theorem recovery_on (A : Finset Players) (coeff : Players → List (ZMod q))
    (hcoeff : weighted rows A coeff = basis q d) :
    ∃ dec : ((p : A) → (linearScheme rows).Alphabet p.val) → Fin q,
      ∀ r, dec ((linearScheme rows).observe A r) = (linearScheme rows).secret r := by
  classical
  refine ⟨fun v ↦ (ZMod.finEquiv q).symm
    (∑ p : A, ∑ j : Fin (rows p.val).length, (coeff p.val).getD j.val 0 * v p j), ?_⟩
  intro r
  apply congrArg (ZMod.finEquiv q).symm
  have eq : weighted rows A coeff ⬝ᵥ r = r 0 := by
    rw [hcoeff]
    simp [basis, dotProduct]
  rw [weighted, sum_dotProduct] at eq
  simpa only [FiniteScheme.observe, linearScheme, sum_dotProduct, smul_dotProduct, smul_eq_mul] using eq

theorem joint_same (B : Finset Players) (w : Vec q d) (hw : w 0 = 1)
    (hide : ∀ p ∈ B, ∀ j : Fin (rows p).length, form rows p j ⬝ᵥ w = 0)
    (s t : Fin q) (v : (p : B) → (linearScheme rows).Alphabet p.val) :
    margin (fun r ↦ ((linearScheme rows).secret r, (linearScheme rows).observe B r))
        (linearScheme rows).law.prob (s,v) =
      margin (fun r ↦ ((linearScheme rows).secret r, (linearScheme rows).observe B r))
        (linearScheme rows).law.prob (t,v) := by
  let D := linearScheme rows
  let c : ZMod q := ZMod.finEquiv q t - ZMod.finEquiv q s
  let e : Vec q d ≃ Vec q d := Equiv.addRight (c • w)
  let f (s : Fin q) (r : Vec q d) := if (D.secret r, D.observe B r) = (s,v) then D.law.prob r else 0
  change ∑ r, f s r = ∑ r, f t r
  rw [← e.sum_comp (f t)]
  apply Finset.sum_congr rfl
  intro r _
  have ev : D.observe B (e r) = D.observe B r := by
    funext p j
    change form rows p.val j ⬝ᵥ (r + c • w) = _
    rw [dotProduct_add, dotProduct_smul, hide p.val p.property, smul_zero, add_zero]
    rfl
  have es : D.secret (e r) = t ↔ D.secret r = s := by
    let E : Fin q ≃ ZMod q := (ZMod.finEquiv q).toEquiv
    change E.symm ((r + c • w) 0) = t ↔ E.symm (r 0) = s
    rw [E.symm_apply_eq, E.symm_apply_eq, Pi.add_apply, Pi.smul_apply, hw, smul_eq_mul, mul_one]
    dsimp [c]
    constructor
    · intro h
      exact add_right_cancel (h.trans (show ZMod.finEquiv q t =
        ZMod.finEquiv q s + (ZMod.finEquiv q t - ZMod.finEquiv q s) by abel))
    · intro h
      rw [h]
      change (ZMod.finEquiv q) s + ((ZMod.finEquiv q) t - (ZMod.finEquiv q) s) = (ZMod.finEquiv q) t
      abel
  have hprob : D.law.prob r = D.law.prob (e r) := rfl
  simp only [f, Prod.mk.injEq, ev, es, hprob]

theorem secret_uniform (s : Fin q) :
    margin (linearScheme rows).secret (linearScheme rows).law.prob s = 1 / (q : ℝ) := by
  let D := linearScheme rows
  have h (t : Fin q) : margin D.secret D.law.prob t = margin D.secret D.law.prob s := by
    let v : (p : (∅ : Finset Players)) → D.Alphabet p.val := fun p ↦ (Finset.notMem_empty _ p.property).elim
    have j := joint_same rows ∅ (basis q d) (ite_eq_left rfl) (by simp) t s v
    have e (a : Fin q) :
        margin (fun r ↦ (D.secret r,D.observe ∅ r)) D.law.prob (a,v) = margin D.secret D.law.prob a := by
      unfold margin
      apply Finset.sum_congr rfl
      intro r _
      have h : D.observe ∅ r = v := funext fun p ↦ (Finset.notMem_empty _ p.property).elim
      exact if_congr ⟨fun ht ↦ congrArg Prod.fst ht, fun ht ↦ Prod.ext ht h⟩ rfl rfl
    exact (e t).symm.trans (j.trans (e s))
  have total : (∑ _t : Fin q, margin D.secret D.law.prob s) = 1 :=
    (Finset.sum_congr rfl (fun t _ ↦ (h t).symm)).trans ((margin_total D.secret D.law.prob).trans D.law.total)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne q))).mpr
  exact (mul_comm _ _).trans total

theorem privacy_on (B : Finset Players) (w : Vec q d) (hw : w 0 = 1)
    (hide : ∀ p ∈ B, ∀ j : Fin (rows p).length, form rows p j ⬝ᵥ w = 0)
    (s : Fin q) (v : (p : B) → (linearScheme rows).Alphabet p.val) :
    margin (fun r ↦ ((linearScheme rows).secret r, (linearScheme rows).observe B r))
        (linearScheme rows).law.prob (s,v) =
      margin (linearScheme rows).secret (linearScheme rows).law.prob s *
        margin ((linearScheme rows).observe B) (linearScheme rows).law.prob v := by
  let D := linearScheme rows
  have h : (∑ _t : Fin q, margin (fun r ↦ (D.secret r,D.observe B r)) D.law.prob (s,v)) =
      margin (D.observe B) D.law.prob v :=
    (Finset.sum_congr rfl (fun t _ ↦ joint_same rows B w hw hide s t v)).trans
      (margin_joint_sum D.secret (D.observe B) D.law.prob v)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [secret_uniform, ← h, one_div, ← mul_assoc, inv_mul_cancel₀ _, one_mul]
  exact Nat.cast_ne_zero.mpr (NeZero.ne q)

theorem profile_for_component (hq : 2 ≤ q) (minimal maximal : Finset (Finset Players))
    (cover : ∀ B, ¬generatedAccess minimal B → ∃ F ∈ maximal, B ⊆ F)
    (recover : ∀ A ∈ minimal, ∃ coeff, weighted rows A coeff = basis q d)
    (hide : ∀ F ∈ maximal, ∃ w : Vec q d, w 0 = 1 ∧
      ∀ p ∈ F, ∀ j : Fin (rows p).length, form rows p j ⬝ᵥ w = 0) :
    ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess minimal A then 0 else 1) ∧
      ∀ p, h {some p} ≤ (rows p).length := by
  classical
  let S := linearScheme rows
  have hperfect : S.perfect (generatedAccess minimal) := by
    refine ⟨hq, ?_, ?_⟩
    · rintro A ⟨B,hB,sub⟩
      obtain ⟨c,hc⟩ := recover B hB
      obtain ⟨dec, works⟩ := recovery_on rows B c hc
      exact ⟨fun v ↦ dec (fun p ↦ v ⟨p.val,sub p.property⟩), fun r _ ↦ works r⟩
    · intro B hB
      obtain ⟨F,hF,sub⟩ := cover B hB
      obtain ⟨w,hw,hv⟩ := hide F hF
      exact privacy_on rows B w hw fun p hp ↦ hv p (sub hp)
  have sec : S.secretEntropy = log (q : ℝ) := by
    change entropy (margin S.secret S.law.prob) = _
    rw [funext (secret_uniform rows)]
    exact entropy_uniform q (by omega)
  have qlog : 0 < log (q : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  let h (C : Finset (Option Players)) := S.observations.profile C / log (q : ℝ)
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · simpa only [h, div_eq_inv_mul] using
      (entropyApproximable_profile S.observations).smul_pos _ (inv_pos.mpr qlog)
  · change S.observations.profile {none} / log (q : ℝ) = _
    rw [S.observation_secret, sec, div_self qlog.ne']
  · intro A
    change S.observations.profile (insert none (A.image some)) / log (q : ℝ) -
      S.observations.profile (A.image some) / log (q : ℝ) = _
    rw [S.observation_access hperfect, sec]
    by_cases ha : generatedAccess minimal A <;>
      simp [ha, add_div, div_self qlog.ne']
  · intro p
    have bd := entropy_le_log_card (pushLaw (S.share p) S.law)
    change S.shareEntropy p ≤ log (Fintype.card (Fin (rows p).length → ZMod q)) at bd
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, log_pow] at bd
    change S.observations.profile {some p} / log (q : ℝ) ≤ (rows p).length
    rw [S.observation_share, div_le_iff₀ qlog]
    exact bd

end
end Sharing.Five
