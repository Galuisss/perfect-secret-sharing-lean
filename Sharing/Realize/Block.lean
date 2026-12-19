import Sharing.Realize.Estimates

open CsirmazAudit Real Finset Filter
open scoped BigOperators

namespace Sharing
noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P]
variable {auth : Finset P → Prop} [DecidablePred auth]

private theorem assignment_card {D : ObservationLaw (Option P)} (access : Access auth)
    (flat : Flat D) (m : ℕ) :
    (Fintype.card (blockSplits access flat m).Assignments : ℝ) =
      exp (m * ∑ A : {A : Finset P // auth A}, (A.val.card : ℝ) * cond D.profile A.val) := by
  classical
  change (Fintype.card ((A : {A : Finset P // auth A}) → ↥A.val → Fin (listSize D A.val ^ m)) : ℝ) = _
  rw [Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_prod,
    Nat.cast_pow, listSize_cast flat, ← exp_nat_mul, ← exp_sum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro A _
  ring

set_option maxHeartbeats 350000 in

theorem realize_block (access : Access auth) (D : ObservationLaw (Option P)) (flat : Flat D)
    (m K : ℕ) (hK : 2 ≤ K) (g : (Fin m → D.Alphabet none) → Fin K)
    (ν : FiniteLaw (Fin m → D.Row))
    (balanced : Balanced D.law (D.coordinate none)
      (fun B : {A : Finset P // ¬auth A} ↦ D.restrict (B.val.image some)) g ν)
    (hrat : RationalLaw ν)
    (close : ∀ y, |ν.prob y - blockMass D.law m y| ≤ (1/2) * blockMass D.law m y) :
    ∃ S : FiniteScheme P, S.perfect auth ∧ S.k = K ∧
      (∀ s, margin S.secret S.law.prob s = 1 / (S.k : ℝ)) ∧ RationalLaw S.law ∧
      ∀ C, (∀ x, margin (S.observations.restrict C) S.law.prob (S.observations.restrict C x) ≤
        exp (-(m * (D.profile C - D.profile {none}) + log (K : ℝ) - log 3))) ∧
        log (Nat.card (Set.range (S.observations.restrict C))) ≤
          m * (D.profile C + ∑ A : {A : Finset P // auth A}, (A.val.card : ℝ) * cond D.profile A.val) := by
  classical
  let B0 : {A : Finset P // ¬auth A} := ⟨∅, access.empty⟩
  let U (B : {A : Finset P // ¬auth A}) := wordMap m (D.restrict (B.val.image some))
  let X := (block D m).coordinate none
  let x := g ∘ X
  let d : SplitData (block D m) auth := blockSplits access flat m
  let S : FiniteScheme P := d.scheme ν g
  have Kpos : (0 : ℝ) < K := by positivity
  have kpos : 0 < K := by omega
  have base_unif (a : Fin K) : margin x ν.prob a = 1 / (K : ℝ) := by
    rw [← margin_joint_sum' x (U B0)]
    have e (u) : margin (fun r ↦ (x r, U B0 r)) ν.prob (a,u) =
        margin (U B0) (block D m).law.prob u / (K : ℝ) := balanced B0 a u
    simp only [e, ← Finset.sum_div, margin_total, (block D m).law.total]
  have base_view (B : {A : Finset P // ¬auth A}) (u) :
      margin (U B) ν.prob u = margin (U B) (block D m).law.prob u := by
    rw [← margin_joint_sum x (U B) ν.prob u]
    have e (a) : margin (fun r ↦ (x r, U B r)) ν.prob (a,u) =
        margin (U B) (block D m).law.prob u / (K : ℝ) := balanced B a u
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ Kpos.ne']
  have independence (B : Finset P) (hB : ¬auth B) (a : Fin K)
      (v : (p : B) → (block D m).Alphabet (some p.val)) :
      margin (fun r ↦ (x r, shareView (block D m) B r)) ν.prob (a,v) =
        margin x ν.prob a * margin (shareView (block D m) B) ν.prob v := by
    by_cases hv : v ∈ Set.range (shareView (block D m) B)
    · obtain ⟨r, rfl⟩ := hv
      let i : {A : Finset P // ¬auth A} := ⟨B,hB⟩
      have e (t : (block D m).Row) :
          shareView (block D m) B t = shareView (block D m) B r ↔ U i t = U i r :=
        (eq_restrict_some B t r).symm.trans (restrict_block_eq (B.image some) t r)
      have eq₁ : margin (fun t ↦ (x t, shareView (block D m) B t)) ν.prob (a,shareView (block D m) B r) =
          margin (fun t ↦ (x t, U i t)) ν.prob (a,U i r) := by
        unfold margin
        apply Finset.sum_congr rfl
        intro t _
        simp only [Prod.mk.injEq, e]
      have eq₂ : margin (shareView (block D m) B) ν.prob (shareView (block D m) B r) =
          margin (U i) ν.prob (U i r) := by
        unfold margin
        exact Finset.sum_congr rfl fun t _ ↦ if_congr (e t) rfl rfl
      have bal' : margin (fun t ↦ (x t, U i t)) ν.prob (a,U i r) =
          margin (U i) (block D m).law.prob (U i r) / (K : ℝ) := balanced i a (U i r)
      rw [eq₁, eq₂, bal', base_unif, base_view, div_eq_mul_inv, one_div, mul_comm]
    · rw [margin_eq_zero_of_not_range _ _ hv, mul_zero]
      exact margin_eq_zero_of_not_range _ _ fun ⟨r,e⟩ ↦ hv ⟨r, congrArg Prod.snd e⟩
  have scheme_unif : ∀ s, margin S.secret S.law.prob s = 1 / (S.k : ℝ) := by
    intro s
    exact (d.joint_margin ν x s).trans (base_unif s)
  refine ⟨S, ⟨hK, ?_, ?_⟩, rfl, scheme_unif, d.joint_rational ν hrat, ?_⟩
  · intro A hA
    obtain ⟨decode, works⟩ := d.recovery kpos ν g A hA
    exact ⟨decode, fun r _ ↦ works r⟩
  · intro B hB
    exact d.privacy access B hB ν g (independence B hB)
  · have rowUp (r) : ν.prob r ≤ (3/2) * blockMass D.law m r := by
      have h := (abs_le.mp (close r)).2
      linarith
    have rowLow (r) : (1/2) * blockMass D.law m r ≤ ν.prob r := by
      have h := (abs_le.mp (close r)).1
      linarith
    intro C
    constructor
    · intro r
      let a := (3/2) * exp (-(m * D.profile C))
      let b := (1/2) * exp (-(m * D.profile {none}))
      have upper (t : (block D m).Row) : margin ((block D m).restrict C) ν.prob ((block D m).restrict C t) ≤ a := by
        calc
          _ ≤ margin ((block D m).restrict C) (fun r ↦ (3/2) * (block D m).law.prob r)
              ((block D m).restrict C t) := margin_mono_mass _ rowUp _
          _ = _ := by rw [margin_const_mul, margin_block_flat flat]
      have lower (t : (block D m).Row) : b ≤ margin X ν.prob (X t) := by
        have e : margin X ν.prob (X t) =
            margin ((block D m).restrict {none}) ν.prob ((block D m).restrict {none} t) := by
          unfold margin
          exact Finset.sum_congr rfl fun s _ ↦ if_congr (eq_restrict_singleton s t).symm rfl rfl
        rw [e]
        calc
          b = margin ((block D m).restrict {none}) (fun r ↦ (1/2) * (block D m).law.prob r)
              ((block D m).restrict {none} t) := by rw [margin_const_mul, margin_block_flat flat]
          _ ≤ _ := margin_mono_mass _ rowLow _
      calc
        _ ≤ _ := d.margin_le_recolor ν g C r
        _ ≤ (a / b) * (1 / (K : ℝ)) := recolor_margin_bound (D := block D m) ν g C r.1 a b
          (by dsimp [a]; positivity) (by dsimp [b]; positivity) upper lower base_unif
        _ = (exp (-(m * D.profile C)) / exp (-(m * D.profile {none}))) * (3 / (K : ℝ)) := by
          dsimp [a,b]
          ring
        _ = _ := calc
          _ = exp (-(m * D.profile C) - -(m * D.profile {none})) * exp (log 3 - log (K : ℝ)) := by
            rw [exp_sub, exp_sub, exp_log (by norm_num : (0 : ℝ) < 3), exp_log Kpos]
          _ = _ := by rw [← exp_add]; congr 1; ring
    · have c : (Nat.card (Set.range (S.observations.restrict C)) : ℝ) ≤
          (Nat.card (Set.range ((block D m).restrict C)) : ℝ) * Fintype.card d.Assignments := by
        rw [← Nat.cast_mul, Nat.cast_le]
        exact d.range_card_le ν g C
      have old : (Nat.card (Set.range ((block D m).restrict C)) : ℝ) ≤ exp (m * D.profile C) := by
        have c' : (Nat.card (Set.range ((block D m).restrict C)) : ℝ) ≤
            (Nat.card (Set.range (D.restrict C)) : ℝ) ^ m := by
          rw [← Nat.cast_pow, Nat.cast_le]
          exact block_card_le (D := D) m C
        simpa only [range_card_flat flat, ← exp_nat_mul] using c'
      have h := c.trans (mul_le_mul_of_nonneg_right old (Nat.cast_nonneg _))
      have hcost : (Fintype.card d.Assignments : ℝ) = _ := assignment_card access flat m
      rw [hcost, ← exp_add, ← mul_add] at h
      have row_exists : Nonempty S.Outcome := by
        by_contra! h
        let : IsEmpty S.Outcome := h
        have ht := S.law.total
        rw [Finset.univ_eq_empty, Finset.sum_empty] at ht
        exact zero_ne_one ht
      let : Nonempty (Set.range (S.observations.restrict C)) :=
        (Set.range_nonempty _).to_subtype
      exact (log_le_log (Nat.cast_pos.mpr Nat.card_pos) h).trans_eq (log_exp _)

end
end Sharing
