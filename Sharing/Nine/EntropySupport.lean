import Sharing.Nine.Copy

/-! Recoverability and full product supports from equalities of finite entropies. -/
open CsirmazAudit Finset Real

namespace Sharing.Nine

variable {Ω A B : Type} [Fintype Ω] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B]

noncomputable section

omit [Fintype A] in
theorem margin_pos_of_row (p : FiniteLaw Ω) (f : Ω → A) {x : Ω} (hp : 0 < p.prob x) :
    0 < margin f p.prob (f x) := by
  refine hp.trans_le ?_
  unfold margin
  simpa using Finset.single_le_sum
    (f := fun x' => if f x' = f x then p.prob x' else 0)
    (fun x' _ => by split <;> simp [p.nonneg]) (Finset.mem_univ x)

omit [Fintype A] in
theorem exists_row_of_margin_pos (p : FiniteLaw Ω) (f : Ω → A) {a : A}
    (hp : 0 < margin f p.prob a) : ∃ x, 0 < p.prob x ∧ f x = a := by
  by_contra! hn
  have hz : margin f p.prob a = 0 := by
    unfold margin
    apply Finset.sum_eq_zero
    intro x _
    by_cases he : f x = a
    · rw [ite_eq_left he]
      exact le_antisymm (not_lt.mp (fun hx => hn x hx he)) (p.nonneg x)
    · simp [he]
  linarith

omit [DecidableEq A] in
private theorem probability_zero_else_one (p : FiniteLaw A) (he : entropy p.prob = 0)
    {a : A} (ha : 0 < p.prob a) : p.prob a = 1 := by
  have hterm : negMulLog (p.prob a) ≤ entropy p.prob := by
    exact Finset.single_le_sum (fun b _ => negMulLog_nonneg (p.nonneg b) (p.prob_le_one b))
      (Finset.mem_univ _)
  by_contra h
  have hp := log_neg ha (lt_of_le_of_ne (p.prob_le_one a) h)
  rw [he, negMulLog] at hterm
  linarith [mul_pos ha (neg_pos.mpr hp)]

private theorem probability_one_unique (p : FiniteLaw A) {a b : A}
    (ha : p.prob a = 1) (hb : p.prob b = 1) : a = b := by
  by_contra h
  have hs := Finset.sum_erase_add Finset.univ p.prob (Finset.mem_univ a)
  rw [p.total, ha] at hs
  have hb' : b ∈ (Finset.univ : Finset A).erase a :=
    Finset.mem_erase.mpr ⟨fun e => h e.symm,Finset.mem_univ _⟩
  linarith [Finset.single_le_sum (fun x _ => p.nonneg x) hb']

theorem determined_on_support (p : FiniteLaw Ω) (f : Ω → A) (g : Ω → B)
    (he : entropy (margin (fun x => (g x, f x)) p.prob) = entropy (margin f p.prob))
    {x y : Ω} (hx : 0 < p.prob x) (hy : 0 < p.prob y) (hxy : f x = f y) : g x = g y := by
  let c := f x
  have hc : 0 < margin f p.prob c := margin_pos_of_row p f hx
  have hterm :
      margin f p.prob c * entropy (margin g (p.condition f c).prob) ≤
        ∑ a, margin f p.prob a * entropy (margin g (p.condition f a).prob) := by
    apply Finset.single_le_sum (f := fun a => margin f p.prob a *
      entropy (margin g (p.condition f a).prob)) _ (Finset.mem_univ c)
    intro a _
    exact mul_nonneg ((pushLaw f p).nonneg a)
      (entropy_nonnegative (pushLaw g (p.condition f a)))
  rw [entropy_chain] at he
  have hz : entropy (margin g (p.condition f c).prob) = 0 := by
    apply le_antisymm _ (entropy_nonnegative (pushLaw g (p.condition f c)))
    change entropy (margin g (p.condition f c).prob) ≤ 0
    have hs : (∑ a, margin f p.prob a * entropy (margin g (p.condition f a).prob)) = 0 :=
      by linarith only [he]
    rw [hs] at hterm
    exact nonpos_of_mul_nonpos_right hterm hc
  have hcond (z : Ω) (hz : 0 < p.prob z) (hcz : f z = c) :
      0 < (p.condition f c).prob z := by
    unfold FiniteLaw.condition
    rw [dite_eq_right hc.ne']
    exact div_pos (by simpa [hcz] using hz) hc
  let q := pushLaw g (p.condition f c)
  exact probability_one_unique q
    (probability_zero_else_one q hz (margin_pos_of_row _ _ (hcond x hx rfl)))
    (probability_zero_else_one q hz (margin_pos_of_row _ _ (hcond y hy hxy.symm)))

private theorem margin_pos_support_bound {T V : Type} [Fintype T] [DecidableEq V]
    (p : FiniteLaw T) (f : T → V) (x : T) : p.prob x ≤ margin f p.prob (f x) := by
  unfold margin
  simpa using Finset.single_le_sum (f := fun y => if f y = f x then p.prob y else 0)
    (fun y _ => by split <;> simp [p.nonneg]) (Finset.mem_univ x)

private theorem sum_margin_mul {T V : Type} [Fintype T] [Fintype V] [DecidableEq V]
    (f : T → V) (p : T → ℝ) (w : V → ℝ) :
    (∑ a, margin f p a * w a) = ∑ x, p x * w (f x) := by
  unfold margin
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem full_pair_support (p : FiniteLaw Ω) (f : Ω → A) (g : Ω → B)
    (he : entropy (margin (fun x => (f x, g x)) p.prob) =
        entropy (margin f p.prob) + entropy (margin g p.prob))
    {a : A} {b : B} (ha : 0 < margin f p.prob a) (hb : 0 < margin g p.prob b) :
    ∃ x, 0 < p.prob x ∧ f x = a ∧ g x = b := by
  let P := pushLaw (fun x => (f x,g x)) p
  let u := pushLaw f p
  let v := pushLaw g p
  let Q := u.prod v
  have hfst : margin Prod.fst P.prob = u.prob := by
    change margin Prod.fst (margin (fun x => (f x,g x)) p.prob) = margin f p.prob
    rw [margin_comp]
    rfl
  have hsnd : margin Prod.snd P.prob = v.prob := by
    change margin Prod.snd (margin (fun x => (f x,g x)) p.prob) = margin g p.prob
    rw [margin_comp]
    rfl
  have hle (z : A × B) : P.prob z ≤ u.prob z.1 ∧ P.prob z ≤ v.prob z.2 := by
    constructor
    · rw [← hfst]
      exact (margin_pos_support_bound P Prod.fst z)
    · rw [← hsnd]
      exact (margin_pos_support_bound P Prod.snd z)
  have hQ (z : A × B) (hz : 0 < P.prob z) : 0 < Q.prob z :=
    mul_pos (hz.trans_le (hle z).1) (hz.trans_le (hle z).2)
  let gap (z : A × B) :=
    Q.prob z - P.prob z - P.prob z * (log (Q.prob z) - log (P.prob z))
  have gap_nonneg (z : A × B) : 0 ≤ gap z := by
    rcases eq_or_lt_of_le (P.nonneg z) with h0 | hp
    · simp [gap, ← h0, Q.nonneg]
    · have hq := hQ z hp
      have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hq hp)) hp.le
      rw [log_div hq.ne' hp.ne'] at h
      have e : P.prob z * (Q.prob z / P.prob z - 1) = Q.prob z - P.prob z := by
        field_simp
      rw [e] at h
      exact sub_nonneg.mpr h
  have hs (z : A × B) :
      P.prob z * (log (Q.prob z) - log (P.prob z)) =
        P.prob z * log (u.prob z.1) + P.prob z * log (v.prob z.2) + negMulLog (P.prob z) := by
    rcases eq_or_lt_of_le (P.nonneg z) with h0 | hp
    · simp [← h0]
    · change P.prob z * (log (u.prob z.1 * v.prob z.2) - _) = _
      rw [log_mul (hp.trans_le (hle z).1).ne' (hp.trans_le (hle z).2).ne']
      unfold negMulLog
      ring
  have hu : (∑ z, P.prob z * log (u.prob z.1)) = -entropy u.prob := by
    rw [← sum_margin_mul Prod.fst P.prob (fun a => log (u.prob a)), hfst, entropy, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    simp [negMulLog]
  have hv : (∑ z, P.prob z * log (v.prob z.2)) = -entropy v.prob := by
    rw [← sum_margin_mul Prod.snd P.prob (fun b => log (v.prob b)), hsnd, entropy, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    simp [negMulLog]
  have hsum : ∑ z, gap z = 0 := by
    change entropy P.prob = entropy u.prob + entropy v.prob at he
    simp only [gap, Finset.sum_sub_distrib, hs, Finset.sum_add_distrib,
      hu, hv, Q.total, P.total]
    change 1 - 1 - (-entropy u.prob + -entropy v.prob + entropy P.prob) = 0
    rw [he]
    ring
  have hp : 0 < P.prob (a,b) := by
    by_contra! h
    have hz := le_antisymm h (P.nonneg (a,b))
    have hg := Finset.single_le_sum (fun z _ => gap_nonneg z) (Finset.mem_univ (a,b))
    rw [hsum] at hg
    have hp : 0 < Q.prob (a,b) := mul_pos ha hb
    simp [gap, hz] at hg
    exact (not_lt_of_ge hg) hp
  obtain ⟨x,hx,hx'⟩ := exists_row_of_margin_pos p (fun x => (f x,g x)) hp
  exact ⟨x,hx,congrArg Prod.fst hx',congrArg Prod.snd hx'⟩

end
end Sharing.Nine
