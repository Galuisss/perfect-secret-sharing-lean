import Sharing.Nine.Ideal

open Finset

namespace Sharing.Nine

abbrev Intervals := (ℕ → ℤ) × (ℕ → ℤ)

def Intervals.Sound (s : Intervals) (h : Finset E → ℝ) : Prop :=
  ∀ a, (s.1 a : ℝ) ≤ h (maskSet 10 a) ∧ h (maskSet 10 a) ≤ (s.2 a : ℝ)

def Intervals.lower (s : Intervals) (a : ℕ) (v : ℤ) : Intervals :=
  (Function.update s.1 a v, s.2)

def Intervals.upper (s : Intervals) (a : ℕ) (v : ℤ) : Intervals :=
  (s.1, Function.update s.2 a v)

theorem Intervals.lower_sound {s : Intervals} {h : Finset E → ℝ} (hs : s.Sound h)
    {a : ℕ} {v : ℤ} (hv : (v : ℝ) ≤ h (maskSet 10 a)) : (s.lower a v).Sound h := by
  intro b
  refine ⟨?_,(hs b).2⟩
  by_cases he : b = a
  · subst b
    simpa [Intervals.lower] using hv
  · simpa [Intervals.lower, Function.update_of_ne he] using (hs b).1

theorem Intervals.upper_sound {s : Intervals} {h : Finset E → ℝ} (hs : s.Sound h)
    {a : ℕ} {v : ℤ} (hv : h (maskSet 10 a) ≤ (v : ℝ)) : (s.upper a v).Sound h := by
  intro b
  refine ⟨(hs b).1,?_⟩
  by_cases he : b = a
  · subst b
    simpa [Intervals.upper] using hv
  · simpa [Intervals.upper, Function.update_of_ne he] using (hs b).2

inductive BoundStep where
  | monoLower (a b : ℕ)
  | monoUpper (a b : ℕ)
  | portLower (a : ℕ)
  | portUpper (a : ℕ)
  | portLowerOld (a : ℕ)
  | portUpperOld (a : ℕ)
  | subLower (a b : ℕ)
  | subUpperInter (a b : ℕ)
  | subUpperUnion (a b : ℕ)

def rankNGap (a : ℕ) : ℤ :=
  (rankN (maskSet 10 (a ||| dealerMask)) : ℤ) - rankN (maskSet 10 a)

def BoundStep.next (r : BoundStep) (s : Intervals) : Intervals :=
  match r with
  | .monoLower a b => s.lower b (s.1 a)
  | .monoUpper a b => s.upper a (s.2 b)
  | .portLower a => s.lower (a ||| dealerMask) (s.1 a + rankNGap a)
  | .portUpper a => s.upper (a ||| dealerMask) (s.2 a + rankNGap a)
  | .portLowerOld a => s.lower a (s.1 (a ||| dealerMask) - rankNGap a)
  | .portUpperOld a => s.upper a (s.2 (a ||| dealerMask) - rankNGap a)
  | .subLower a b => s.lower a (s.1 (a &&& b) + s.1 (a ||| b) - s.2 b)
  | .subUpperInter a b => s.upper (a &&& b) (s.2 a + s.2 b - s.1 (a ||| b))
  | .subUpperUnion a b => s.upper (a ||| b) (s.2 a + s.2 b - s.1 (a &&& b))

def BoundStep.Valid : BoundStep → Prop
  | .monoLower a b | .monoUpper a b => maskSubset a b
  | .portLower a | .portUpper a | .portLowerOld a | .portUpperOld a => a &&& dealerMask = 0
  | _ => True

instance (r : BoundStep) : Decidable r.Valid := by
  cases r <;> unfold BoundStep.Valid <;> infer_instance

private theorem mask_port {h : Finset E → ℝ} (hh : IdealPort h) {a : ℕ}
    (ha : a &&& dealerMask = 0) :
    h (maskSet 10 (a ||| dealerMask)) - h (maskSet 10 a) = rankNGap a := by
  have hd : dealerMask = 2^dealer.val := rfl
  have he := congrArg (maskSet 10) ha
  rw [maskSet_and, hd, maskSet_single, maskSet_zero] at he
  have hs : dealer ∉ maskSet 10 a := by
    intro hm
    have : dealer ∈ maskSet 10 a ∩ {dealer} := Finset.mem_inter.mpr ⟨hm, by simp⟩
    rw [he] at this
    exact Finset.notMem_empty _ this
  simp only [rankNGap, Int.cast_sub, Int.cast_natCast, maskSet_or, hd, maskSet_single]
  rw [Finset.union_comm _ {dealer}, Finset.singleton_union]
  exact hh.port _ hs

private theorem mask_submod {h : Finset E → ℝ} (hh : IdealPort h) (a b : ℕ) :
    h (maskSet 10 (a ||| b)) + h (maskSet 10 (a &&& b)) ≤
      h (maskSet 10 a) + h (maskSet 10 b) := by
  simpa using cone_submod hh.cone (maskSet 10 a) (maskSet 10 b)

theorem BoundStep.sound {h : Finset E → ℝ} (hh : IdealPort h) {s : Intervals} (hs : s.Sound h)
    (r : BoundStep) (hr : r.Valid) : (r.next s).Sound h := by
  cases r with
  | monoLower a b =>
    exact Intervals.lower_sound hs ((hs a).1.trans (cone_mono hh.cone (maskSubset_sets hr)))
  | monoUpper a b =>
    exact Intervals.upper_sound hs ((cone_mono hh.cone (maskSubset_sets hr)).trans (hs b).2)
  | portLower a =>
    apply Intervals.lower_sound hs
    push_cast
    linarith [mask_port hh hr, (hs a).1]
  | portUpper a =>
    apply Intervals.upper_sound hs
    push_cast
    linarith [mask_port hh hr, (hs a).2]
  | portLowerOld a =>
    apply Intervals.lower_sound hs
    push_cast
    linarith [mask_port hh hr, (hs (a ||| dealerMask)).1]
  | portUpperOld a =>
    apply Intervals.upper_sound hs
    push_cast
    linarith [mask_port hh hr, (hs (a ||| dealerMask)).2]
  | subLower a b =>
    apply Intervals.lower_sound hs
    push_cast
    linarith [mask_submod hh a b, (hs (a ||| b)).1, (hs (a &&& b)).1, (hs b).2]
  | subUpperInter a b =>
    apply Intervals.upper_sound hs
    push_cast
    linarith [mask_submod hh a b, (hs (a ||| b)).1, (hs a).2, (hs b).2]
  | subUpperUnion a b =>
    apply Intervals.upper_sound hs
    push_cast
    linarith [mask_submod hh a b, (hs (a &&& b)).1, (hs a).2, (hs b).2]

theorem runBoundSteps {h : Finset E → ℝ} (hh : IdealPort h)
    (l : List BoundStep) (hv : ∀ r ∈ l, r.Valid) {s : Intervals} (hs : s.Sound h) :
    (l.foldl (fun t r => r.next t) s).Sound h := by
  induction l generalizing s with
  | nil => exact hs
  | cons r l ih =>
    exact ih (fun q hq => hv q (List.mem_cons_of_mem _ hq))
      (r.sound hh hs (hv r List.mem_cons_self))

end Sharing.Nine
