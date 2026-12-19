import Sharing.Nine.Rank
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! Bitmask coordinates and the forms used in the nine-participant certificate. -/
open Finset CsirmazAudit

namespace Sharing.Nine

def maskSet (n : ℕ) (a : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => a.testBit i.val

@[simp] theorem maskSet_zero (n : ℕ) : maskSet n 0 = ∅ := by
  ext i
  simp [maskSet]

@[simp] theorem maskSet_or (n a b : ℕ) :
    maskSet n (a ||| b) = maskSet n a ∪ maskSet n b := by
  ext i
  simp [maskSet, Bool.or_eq_true]

@[simp] theorem maskSet_and (n a b : ℕ) :
    maskSet n (a &&& b) = maskSet n a ∩ maskSet n b := by
  ext i
  simp [maskSet, Bool.and_eq_true]

@[simp] theorem maskSet_single {n : ℕ} (i : Fin n) : maskSet n (2 ^ i.val) = {i} := by
  ext j
  simp [maskSet, Nat.testBit_two_pow, Fin.ext_iff, eq_comm]

def oldEmbedding : E ↪ Fin 21 := Fin.castLEEmb (by decide)

theorem maskSet_old (a : ℕ) (ha : a < 2^10) :
    (maskSet 10 a).map oldEmbedding = maskSet 21 a := by
  ext i
  by_cases hi : i.val < 10
  · let j : Fin 10 := ⟨i.val, hi⟩
    have he : oldEmbedding j = i := Fin.ext rfl
    rw [← he, Finset.mem_map']
    simp [maskSet, oldEmbedding]
  · have hbit : a.testBit i.val = false :=
      Nat.testBit_eq_false_of_lt (ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [maskSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, hbit,
      Bool.false_eq_true, iff_false]
    rintro ⟨j, _, rfl⟩
    exact hi j.isLt

inductive CertificateRow where
  | mono (a b : ℕ) (weight : ℤ)
  | submod (a b : ℕ) (weight : ℤ)
  | port (a : ℕ) (weight : ℤ)
  | ak (p mode : ℕ) (weight : ℤ)
  | triple (p : ℕ) (weight : ℤ)
  | copy (a : ℕ) (weight : ℤ)
  | indep (a b : ℕ) (weight : ℤ)

abbrev Form := List (ℕ × ℤ)

def Form.eval (h : ℕ → ℝ) (l : Form) : ℝ :=
  (l.map fun (a,w) => (w : ℝ) * h a).sum

def Form.scale (w : ℤ) (l : Form) : Form := l.map fun (a,v) => (a, w * v)

theorem Form.eval_append (h : ℕ → ℝ) (l m : Form) :
    Form.eval h (l ++ m) = Form.eval h l + Form.eval h m := by
  simp [eval]

theorem Form.eval_scale (h : ℕ → ℝ) (w : ℤ) (l : Form) :
    (l.scale w).eval h = (w : ℝ) * l.eval h := by
  induction l with
  | nil => simp [Form.scale, eval]
  | cons t l ih =>
    obtain ⟨a,v⟩ := t
    simp only [Form.scale, eval, List.map_cons, List.sum_cons, Int.cast_mul] at *
    rw [ih]
    ring

private def insertTerm (x : ℕ × ℤ) : Form → Form
  | [] => [x]
  | y :: ys =>
    if x.1 < y.1 then x :: y :: ys
    else if x.1 = y.1 then (x.1, x.2 + y.2) :: ys
    else y :: insertTerm x ys

private theorem eval_insertTerm (h : ℕ → ℝ) (x : ℕ × ℤ) (ys : Form) :
    (insertTerm x ys).eval h = (x.2 : ℝ) * h x.1 + ys.eval h := by
  obtain ⟨a,b⟩ := x
  induction ys with
  | nil => simp [insertTerm, Form.eval]
  | cons y ys ih =>
    obtain ⟨c,d⟩ := y
    by_cases ha : a < c
    · simp [insertTerm, Form.eval, ha]
    · by_cases e : a = c
      · subst c
        simp [insertTerm, Form.eval, add_mul, add_assoc]
      · simp only [Form.eval] at ih
        simp only [insertTerm, ite_eq_right ha, ite_eq_right e,
          Form.eval, List.map_cons, List.sum_cons]
        rw [ih]
        ring

def Form.normalize (l : Form) : Form :=
  (l.foldr insertTerm []).filter (fun a => decide (a.1 ≠ 0 ∧ a.2 ≠ 0))

theorem Form.eval_normalize (h : ℕ → ℝ) (h0 : h 0 = 0) (l : Form) :
    l.normalize.eval h = l.eval h := by
  unfold Form.normalize
  have hfilter (m : Form) :
      Form.eval h (m.filter fun a => decide (a.1 ≠ 0 ∧ a.2 ≠ 0)) = m.eval h := by
    induction m with
    | nil => rfl
    | cons y ys ih =>
      obtain ⟨a,w⟩ := y
      by_cases ha : a = 0
      · subst a
        simp [Form.eval, h0] at ih ⊢
        exact ih
      · by_cases hw : w = 0
        · subst w
          simp [Form.eval] at ih ⊢
          exact ih
        · simpa [Form.eval, List.filter_cons, ha, hw] using
            congrArg (fun t : ℝ => (w : ℝ) * h a + t) ih
  have hmerge (m : Form) : Form.eval h (m.foldr insertTerm []) = m.eval h := by
    induction m with
    | nil => rfl
    | cons y ys ih =>
      obtain ⟨a,w⟩ := y
      rw [List.foldr_cons, eval_insertTerm, ih]
      rfl
  rw [hfilter, hmerge]

def contractionMask : ℕ := 2^12
def oldMask : ℕ := 2^10 - 1
def dealerMask : ℕ := 2^5
def copyBaseMask : ℕ := 2^3 + 2^7 + 2^11
def copySourceMask : ℕ := 2^14 + 2^15 + 2^4
def copyTargetMask : ℕ := 2^16 + 2^17 + 2^18
def copyOldMask : ℕ := 2^0 + 2^1 + 2^3 + 2^4 + 2^5 + 2^7 + 2^11 + 2^13 + 2^14 + 2^15

def renameCopy (a : ℕ) : ℕ :=
  (a &&& copyBaseMask) |||
    (if a.testBit 14 then 2^16 else 0) |||
    (if a.testBit 15 then 2^17 else 0) |||
    (if a.testBit 4 then 2^18 else 0)

def akMasks (p : ℕ) : ℕ × ℕ × ℕ :=
  match p with
  | 11 => (2^3 + 2^5, 2^4 + 2^7, 2^8 + 2^9)
  | 12 => (2^3 + 2^7, 2^4 + 2^5, 2^6 + 2^8)
  | 13 => (2^1 + 2^10, 2^3 + 2^6, 2^4 + 2^9)
  | 14 => (2^3 + 2^4, 2^5 + 2^7, 2^6 + 2^9)
  | 15 => (2^2 + 2^3, 2^4 + 2^5, 2^0 + 2^1)
  | 16 => (2^1 + 2^4, 2^2 + 2^6, 2^0 + 2^5)
  | 20 => (2^14 + 2^16, 2^15 + 2^17, 2^4 + 2^18)
  | 21 => (2^1 + 2^16, 2^5 + 2^17, 2^13 + 2^18)
  | _ => (0,0,0)

def augmented (p a : ℕ) : ℕ := if 20 ≤ p then a ||| contractionMask else a

def portGap (a : ℕ) : ℤ :=
  (rankD (maskSet 10 (a ||| dealerMask)) : ℤ) - rankD (maskSet 10 a)

def akForm (p mode : ℕ) : Form :=
  let (x,y,z) := akMasks p
  let P := 2^(p-1)
  let lift := augmented p
  if mode = 0 then [(lift (P ||| x ||| y),1),(lift (x ||| y),-1)]
  else
    let u := if mode = 1 then x else if mode = 2 then y else x ||| y
    [(lift (P ||| u),1),(lift z,1),(lift P,-1),(lift (u ||| z),-1)]

def tripleForm (p : ℕ) : Form :=
  let (x,y,z) := akMasks p
  let P := 2^(p-1)
  let lift := augmented p
  [(lift (P ||| x),1),(lift (P ||| y),1),(lift (x ||| z),1),(lift (y ||| z),1),
    (lift (P ||| z),-1),(lift x,-1),(lift y,-1),(lift (x ||| y ||| z),-1)]

def copyForm (a : ℕ) : Form :=
  [(a ||| contractionMask,1),(renameCopy a ||| contractionMask,-1)]

def indepForm (a b : ℕ) : Form :=
  [(a ||| b ||| contractionMask,1),(copyBaseMask ||| contractionMask,1),
   (b ||| contractionMask,-1),(a ||| copyBaseMask ||| contractionMask,-1)]

def CertificateRow.weight : CertificateRow → ℤ
  | .mono _ _ w | .submod _ _ w | .port _ w | .ak _ _ w | .triple _ w | .copy _ w |
    .indep _ _ w => w

def CertificateRow.form : CertificateRow → Form
  | .mono a b _ => [(a,1),(b,-1)]
  | .submod a b _ => [(a,1),(b,1),(a ||| b,-1),(a &&& b,-1)]
  | .port a _ => [(a ||| dealerMask,1),(a,-1),(dealerMask,-(portGap a))]
  | .ak p i _ => akForm p i
  | .triple p _ => tripleForm p
  | .copy a _ => copyForm a
  | .indep a b _ => indepForm a b

def CertificateRow.scaled (row : CertificateRow) : Form := row.form.scale row.weight

def knownAK : List ℕ := [11,12,13,14,15,16,20,21]

def maskSubset (a b : ℕ) : Prop := a &&& b = a

instance (a b : ℕ) : Decidable (maskSubset a b) := inferInstanceAs (Decidable (_ = _))

theorem maskSubset_sets {n a b : ℕ} (h : maskSubset a b) :
    maskSet n a ⊆ maskSet n b := by
  unfold maskSubset at h
  have e := congrArg (maskSet n) h
  rw [maskSet_and] at e
  exact e.symm ▸ Finset.inter_subset_right

def CertificateRow.Valid : CertificateRow → Prop
  | .mono a b w => maskSubset b a ∧ 0 ≤ w
  | .submod _ _ w => 0 ≤ w
  | .port a _ => a < 2^10 ∧ a &&& dealerMask = 0
  | .ak p i _ => p ∈ knownAK ∧ i ≤ 3
  | .triple p w => p ∈ knownAK ∧ 0 ≤ w
  | .copy a _ => maskSubset a (copyBaseMask ||| copySourceMask)
  | .indep a b w => 0 ≤ w ∧
      ((maskSubset a copyTargetMask ∧ maskSubset b copyOldMask) ∨
        (maskSubset a copyOldMask ∧ maskSubset b (copyBaseMask ||| copyTargetMask)))

instance (r : CertificateRow) : Decidable r.Valid := by
  cases r <;> unfold CertificateRow.Valid <;> infer_instance

end Sharing.Nine
