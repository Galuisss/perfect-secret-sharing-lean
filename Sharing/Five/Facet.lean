import Sharing.Five.Targets
import Sharing.Nine.CertificateRows

/-! Soundness of the five-participant integer certificates.
Bits 0 and 6 designate the secret and the auxiliary coordinate. -/
open CsirmazAudit Finset Sharing.Nine
namespace Sharing.Five.Facet
noncomputable section

abbrev Ground := Option (Fin 5)
abbrev Extended := Option Ground

def pos : Extended → ℕ
  | none => 6
  | some none => 0
  | some (some i) => i.val+1

def nodes (a : ℕ) := univ.filter fun i : Extended ↦ a.testBit (pos i)
def orig (a : ℕ) := univ.filter fun i : Ground ↦ a.testBit (pos (some i))
def party (a : ℕ) := univ.filter fun i : Fin 5 ↦ a.testBit (i.val+1)

theorem mask_or (a b : ℕ) : nodes (a ||| b) = nodes a ∪ nodes b := by
  ext i; simp [nodes,Bool.or_eq_true]

theorem mask_and (a b : ℕ) : nodes (a &&& b) = nodes a ∩ nodes b := by
  ext i; simp [nodes]

theorem old_nodes (a : ℕ) (ha : a < 64) : nodes a = (orig a).image some := by
  have hb := Nat.testBit_eq_false_of_lt (show a < 2^6 from ha)
  ext i; cases i <;> simp only [nodes,orig,mem_filter,mem_univ,mem_image] <;> simp [pos,hb]

theorem parties (a : ℕ) (ha : a.testBit 0 = false) : orig a = (party a).image some := by
  ext i; cases i <;> simp only [orig,party,mem_filter,mem_univ,mem_image] <;> simp [pos,ha]

theorem high (a : ℕ) (ha : a < 64) :
    nodes (64 ||| a) = insert none ((orig a).image some) := by
  rw [mask_or, old_nodes a ha, show nodes 64 = {none} by decide, singleton_union]

structure ValidProfile (t : Target) (h : Profile (Fin 5)) : Prop where
  unit : h {none} = 1
  qualified : ∀ A, auth t A → cond h A = 0
  forbidden : ∀ A, ¬auth t A → cond h A = 1

structure ExtendedLaw (h : Profile (Fin 5)) (g : Finset Extended → ℝ) : Prop where
  empty : g ∅ = 0
  mono : Monotone g
  sub : ∀ A B, g (A ∪ B) + g (A ∩ B) ≤ g A + g B
  old : ∀ S, g (S.image some) = h S

def atMask (g : Finset Extended → ℝ) (a : ℕ) := g (nodes a)

theorem port {t : Target} {h : Profile (Fin 5)} {g : Finset Extended → ℝ}
    (s : ValidProfile t h) (e : ExtendedLaw h g) (a : ℕ) (ha : a < 64)
    (hb : a.testBit 0 = false) :
    atMask g (1 ||| a) - atMask g a = if auth t (party a) then 0 else atMask g 1 := by
  have low : nodes 1 = ({none} : Finset Ground).image some := by decide
  simp only [atMask, mask_or, low, old_nodes a ha, parties a hb, ← image_union,
    singleton_union, e.old, s.unit]
  change cond h (party a) = _
  split
  · exact s.qualified _ ‹_›
  · exact s.forbidden _ ‹_›

inductive Row where
  | mono (a : ℕ)
  | sub (a b : ℕ)
  | port (a : ℕ)
  | aux (k : ℕ)

def Row.form (t : Target) (aux : ℕ → Form) : Row → Form
  | .mono a => [(127,1),(a,-1)]
  | .sub a b => [(a,1),(b,1),(a ||| b,-1),(a &&& b,-1)]
  | .port a => if auth t (party a) then [(1 ||| a,1),(a,-1)]
      else [(1,1),(a,1),(1 ||| a,-1)]
  | .aux k => aux k

def Row.valid (w : ℤ) : Row → Bool
  | .mono _ | .sub _ _ => decide (0 ≤ w)
  | .port a => decide (a < 64) && !(a.testBit 0)
  | .aux _ => true

def scaled (t : Target) (aux : ℕ → Form) (r : Row × ℤ) : Form :=
  ((r.1).form t aux).scale r.2

theorem row_valid {t : Target} {h : Profile (Fin 5)} {g : Finset Extended → ℝ}
    (s : ValidProfile t h) (e : ExtendedLaw h g) {aux : ℕ → Form}
    (he : ∀ k, (aux k).eval (atMask g) = 0) (r : Row × ℤ) (hr : r.1.valid r.2 = true) :
    0 ≤ (scaled t aux r).eval (atMask g) := by
  obtain ⟨r,w⟩ := r
  unfold scaled
  rw [Form.eval_scale]
  cases r with
  | mono a =>
    have m : nodes 127 = univ := by decide
    have hw : 0 ≤ w := by simpa [Row.valid] using hr
    apply mul_nonneg (show (0:ℝ) ≤ w by exact_mod_cast hw)
    simp [Row.form,Form.eval,atMask,m]
    linarith [e.mono (subset_univ (nodes a))]
  | sub a b =>
    have hw : 0 ≤ w := by simpa [Row.valid] using hr
    apply mul_nonneg (show (0:ℝ) ≤ w by exact_mod_cast hw)
    simp [Row.form,Form.eval,atMask,mask_or,mask_and]
    linarith [e.sub (nodes a) (nodes b)]
  | port a =>
    have ok : a < 64 ∧ a.testBit 0 = false := by simpa [Row.valid] using hr
    have ho := port s e a ok.1 ok.2
    by_cases p : auth t (party a) <;> simp [Row.form,p,Form.eval] at ho ⊢ <;>
      rw [show atMask g (1 ||| a) = _ from sub_eq_iff_eq_add.mp ho] <;> ring_nf <;> simp
  | aux k => simp [Row.form,he]

theorem cert {t : Target} {h : Profile (Fin 5)} {g : Finset Extended → ℝ}
    (s : ValidProfile t h) (e : ExtendedLaw h g) {aux : ℕ → Form}
    (he : ∀ k, (aux k).eval (atMask g) = 0)
    (rows : List (Row × ℤ)) (target : Form)
    (valid : rows.all (fun r ↦ r.1.valid r.2) = true)
    (eq : Form.normalize (rows.flatMap (scaled t aux)) = target) :
    0 ≤ target.eval (atMask g) := by
  have z : atMask g 0 = 0 := by rw [atMask,show nodes 0 = ∅ by decide, e.empty]
  rw [← eq,Form.eval_normalize _ z]
  clear eq
  induction rows with
  | nil => simp [Form.eval]
  | cons r rs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at valid
    rw [List.flatMap_cons,Form.eval_append]
    exact add_nonneg (row_valid s e he _ valid.1) (ih valid.2)

end
end Sharing.Five.Facet
