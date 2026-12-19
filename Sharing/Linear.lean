import Sharing.LinearSpec
import Sharing.Optimum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.ZMod.Basic

/-! A linear scheme is represented by its subspaces of linear forms. A certificate
gives one decoder per authorized generator and one projection killing the shares
of each forbidden set while preserving all secret coordinates. -/

open Finset Submodule Module
namespace Sharing
noncomputable section
variable {P : Type} [DecidableEq P]

structure LinearScheme (auth : Finset P → Prop) (h : Finset (Option P) → ℝ) : Prop where
  linear : LinearProfile h
  unit : h {none} = 1
  qualified : ∀ A, auth A → cond h A = 0
  forbidden : ∀ B, ¬auth B → cond h B = 1

def linearCosts {P : Type} [Fintype P] [DecidableEq P] [Nonempty P] (auth : Finset P → Prop) :
    Set ℝ := cost '' {h | LinearScheme auth h}

def linearComplexity {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    (auth : Finset P → Prop) : ℝ := sInf (linearCosts auth)

namespace SpanCode
variable {F : Type} [Field F] {k s b : ℕ}

abbrev V (F : Type) (s b : ℕ) := Fin b → Fin s → F
abbrev Shares (F P : Type) (k s b : ℕ) := P → Fin k → V F s b

def basisRow (i : Fin s) : V F s b := fun _ j ↦ if i = j then 1 else 0
def secret (F : Type) [Field F] (s b : ℕ) : Submodule F (V F s b) :=
  span F (Set.range (basisRow (F := F)))

variable (R : Shares F P k s b)

def share (i : P) := span F (Set.range (R i))
def spaces : Option P → Submodule F (V F s b)
  | none => secret F s b
  | some i => share R i

def Decodes (A : Finset P) (d : Fin s → P → Fin k → F) : Prop :=
  ∀ (i : Fin s) (a : Fin b) (l : Fin s),
    (∑ p ∈ A, ∑ j, d i p j * R p j a l) = if i = l then 1 else 0

def Hides (A : Finset P) (a : Fin b) : Prop :=
  ∀ p ∈ A, ∀ (j : Fin k) (l : Fin s), R p j a l = 0

instance (A : Finset P) (d : Fin s → P → Fin k → F) [DecidableEq F] : Decidable (Decodes R A d) := by
  unfold Decodes; infer_instance
instance (A : Finset P) (a : Fin b) [DecidableEq F] : Decidable (Hides R A a) := by
  unfold Hides; infer_instance

theorem secret_dim (hb : 0 < b) : dimR (secret F s b) = s := by
  have li : LinearIndependent F (basisRow (s := s) (b := b) (F := F)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro f e i
    have h := congrFun (congrFun e ⟨0,hb⟩) i
    simpa [Finset.sum_apply, basisRow] using h
  rw [dimR,secret,finrank_span_eq_card li,Fintype.card_fin]

omit [DecidableEq P] in
theorem share_dim (p : P) : dimR (share R p) ≤ k := by
  classical
  have h := finrank_span_le_card (R := F) (Set.range (R p))
  rw [Set.toFinset_card] at h
  exact Nat.cast_le.mpr (h.trans ((Fintype.card_range_le (R p)).trans_eq (Fintype.card_fin k)))

omit [DecidableEq P] in
theorem recover {A : Finset P} {d : Fin s → P → Fin k → F} (ok : Decodes R A d) :
    secret F s b ≤ A.sup (share R) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have eq : (∑ p ∈ A, ∑ j, d i p j • R p j) = basisRow i := by
    ext a l
    simpa [Finset.sum_apply, basisRow] using ok i a l
  rw [← eq]
  refine Submodule.sum_mem _ (fun p hp ↦ ?_)
  apply (Finset.le_sup (f := share R) hp)
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self j))

omit [DecidableEq P] in
theorem private_share {A : Finset P} {a : Fin b} (ok : Hides R A a) :
    Disjoint (secret F s b) (A.sup (share R)) := by
  let proj : V F s b →ₗ[F] (Fin s → F) := LinearMap.proj a
  have zero : A.sup (share R) ≤ LinearMap.ker proj := by
    apply Finset.sup_le
    intro p hp
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact LinearMap.mem_ker.mpr (funext fun i ↦ ok p hp j i)
  apply Submodule.disjoint_def.mpr
  intro x hx hA
  have h := LinearMap.mem_ker.mp (zero hA)
  obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hx
  ext y i
  have e : (∑ j, f j • (basisRow j : V F s b)) a i = 0 := congrFun h i
  simpa [Finset.sum_apply,basisRow] using e

variable [Fintype P] [Nonempty P] [Finite F]

theorem witness (auth : Finset P → Prop) (hs : 0 < s) (hb : 0 < b)
    (hr : ∀ A, auth A → ∃ S : Finset P, S ⊆ A ∧ ∃ d, Decodes R S d)
    (hp : ∀ B, ¬auth B → ∃ a, Hides R B a) :
    ∃ h, LinearScheme auth h ∧ cost h ≤ (k : ℝ) / s := by
  let c := (s : ℝ)⁻¹
  let h (S : Finset (Option P)) := c * dimR (S.sup (spaces R))
  have hc : 0 < c := by unfold c; positivity
  have old (A : Finset P) : (A.image some).sup (spaces R) = A.sup (share R) := by
    rw [sup_image]; rfl
  refine ⟨h,⟨⟨F,V F s b,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,spaces R,c,hc,fun _ ↦ rfl⟩,?_,?_,?_⟩,?_⟩
  · simp only [h,sup_singleton,spaces,secret_dim hb,c,inv_mul_cancel₀ (by positivity : (s:ℝ) ≠ 0)]
  · intro A ha
    obtain ⟨S,sub,d,hd⟩ := hr A ha
    have le := (recover R hd).trans (sup_mono (f := share R) sub)
    simp only [cond,h,sup_insert,old,spaces,sup_eq_right.mpr le,sub_self]
  · intro B hB
    obtain ⟨a,hid⟩ := hp B hB
    have de := Submodule.finrank_sup_add_finrank_inf_eq (secret F s b) (B.sup (share R))
    rw [(private_share R hid).eq_bot] at de
    have eq : dimR (secret F s b ⊔ B.sup (share R)) =
        dimR (secret F s b) + dimR (B.sup (share R)) := by
      unfold dimR
      simp at de
      exact_mod_cast de
    simp only [cond,h,sup_insert,old,spaces,eq,secret_dim hb,mul_add,add_sub_cancel_right]
    exact inv_mul_cancel₀ (by positivity : (s:ℝ) ≠ 0)
  · apply cost_le
    intro i
    simp only [h,sup_singleton,spaces,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (share_dim R i) hc.le

end SpanCode
end
end Sharing
