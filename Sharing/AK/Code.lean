import Sharing.AK.Bounds
import Sharing.Nine.Cover

open CsirmazAudit Finset Real
namespace Sharing.AK
noncomputable section
open scoped Classical
variable {E : Type} [DecidableEq E] {D : ObservationLaw E} {U Z : Finset E} {n : ℕ}

def info (h : Finset E → ℝ) (U Z : Finset E) := h U + h Z - h (U ∪ Z)

theorem covering (flat : Flat D) (U Z : Finset E) :
    ∃ n : ℕ, 0 < n ∧ log n ≤ info D.profile U Z + log (2 + D.profile U) ∧
      Nonempty (Code D U Z n) := by
  have row : Nonempty D.Row := by by_contra! h; simpa using D.law.total
  have : Nonempty (View D Z) := (Set.range_nonempty _).to_subtype
  have : Nonempty (View D U) := (Set.range_nonempty _).to_subtype
  let ρ := exp (-info D.profile U Z)
  have nonneg : 0 ≤ info D.profile U Z := by
    have h := D.profile_submod U Z
    have h0 := D.profile_mono (empty_subset (U ∩ Z))
    rw [D.profile_empty] at h0
    unfold info
    linarith
  have hr : ρ ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr nonneg)
  obtain ⟨n,hn,hprob,hk⟩ := Nine.covering_length
    (show (1 : ℝ) ≤ Fintype.card (View D U) by exact_mod_cast Fintype.card_pos)
    (show 0 < ρ from exp_pos _) hr
  have density (u : View D U) :
      ((univ.filter fun z ↦ ¬compatible D U Z u z).card : ℝ) ≤
      (1-ρ) * Fintype.card (View D Z) := by
    have e := card_filter_add_card_filter_not (s := univ) (compatible D U Z u)
    rw [card_univ] at e
    have hv := congrArg (fun k : ℕ ↦ (k : ℝ)) e
    rw [Nat.cast_add, compat_card flat] at hv
    have hs : ρ * (Fintype.card (View D Z) : ℝ) = exp (D.profile (U ∪ Z) - D.profile U) := by
      rw [count_views flat]
      unfold ρ info
      rw [← exp_add]
      congr 1; ring
    rw [sub_mul,one_mul,hs]
    linarith
  obtain ⟨entry,he⟩ := Nine.finite_cover (compatible D U Z) hr density hprob
  choose label hit using he
  refine ⟨n,hn,?_,⟨label,entry,hit⟩⟩
  simpa only [ρ,log_exp,neg_neg,count_views flat] using hk

namespace Code
variable (c : Code D U Z n)

def withLabel : ObservationLaw (Option E) where
  Row := D.Row
  finiteRow := D.finiteRow
  law := D.law
  Alphabet i := i.elim (Fin n) D.Alphabet
  finiteAlphabet i := by cases i <;> simp only [Option.elim_none,Option.elim_some] <;> infer_instance
  eqAlphabet i := by cases i <;> simp only [Option.elim_none,Option.elim_some] <;> infer_instance
  coordinate
    | none,r => c.label (read D U r)
    | some i,r => D.coordinate i r

theorem old (S : Finset E) : c.withLabel.profile (S.image some) = D.profile S :=
  (c.withLabel.profile_reindex some S).symm

theorem fresh (S : Finset E) :
    c.withLabel.profile (insert none (S.image some)) = entropy (margin (c.joint S) D.law.prob) := by
  rw [ObservationLaw.profile_insert]
  let f (v : View D S) (i : S.image some) : c.withLabel.Alphabet i.val :=
    match e : i.val with
    | none => False.elim (by simpa [e] using i.property)
    | some j => v.val ⟨j,by simpa [e] using i.property⟩
  let e : (View D S × Fin n) ↪
      (((i : S.image some) → c.withLabel.Alphabet i.val) × c.withLabel.Alphabet none) :=
    ⟨fun v ↦ (f v.1,v.2),fun v w h ↦ Prod.ext
      (Subtype.ext (funext fun i ↦ congrFun (congrArg Prod.fst h)
        ⟨some i.val,mem_image_of_mem some i.property⟩)) (Prod.mk.inj h).2⟩
  have eq : (fun r ↦ (c.withLabel.restrict (S.image some) r, c.withLabel.coordinate none r)) =
      e ∘ c.joint S := by
    funext r
    refine Prod.ext ?_ rfl
    funext ⟨i,hi⟩
    cases i
    · simp at hi
    · rfl
  rw [eq]
  exact entropy_margin_embedding _ e _

theorem fresh_full :
    c.withLabel.profile (insert none (U.image some)) = D.profile U := by
  let e : View D U ↪ View D U × Fin n := ⟨fun u ↦ (u,c.label u),fun _ _ h ↦ congrArg Prod.fst h⟩
  let e' : View D U ↪ ((i : U) → D.Alphabet i.val) := ⟨Subtype.val,Subtype.val_injective⟩
  rw [fresh]
  exact (entropy_margin_embedding (read D U) e D.law.prob).trans
    (entropy_margin_embedding (read D U) e' D.law.prob).symm

theorem interval (flat : Flat D) (hn : 0 < n)
    (hk : log n ≤ info D.profile U Z + log (2 + D.profile U))
    (T : Finset E) (sub : T ⊆ U) :
    let a := info D.profile U Z + (D.profile (T ∪ Z) - D.profile Z)
    a ≤ c.withLabel.profile (insert none (T.image some)) ∧
    c.withLabel.profile (insert none (T.image some)) ≤ a + log (2 + D.profile U) := by
  dsimp only
  rw [fresh]
  have h := entropy_lower D.law (c.joint T) _ (fun v ↦ c.joint_le flat sub v.1 v.2)
  have hu := c.joint_upper flat sub hn
  unfold info at *
  constructor <;> linarith

end Code
end
end Sharing.AK
