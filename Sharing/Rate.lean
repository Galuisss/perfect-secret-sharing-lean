import Sharing.Optimum

/-! Shannon and support costs, optimized over finite perfect schemes. -/
open CsirmazAudit Finset Filter Real
namespace Sharing
noncomputable section

private theorem entropy_support {X : Type} [Fintype X] (μ : FiniteLaw X) :
    entropy μ.prob ≤ log (Nat.card (Function.support μ.prob)) := by
  classical
  let s := Function.support μ.prob
  let p (x : s) := μ.prob x.val
  have res (F : ℝ → ℝ) (hf : F 0 = 0) :
      ∑ x : s, F (p x) = ∑ x, F (μ.prob x) := by
    apply Fintype.sum_of_injective (Subtype.val : s → X) Subtype.val_injective
    · intro x h
      have hx : μ.prob x = 0 := by
        by_contra hx
        exact h ⟨⟨x,hx⟩,rfl⟩
      rw [hx,hf]
    · intro _; rfl
  let ν : FiniteLaw s := ⟨p,fun _ ↦ μ.nonneg _, (res id rfl).trans μ.total⟩
  rw [entropy, ← res negMulLog (by simp), Nat.card_eq_fintype_card]
  exact entropy_le_log_card ν

private theorem support_range {X T : Type} [Fintype T] [Fintype X] [DecidableEq X]
    (f : T → X) (μ : FiniteLaw T) :
    log (Nat.card (Function.support (margin f μ.prob))) ≤ log (Nat.card (Set.range f)) := by
  classical
  have hs : Function.support (margin f μ.prob) ⊆ Set.range f := by
    intro x h
    by_contra! hn
    exact h (by simp [margin, show ∀ t, f t ≠ x from fun t he ↦ hn ⟨t,he⟩])
  have hn : (Function.support (margin f μ.prob)).Nonempty := by
    by_contra! e
    have eq : ∀ x, margin f μ.prob x = 0 := by
      intro x; by_contra h
      exact Set.notMem_empty x (e ▸ (show x ∈ Function.support (margin f μ.prob) from h))
    have h := (margin_total f μ.prob).trans μ.total
    simp [eq] at h
  have : Nonempty (Function.support (margin f μ.prob)) := hn.to_subtype
  exact log_le_log (by exact_mod_cast Nat.card_pos) (by exact_mod_cast Nat.card_mono (Set.toFinite _) hs)

variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
variable {auth : Finset P → Prop}

def Uniform (D : FiniteScheme P) : Prop :=
  ∀ s, margin D.secret D.law.prob s = 1 / (D.k : ℝ)

def alphabetCost (D : FiniteScheme P) : ℝ :=
  univ.sup' univ_nonempty fun i : P ↦
    log (Nat.card (Function.support (margin (D.share i) D.law.prob))) / log D.k

def complexities (auth : Finset P → Prop) : Set ℝ :=
  {t | ∃ D : FiniteScheme P, D.perfect auth ∧ 0 < D.secretEntropy ∧ t = cost (normalized D)}

def alphabetCosts (auth : Finset P → Prop) : Set ℝ :=
  {t | ∃ D : FiniteScheme P, D.perfect auth ∧ Uniform D ∧ t = alphabetCost D}

def complexity (auth : Finset P → Prop) := sInf (complexities auth)
def rate (auth : Finset P → Prop) := (complexity auth)⁻¹

omit [Fintype P] [DecidableEq P] [Nonempty P] in
theorem uniform_entropy_eq {D : FiniteScheme P} (hp : D.perfect auth) (hu : Uniform D) :
    D.secretEntropy = log D.k ∧ 0 < D.secretEntropy := by
  have hk := hp.1
  rw [FiniteScheme.secretEntropy, funext hu, entropy_uniform D.k (by omega)]
  exact ⟨rfl,log_pos (by exact_mod_cast (show 1 < D.k from hk))⟩

theorem alphabet_dominates {D : FiniteScheme P} (hp : D.perfect auth) (hu : Uniform D) :
    cost (normalized D) ≤ alphabetCost D := by
  have he := uniform_entropy_eq hp hu
  apply cost_le
  intro i
  rw [normalized, D.observation_share, he.1]
  refine le_trans ?_ (Finset.le_sup' (s := univ) (fun j : P ↦
    log (Nat.card (Function.support (margin (D.share j) D.law.prob))) / log D.k) (mem_univ i))
  exact div_le_div_of_nonneg_right (entropy_support (pushLaw (D.share i) D.law))
    (he.2.le.trans_eq he.1)

theorem near_optimal (realize : PerfectRealization P) (ha : Access auth)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ ℓ : ℕ in atTop, ∃ D : FiniteScheme P, D.perfect auth ∧ D.k = 2 ^ ℓ ∧ Uniform D ∧
      0 < D.secretEntropy ∧ cost (normalized D) ≤ alphabetCost D ∧
      alphabetCost D ≤ relaxed auth + ε := by
  obtain ⟨h,hs,hc,_⟩ := optimum ha
  have hg : GapAt auth h 0 1 := ⟨fun A a ↦ (hs.qualified A a).le,fun B b ↦ by
    rw [hs.forbidden B b,zero_add]⟩
  filter_upwards [gap_transfer realize ha hs.cone hg zero_lt_one ε he] with ℓ hl
  obtain ⟨D,hp,hK,hu,hb⟩ := hl
  obtain ⟨e,pos⟩ := uniform_entropy_eq hp hu
  refine ⟨D,hp,hK,hu,pos,alphabet_dominates hp hu,Finset.sup'_le _ _ ?_⟩
  intro i _
  apply (div_le_iff₀ (pos.trans_eq e)).mpr
  have hk : log D.k = ℓ * log 2 := by rw [hK,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  refine (support_range _ _).trans ((hb i).trans ?_)
  rw [div_one, ← hk, mul_comm _ (log _)]
  exact mul_le_mul_of_nonneg_left (add_le_add_left ((le_cost h i).trans_eq hc) _) (pos.le.trans_eq e)

theorem cost_lower (ha : Access auth) {D : FiniteScheme P} (hp : D.perfect auth)
    (hs : 0 < D.secretEntropy) : relaxed auth ≤ cost (normalized D) :=
  relaxed_le ha (normalized_slice hp hs)

private theorem exact_inf {t : ℝ} {s : Set ℝ} (lo : ∀ x ∈ s, t ≤ x)
    (hi : ∀ ε : ℝ, 0 < ε → ∃ x ∈ s, x ≤ t + ε) : sInf s = t := by
  obtain ⟨x,hx,_⟩ := hi 1 zero_lt_one
  refine le_antisymm ?_ (le_csInf ⟨x,hx⟩ lo)
  by_contra! h
  obtain ⟨y,hy,hy'⟩ := hi _ (half_pos (sub_pos.mpr h))
  linarith [csInf_le (show BddBelow s from ⟨t,fun z hz ↦ lo z hz⟩) hy]

theorem complexity_eq (realize : PerfectRealization P) (ha : Access auth) :
    complexity auth = relaxed auth := by
  apply exact_inf
  · rintro _ ⟨D,hp,hs,rfl⟩
    exact cost_lower ha hp hs
  · intro ε he
    obtain ⟨_,D,hp,_,_,hs,hc,hb⟩ := (near_optimal realize ha ε he).exists
    exact ⟨_,⟨D,hp,hs,rfl⟩,hc.trans hb⟩

theorem alphabet_eq (realize : PerfectRealization P) (ha : Access auth) :
    sInf (alphabetCosts auth) = relaxed auth := by
  apply exact_inf
  · rintro _ ⟨D,hp,hu,rfl⟩
    exact (cost_lower ha hp (uniform_entropy_eq hp hu).2).trans (alphabet_dominates hp hu)
  · intro ε he
    obtain ⟨_,D,hp,_,hu,_,_,hb⟩ := (near_optimal realize ha ε he).exists
    exact ⟨_,⟨D,hp,hu,rfl⟩,hb⟩

end
end Sharing
