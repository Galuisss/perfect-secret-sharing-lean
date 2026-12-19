import Sharing.AK.Flat

open CsirmazAudit Finset Real
namespace Sharing.AK
noncomputable section
open scoped Classical
variable {E : Type} [DecidableEq E] {D : ObservationLaw E} {U Z T : Finset E} {n : ℕ}

structure Code (D : ObservationLaw E) (U Z : Finset E) (n : ℕ) where
  label : View D U → Fin n
  entry : Fin n → View D Z
  hit : ∀ u, compatible D U Z u (entry (label u))

namespace Code
variable (c : Code D U Z n)

def joint (T : Finset E) (r : D.Row) := (read D T r,c.label (read D U r))

omit [DecidableEq E] in
theorem restrict_eq (sub : T ⊆ U) {x y : D.Row} (e : read D U x = read D U y) :
    read D T x = read D T y :=
  read_eq.mpr fun i hi ↦ read_eq.mp e i (sub hi)

theorem joint_le (flat : Flat D) (sub : T ⊆ U) (v : View D T) (j : Fin n) :
    margin (c.joint T) D.law.prob (v,j) ≤ exp (-(D.profile U - D.profile (U ∪ Z) +
      D.profile (T ∪ Z))) := by
  let F := fun r ↦ (read D U r,c.joint T r)
  let G := fun r ↦ (read D U r,(read D T r,read D Z r))
  let a := exp (D.profile (U ∪ Z) - D.profile U)
  have h (u : View D U) : margin F D.law.prob (u,(v,j)) ≤
      a * margin G D.law.prob (u,(v,c.entry j)) := by
    by_cases hm : (u,(v,j)) ∈ Set.range F
    · obtain ⟨r,hr⟩ := hm
      simp only [F,joint,Prod.mk.injEq] at hr
      obtain ⟨rfl,rfl,rfl⟩ := hr
      obtain ⟨s,hs,hz⟩ := c.hit (read D U r)
      have he : G s = (read D U r,(read D T r,c.entry (c.label (read D U r)))) :=
        Prod.ext hs (Prod.ext (restrict_eq sub hs) hz)
      rw [← he, flat_mass flat (U ∪ Z) G (by
        intro x y
        simp only [G, Prod.mk.injEq, read_union]
        exact ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun h ↦ ⟨h.1,restrict_eq sub h.1,h.2⟩⟩) s]
      have hf : F r = (read D U r,(read D T r,c.label (read D U r))) := rfl
      rw [← hf, flat_mass flat U F (by
        intro x y
        simp only [F,joint,Prod.mk.injEq]
        exact ⟨And.left,fun h ↦ ⟨h,restrict_eq sub h,congrArg _ h⟩⟩) r]
      unfold a
      rw [← exp_add, exp_le_exp]; linarith
    · rw [margin_eq_zero_of_not_range _ _ hm]
      exact mul_nonneg (exp_pos _).le ((pushLaw G D.law).nonneg _)
  have total := sum_le_sum (s := univ) (fun u _ ↦ h u)
  rw [← mul_sum] at total
  unfold F G at total
  rw [margin_joint_sum, margin_joint_sum] at total
  apply total.trans
  let f := fun r ↦ (read D T r,read D Z r)
  by_cases hm : (v,c.entry j) ∈ Set.range f
  · obtain ⟨r,e⟩ := hm
    change a * margin f _ _ ≤ _
    rw [← e, flat_mass flat (T ∪ Z) f (by intro x y; simp only [f,Prod.mk.injEq,read_union]) r]
    unfold a
    rw [← exp_add]
    exact le_of_eq (congrArg exp (by ring))
  · change a * margin f _ _ ≤ _
    rw [margin_eq_zero_of_not_range f _ hm,mul_zero]
    exact (exp_pos _).le

theorem joint_upper (flat : Flat D) (sub : T ⊆ U) (hn : 0 < n) :
    entropy (margin (c.joint T) D.law.prob) ≤ log n + (D.profile (T ∪ Z) - D.profile Z) := by
  let W := Set.range (c.joint T)
  let : Fintype W := Fintype.ofFinite _
  let S (j : Fin n) := univ.filter (compatible D Z T (c.entry j))
  let k (w : W) : Σ j, ↥(S j) :=
    ⟨w.val.2,w.val.1,by
      obtain ⟨_,r,rfl⟩ := w
      obtain ⟨s,hs,hz⟩ := c.hit (read D U r)
      exact mem_filter.mpr ⟨mem_univ _,s,hz,restrict_eq sub hs⟩⟩
  have inj : Function.Injective k := by
    intro x y e
    exact Subtype.ext (Prod.ext (congrArg (fun w : Σ j, ↥(S j) ↦ w.2.val) e)
      (congrArg Sigma.fst e))
  have count : (Fintype.card W : ℝ) ≤ (n : ℝ) * exp (D.profile (T ∪ Z) - D.profile Z) := by
    have h := (Nat.cast_le (α := ℝ)).mpr (Fintype.card_le_of_injective k inj)
    rw [Fintype.card_sigma, Nat.cast_sum] at h
    simpa only [S,Fintype.card_coe,compat_card flat,union_comm Z T,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul] using h
  have row : Nonempty D.Row := by by_contra! h; simpa using D.law.total
  have : Nonempty W := (Set.range_nonempty _).to_subtype
  refine (entropy_margin_le_log_range _ _).trans ?_
  have bound := log_le_log (Nat.cast_pos.mpr Fintype.card_pos) count
  rw [log_mul (by positivity) (exp_ne_zero _),log_exp] at bound
  exact bound

end Code
end
end Sharing.AK
