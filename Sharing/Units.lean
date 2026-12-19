import Sharing.General
import Sharing.Erasure
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Rates and entropy vectors in the bit convention of Theorems 1.1 and 2.1. -/
namespace Sharing
open CsirmazAudit Filter Real
noncomputable section

def BitSlice {P : Type} [Fintype P] [DecidableEq P] (auth : Finset P → Prop) (h : Profile P) :=
  h ∈ closure (Set.range (bitProfile (E := Option P))) ∧ h {none} = 1 ∧
    (∀ A, auth A → cond h A = 0) ∧ (∀ B, ¬auth B → cond h B = 1)

theorem bit_slice_iff {P : Type} [Fintype P] [DecidableEq P]
    {auth : Finset P → Prop} {h : Profile P} : BitSlice auth h ↔ Slice auth h := by
  unfold BitSlice
  rw [← almost_entropic_iff]
  exact ⟨fun e ↦ ⟨e.1,e.2.1,e.2.2.1,e.2.2.2⟩,fun s ↦ ⟨s.cone,s.unit,s.qualified,s.forbidden⟩⟩

theorem realization_bits {P : Type} [Fintype P] [DecidableEq P]
    {auth : Finset P → Prop} (ha : Access auth) {h : Profile P} (hs : BitSlice auth h)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ ℓ : ℕ in atTop, ∃ D : FiniteScheme P, D.perfect auth ∧ D.k = 2^ℓ ∧
      Uniform D ∧ RationalLaw D.law ∧ ∀ C : Finset (Option P),
      (∀ v, margin (D.observations.restrict C) D.observations.law.prob v ≤
        (2 : ℝ) ^ (-(ℓ * (h C - ε)))) ∧
      logb 2 (Nat.card (Set.range (D.observations.restrict C))) ≤ ℓ * (h C + ε) := by
  filter_upwards [perfect_realization ha (bit_slice_iff.mp hs) ε he] with ℓ hr
  obtain ⟨D,r⟩ := hr
  refine ⟨D,r.perfect,r.bits,r.uniform,r.rational,fun C ↦ ?_⟩
  obtain ⟨lo,hi⟩ := r.band C
  constructor
  · intro v
    by_cases hv : v ∈ Set.range (D.observations.restrict C)
    · obtain ⟨y,rfl⟩ := hv
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
      refine (lo y).trans_eq (congrArg Real.exp ?_)
      ring
    · rw [margin_eq_zero_of_not_range _ _ hv]
      positivity
  · rw [logb,div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
    convert hi using 1
    ring

theorem exact_coloring_bits {Ω X I : Type} [Fintype Ω] [Fintype X] [DecidableEq X]
    [Fintype I] [Nonempty I] {Y : I → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    (μ : FiniteLaw Ω) (x : Ω → X) (U : ∀ i, Ω → Y i) (α R : ℝ)
    (hp : ∀ y, 0 < μ.prob y) (ha : 0 < α) (cap : AtomCap μ x U α)
    (hR : 0 < R) (h : R < -logb 2 α) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
    ∃ (g : (Fin m → X) → Fin (2 ^ ⌊(m : ℝ) * R⌋₊)) (ν : FiniteLaw (Fin m → Ω)),
      Balanced μ x U g ν ∧ (RationalLaw μ → RationalLaw ν) ∧
      ∀ y, |ν.prob y / blockMass μ m y - 1| ≤ (2 : ℝ) ^ (-(c * m)) := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [logb,← neg_div,lt_div_iff₀ h2] at h
  obtain ⟨c,hc,ev⟩ := exact_coloring μ x U α _ hp ha cap (mul_pos hR h2) h
  refine ⟨c / log 2,div_pos hc h2,?_⟩
  filter_upwards [ev] with m hm
  have k : ((2 ^ ⌊(m:ℝ)*R⌋₊ : ℕ) : ℝ) ≤ exp (m * (R * log 2)) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,← mul_assoc]
    have b := exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (Nat.floor_le (show 0 ≤ (m : ℝ)*R by positivity)) h2.le)
    rwa [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)] at b
  obtain ⟨g,ν,b,r,e⟩ := hm _ (by positivity) k
  refine ⟨g,ν,b,r,fun y ↦ ?_⟩
  have pos : 0 < blockMass μ m y := Finset.prod_pos fun _ _ ↦ hp _
  rw [div_sub_one pos.ne',abs_div,abs_of_pos pos,div_le_iff₀ pos,
    Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  have eq : log 2 * -(c / log 2 * (m:ℝ)) = -(c * m) := by field_simp
  rw [eq]
  exact e y

end
end Sharing
