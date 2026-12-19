import Sharing.Spec

/-! Simultaneously flat approximations of a finite entropy profile. -/
open CsirmazAudit Filter Real
namespace Sharing
noncomputable section
variable {E : Type} [Fintype E] [DecidableEq E] {d n : ℕ}

private def orbitLaw (w : Fin n → E → Fin d) : ObservationLaw E :=
  letI : Nonempty (TypeClass w) := ⟨⟨w, Equiv.refl _, rfl⟩⟩
  { Row := TypeClass w
    finiteRow := inferInstance
    law := uniformLaw _
    Alphabet := fun _ ↦ Fin n → Fin d
    finiteAlphabet := fun _ ↦ inferInstance
    eqAlphabet := fun _ ↦ inferInstance
    coordinate := fun i x j ↦ x.val j i }

private def transpose (w : Fin n → E → Fin d) (C : Finset E) :
    TypeClass (restrictRow C ∘ w) ↪ ((i : C) → (orbitLaw w).Alphabet i.val) where
  toFun x i j := x.val j i
  inj' := fun _ _ e ↦ Subtype.ext (funext fun j ↦ funext fun i ↦ congrFun (congrFun e i) j)

private theorem orbit_profile (w : Fin n → E → Fin d) (C : Finset E) :
    (orbitLaw w).profile C = log (Fintype.card (TypeClass (restrictRow C ∘ w))) := by
  let : Nonempty (TypeClass w) := ⟨⟨w, Equiv.refl _, rfl⟩⟩
  let : Nonempty (TypeClass (restrictRow C ∘ w)) := ⟨⟨_, Equiv.refl _, rfl⟩⟩
  refine (entropy_margin_embedding (TypeClass.project w (restrictRow C))
    (transpose w C) (uniformLaw (TypeClass w)).prob).trans ?_
  rw [funext (uniform_typeclass_projection w (restrictRow C)), uniform_entropy]

private theorem orbit_flat (w : Fin n → E → Fin d) : Flat (orbitLaw w) := by
  intro C x
  let : Nonempty (TypeClass w) := ⟨⟨w, Equiv.refl _, rfl⟩⟩
  let : Nonempty (TypeClass (restrictRow C ∘ w)) := ⟨⟨_, Equiv.refl _, rfl⟩⟩
  let f := TypeClass.project w (restrictRow C)
  have pos : 0 < (Fintype.card (TypeClass (restrictRow C ∘ w)) : ℝ) := by positivity
  rw [orbit_profile, Real.exp_neg, Real.exp_log pos]
  change margin (transpose w C ∘ f) (uniformLaw (TypeClass w)).prob (transpose w C (f x)) = _
  have aux := uniform_typeclass_projection w (restrictRow C) (f x)
  simpa only [margin, Function.comp_apply, (transpose w C).injective.eq_iff,
    f, uniformLaw, one_div] using aux

theorem flat_approx_large (B : ℝ) {h : Finset E → ℝ} (good : EntropyApproximable h)
    (ε : ℝ) (he : 0 < ε) :
    ∃ (b : ℝ) (D : ObservationLaw E), B ≤ b ∧ 0 < b ∧ Flat D ∧
      (∀ x, 0 < D.law.prob x) ∧ (∀ x, ∃ q : ℚ, D.law.prob x = q) ∧
      ∀ S, |D.profile S / b - h S| < ε := by
  obtain ⟨a, D, ha, hd⟩ := good (ε / 3) (by positivity)
  obtain ⟨d, p, hp⟩ := observation_jointLaw D
  obtain ⟨n, w, hn, hw⟩ := word_approximates_jointLaw p (ε / 3 * a) (by positivity)
  have near : ∀ᶠ k : ℕ in atTop, ∀ C : Finset E,
      |(orbitLaw (repeatedWord w k)).profile C / (k * (n : ℝ)) -
        empiricalEntropy (restrictRow C ∘ w)| < ε / 3 * a := by
    rw [eventually_all]
    intro C
    simp only [orbit_profile]
    simpa only [Real.dist_eq] using! Metric.tendsto_nhds.mp
      (repeated_typeclass_rate (restrictRow C ∘ w)) _ (show 0 < ε / 3 * a by positivity)
  have growth : Tendsto (fun k : ℕ ↦ (k : ℝ) * n * a) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (Nat.cast_pos.mpr hn)).atTop_mul_const ha
  obtain ⟨k,hnear,hk,hB⟩ := (near.and ((eventually_gt_atTop (0 : ℕ)).and
    (growth.eventually (eventually_ge_atTop B)))).exists
  let v := repeatedWord w k
  let : Nonempty (TypeClass v) := ⟨⟨_, Equiv.refl _, rfl⟩⟩
  refine ⟨k * (n : ℝ) * a, orbitLaw v, hB, by positivity, orbit_flat v, ?_, ?_, ?_⟩
  · intro x
    change 0 < 1 / (Fintype.card (TypeClass v) : ℝ)
    positivity
  · intro x
    refine ⟨1 / (Fintype.card (TypeClass v) : ℚ), ?_⟩
    push_cast
    rfl
  · intro S
    have h₁ := abs_lt.mp (hnear S)
    have h₂ := abs_lt.mp (hw S)
    rw [hp S] at h₂
    have h₃ := abs_lt.mp (hd S)
    rw [← div_div]
    apply abs_lt.mpr
    change -ε < (orbitLaw (repeatedWord w k)).profile S / _ / a - h S ∧ _
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ ha]
      have := (lt_div_iff₀ ha).mp (lt_sub_iff_add_lt.mp h₃.1)
      linarith [h₁.1, h₂.1]
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ ha]
      have := (div_lt_iff₀ ha).mp (sub_lt_iff_lt_add.mp h₃.2)
      dsimp [v]
      linarith [h₁.2, h₂.2]

theorem flat_approx {h : Finset E → ℝ} (good : EntropyApproximable h)
    (ε : ℝ) (he : 0 < ε) :
    ∃ (b : ℝ) (D : ObservationLaw E), 0 < b ∧ Flat D ∧
      (∀ x, 0 < D.law.prob x) ∧ (∀ x, ∃ q : ℚ, D.law.prob x = q) ∧
      ∀ S, |D.profile S / b - h S| < ε := by
  obtain ⟨b,D,_,rest⟩ := flat_approx_large 0 good ε he
  exact ⟨b,D,rest⟩
end
end Sharing
