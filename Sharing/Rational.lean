import Sharing.ColorSpec
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Instances.Real.Lemmas

/-! Approximate a positive finite law with prescribed rational marginals by rational laws.
Pointwise approximation on a ℚ-basis keeps every rational linear relation exact. -/
namespace Sharing
open CsirmazAudit Filter Topology Module Real
noncomputable section

theorem rational_retractions :
    ∃ f : ℕ → ℝ →ₗ[ℚ] ℚ, (∀ᶠ n in atTop, f n 1 = 1) ∧
      ∀ x, Tendsto (fun n ↦ (f n x : ℝ)) atTop (𝓝 x) := by
  classical
  let b := Basis.ofVectorSpace ℚ ℝ
  choose u _ _ hu using fun i ↦ Real.exists_seq_rat_strictMono_tendsto (b i)
  let g (n : ℕ) := b.constr ℚ fun i ↦ u i n
  have hg (x : ℝ) : Tendsto (fun n ↦ (g n x : ℝ)) atTop (𝓝 x) := by
    have hx := b.linearCombination_repr x
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hx
    conv_rhs => rw [← hx]
    simp only [g, Basis.constr_apply, Finsupp.sum, smul_eq_mul, Rat.cast_sum, Rat.cast_mul]
    exact tendsto_finsetSum _ fun i _ ↦ by rw [Rat.smul_def]; exact (hu i).const_mul _
  refine ⟨fun n ↦ (g n 1)⁻¹ • g n, ?_, fun x ↦ ?_⟩
  · filter_upwards [(hg 1).eventually_ne one_ne_zero] with n hn
    simp [smul_eq_mul, inv_mul_cancel₀ (show g n 1 ≠ 0 by exact_mod_cast hn)]
  · simpa [smul_eq_mul] using ((hg 1).inv₀ one_ne_zero).mul (hg x)

private theorem fixes_rat (f : ℝ →ₗ[ℚ] ℚ) (hf : f 1 = 1) (q : ℚ) :
    f (q : ℝ) = q := by
  simpa [Rat.smul_def, hf] using f.map_smul q (1 : ℝ)

variable {Ω T X I : Type} [Fintype Ω] {Y : I → Type} [∀ i, DecidableEq (Y i)]

theorem approximate_law (ν : FiniteLaw Ω) (hp : ∀ y, 0 < ν.prob y)
    (U : ∀ i, Ω → Y i) (hq : ∀ i u, ∃ q : ℚ, margin (U i) ν.prob u = q)
    (δ : Ω → ℝ) (hd : ∀ y, 0 < δ y) :
    ∃ ν' : FiniteLaw Ω, RationalLaw ν' ∧
      (∀ i u, margin (U i) ν'.prob u = margin (U i) ν.prob u) ∧
      ∀ y, |ν'.prob y - ν.prob y| < δ y := by
  obtain ⟨f, hone, hlim⟩ := rational_retractions
  have ev : ∀ᶠ n in atTop, ∀ y, 0 < (f n (ν.prob y) : ℝ) ∧
      |(f n (ν.prob y) : ℝ) - ν.prob y| < δ y := by
    rw [eventually_all]
    intro y
    exact ((hlim _).eventually (lt_mem_nhds (hp y))).and
      (by simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hlim _) _ (hd y))
  obtain ⟨n, hn, h⟩ := (hone.and ev).exists
  let μ : FiniteLaw Ω :=
    ⟨fun y ↦ (f n (ν.prob y) : ℝ), fun y ↦ (h y).1.le, by
      rw [← Rat.cast_sum, ← map_sum, ν.total, hn, Rat.cast_one]⟩
  refine ⟨μ, fun y ↦ ⟨_, rfl⟩, ?_, fun y ↦ (h y).2⟩
  intro i u
  obtain ⟨q, hq⟩ := hq i u
  calc
    margin (U i) μ.prob u = (f n (margin (U i) ν.prob u) : ℝ) := by
      simp only [margin, μ, map_sum, Rat.cast_sum]
      apply Finset.sum_congr rfl
      intro y _
      split <;> simp
    _ = _ := by rw [hq, fixes_rat _ hn]

theorem rationalize_color {m K : ℕ} (μ : FiniteLaw Ω) (x : Ω → X) (U : ∀ i, Ω → Y i)
    (g : (Fin m → X) → Fin K) (ν : FiniteLaw (Fin m → Ω)) (hb : Balanced μ x U g ν)
    (hp : ∀ y, 0 < ν.prob y) (δ : (Fin m → Ω) → ℝ) (hd : ∀ y, 0 < δ y) :
    ∃ ν' : FiniteLaw (Fin m → Ω), Balanced μ x U g ν' ∧
      (RationalLaw μ → RationalLaw ν') ∧ ∀ y, |ν'.prob y - ν.prob y| < δ y := by
  by_cases hr : RationalLaw μ
  · choose q hq using hr
    let V (i : I) (y : Fin m → Ω) := (g (wordMap m x y), wordMap m (U i) y)
    have hv (i : I) (v : Fin K × (Fin m → Y i)) :
        ∃ r : ℚ, margin (V i) ν.prob v = r := by
      rcases v with ⟨a,u⟩
      refine ⟨(∑ y : Fin m → Ω, if wordMap m (U i) y = u then ∏ j, q (y j) else 0) / K, ?_⟩
      change margin (fun y ↦ (g (wordMap m x y), wordMap m (U i) y)) ν.prob (a,u) = _
      rw [hb i a u]
      simp [margin, blockMass, hq, apply_ite ((↑) : ℚ → ℝ)]
    obtain ⟨ν', rat, hs, hclose⟩ := approximate_law ν hp V hv δ hd
    exact ⟨ν', fun i a u ↦ (hs i (a,u)).trans (hb i a u), fun _ ↦ rat, hclose⟩
  · exact ⟨ν, hb, fun h ↦ (hr h).elim, fun y ↦ by simpa using hd y⟩

end
end Sharing
