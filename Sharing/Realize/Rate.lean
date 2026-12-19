import Sharing.Flat
import Sharing.Realize.Block
import Mathlib.Analysis.SpecialFunctions.Exp

open CsirmazAudit Real Finset Filter Topology
open scoped BigOperators

namespace Sharing
noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P]

set_option maxHeartbeats 1500000 in
theorem perfect_realization_of_coloring (exactColoring : ExactColoring) : PerfectRealization P := by
  classical
  intro auth access h hs ε hε
  let δ (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have δpos (n) : 0 < δ n := by dsimp [δ]; positivity
  have δlim : Tendsto δ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_mono (fun n : ℕ ↦ le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
        tendsto_natCast_atTop_atTop)
  choose b D bpos flat positive rational near using fun n ↦ flat_approx hs.cone (δ n) (δpos n)
  let p (n : ℕ) (C : Finset (Option P)) := (D n).profile C / b n
  let r (n : ℕ) : ℝ := 1 - 3 * δ n
  let u (n : ℕ) : ℝ := ∑ A : {A : Finset P // auth A}, (A.val.card : ℝ) * cond (p n) A.val
  have pLim (C : Finset (Option P)) : Tendsto (fun n ↦ p n C) atTop (𝓝 (h C)) := by
    have l := (tendsto_const_nhds (x := h C)).sub δlim
    have t := (tendsto_const_nhds (x := h C)).add δlim
    rw [sub_zero] at l
    rw [add_zero] at t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l t ?_ ?_
    · exact Eventually.of_forall fun n ↦ by
        have e := (abs_lt.mp (near n C)).1
        change h C - δ n ≤ p n C
        change -δ n < p n C - h C at e
        linarith
    · exact Eventually.of_forall fun n ↦ by
        have e := (abs_lt.mp (near n C)).2
        change p n C ≤ h C + δ n
        change p n C - h C < δ n at e
        linarith
  have rLim : Tendsto r atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub (δlim.const_mul 3)
  have uLim : Tendsto u atTop (𝓝 0) := by
    have hf (A : {A : Finset P // auth A}) : Tendsto (fun n ↦ (A.val.card : ℝ) * cond (p n) A.val)
        atTop (𝓝 0) := by
      have hl := (pLim (insert none (A.val.image some))).sub (pLim (A.val.image some))
      change Tendsto (fun n ↦ cond (p n) A.val) atTop (𝓝 (cond h A.val)) at hl
      simpa only [hs.qualified A.val A.property, mul_zero] using hl.const_mul (A.val.card : ℝ)
    simpa only [u, Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun A _ ↦ hf A)
  have limitsLo (C : Finset (Option P)) :
      Tendsto (fun n ↦ (p n C - p n {none}) / r n + 1) atTop (𝓝 (h C)) := by
    simpa only [Pi.div_apply, hs.unit, div_one, sub_add_cancel] using
      (((pLim C).sub (pLim {none})).div rLim one_ne_zero).add (tendsto_const_nhds (x := (1 : ℝ)))
  have limitsHi (C : Finset (Option P)) :
      Tendsto (fun n ↦ (p n C + u n) / r n) atTop (𝓝 (h C)) := by
    have hlim := ((pLim C).add uLim).div rLim one_ne_zero
    rw [add_zero, div_one] at hlim
    exact hlim
  have goodLo : ∀ᶠ n in atTop, ∀ C : Finset (Option P),
      h C - ε < (p n C - p n {none}) / r n + 1 :=
    eventually_all.2 fun C ↦ (limitsLo C).eventually_const_lt (by linarith)
  have goodHi : ∀ᶠ n in atTop, ∀ C : Finset (Option P),
      (p n C + u n) / r n < h C + ε :=
    eventually_all.2 fun C ↦ (limitsHi C).eventually_lt_const (by linarith)
  obtain ⟨n,hδ,hlo,hhi⟩ := (((δlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1/4)).and
    (goodLo.and goodHi))).exists
  let R := b n * r n
  let α := exp (-(b n * (1 - 2 * δ n)))
  have rpos : 0 < r n := by dsimp [r]; linarith
  have Rpos : 0 < R := mul_pos (bpos n) rpos
  have Rlt : R < -log α := by
    dsimp [R, α, r]
    rw [log_exp, neg_neg]
    exact mul_lt_mul_of_pos_left (by linarith [δpos n]) (bpos n)
  let U (B : {A : Finset P // ¬auth A}) := (D n).restrict (B.val.image some)
  have : Nonempty {A : Finset P // ¬auth A} := ⟨⟨∅, access.empty⟩⟩
  have cap : AtomCap (D n).law ((D n).coordinate none) U α := flat_atomCap (flat n) auth α (by
    intro B hB
    dsimp [α]
    apply exp_le_exp.mpr
    have h₁ := (abs_lt.mp (near n (insert none (B.image some)))).1
    have h₂ := (abs_lt.mp (near n (B.image some))).2
    have gap := hs.forbidden B hB
    unfold cond at gap ⊢
    have hh : 1 - 2 * δ n ≤
        (D n).profile (insert none (B.image some)) / b n - (D n).profile (B.image some) / b n := by linarith
    rw [← sub_div] at hh
    have := (le_div_iff₀ (bpos n)).mp hh
    linarith)
  obtain ⟨c,hc,color⟩ := exactColoring (D n).law ((D n).coordinate none) U α R
    (positive n) (exp_pos _) cap Rpos Rlt
  let cost : ℝ := ∑ A : {A : Finset P // auth A}, (A.val.card : ℝ) * cond (D n).profile A.val
  have eqLo (C : Finset (Option P)) :
      ((D n).profile C - (D n).profile {none}) / R + 1 = (p n C - p n {none}) / r n + 1 := by
    dsimp [p, R]
    rw [← sub_div, div_div]
  have eqHi (C : Finset (Option P)) :
      ((D n).profile C + cost) / R = (p n C + u n) / r n := by
    have hu : u n = cost / b n := by
      simp only [u, cost, cond, p, ← sub_div, Finset.sum_div, mul_div_assoc]
    rw [hu]
    dsimp [p,R]
    rw [← add_div, div_div]
  let L (ℓ : ℕ) := (ℓ : ℝ) * log 2
  let m (ℓ : ℕ) := ⌈L ℓ / R⌉₊
  have Llim : Tendsto L atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < log (2 : ℝ))
  have Lpos (ℓ : ℕ) (hℓ : 0 < ℓ) : 0 < L ℓ := by dsimp [L]; positivity
  have mlim' : Tendsto (fun ℓ ↦ (m ℓ : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun ℓ ↦ Nat.le_ceil (L ℓ / R)) (Llim.atTop_div_const Rpos)
  have mlim : Tendsto m atTop atTop := tendsto_natCast_atTop_iff.mp mlim'
  have LInv : Tendsto (fun ℓ ↦ 1 / L ℓ) atTop (𝓝 0) := tendsto_const_nhds.div_atTop Llim
  have ratio : Tendsto (fun ℓ ↦ (m ℓ : ℝ) / L ℓ) atTop (𝓝 (1/R)) := by
    have hi := (tendsto_const_nhds (x := (1 : ℝ) / R)).add LInv
    rw [add_zero] at hi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with ℓ hℓ
      apply (le_div_iff₀ (Lpos ℓ hℓ)).mpr
      simpa only [one_div, inv_mul_eq_div] using Nat.le_ceil (L ℓ / R)
    · filter_upwards [eventually_gt_atTop 0] with ℓ hℓ
      have hL := Lpos ℓ hℓ
      have he : 1 / R + 1 / L ℓ = (L ℓ / R + 1) / L ℓ := by field_simp [Rpos.ne', hL.ne']
      rw [he]
      exact (div_le_div_iff_of_pos_right hL).mpr (Nat.ceil_lt_add_one (div_nonneg hL.le Rpos.le)).le
  have dlim : Tendsto (fun ℓ ↦ exp (-(c * (m ℓ : ℝ)))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (mlim'.const_mul_atTop hc)
  have loℓ : ∀ᶠ ℓ in atTop, ∀ C : Finset (Option P), h C - ε <
      (m ℓ : ℝ) / L ℓ * ((D n).profile C - (D n).profile {none}) + 1 - log 3 / L ℓ := by
    apply eventually_all.2
    intro C
    have p₁ := (ratio.mul_const ((D n).profile C - (D n).profile {none})).add
      (tendsto_const_nhds (x := (1 : ℝ)))
    have p₂ : Tendsto (fun ℓ ↦ log 3 / L ℓ) atTop (𝓝 0) := tendsto_const_nhds.div_atTop Llim
    have hlimit := p₁.sub p₂
    rw [sub_zero, one_div_mul_eq_div, eqLo] at hlimit
    exact hlimit.eventually_const_lt (hlo C)
  have hiℓ : ∀ᶠ ℓ in atTop, ∀ C : Finset (Option P),
      (m ℓ : ℝ) / L ℓ * ((D n).profile C + cost) < h C + ε := by
    apply eventually_all.2
    intro C
    have hlimit := ratio.mul_const ((D n).profile C + cost)
    rw [one_div_mul_eq_div, eqHi] at hlimit
    exact hlimit.eventually_lt_const (hhi C)
  filter_upwards [eventually_gt_atTop (0 : ℕ), mlim.eventually color,
    dlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2), loℓ, hiℓ]
    with ℓ hℓ hcolor hδℓ hloℓ hhiℓ
  let K : ℕ := 2 ^ ℓ
  have hK : 2 ≤ K := by
    simpa [K] using Nat.pow_le_pow_right (by omega : 0 < 2) (show 1 ≤ ℓ by omega)
  have Klog : log (K : ℝ) = L ℓ := by simp [K, L, log_pow]
  have Kle : (K : ℝ) ≤ exp (m ℓ * R) := by
    rw [← exp_log (by exact_mod_cast (show 0 < K by omega) : (0 : ℝ) < K), Klog]
    exact exp_le_exp.mpr ((div_le_iff₀ Rpos).mp (Nat.le_ceil (L ℓ / R)))
  obtain ⟨g,ν,bal,rat,close⟩ := hcolor K (by omega) Kle
  have close' (y) : |ν.prob y - blockMass (D n).law (m ℓ) y| ≤
      (1/2) * blockMass (D n).law (m ℓ) y :=
    (close y).trans (mul_le_mul_of_nonneg_right hδℓ.le ((block (D n) (m ℓ)).law.nonneg y))
  obtain ⟨S,perfect,bits,uniform,hrat,bounds⟩ :=
    realize_block access (D n) (flat n) (m ℓ) K hK g ν bal (rat (rational n)) close'
  refine ⟨S, ⟨perfect,bits,uniform,hrat,fun C ↦ ?_⟩⟩
  have hL := Lpos ℓ hℓ
  have lo : L ℓ * (h C - ε) ≤ (m ℓ : ℝ) * ((D n).profile C - (D n).profile {none}) + L ℓ - log 3 := by
    have h := mul_le_mul_of_nonneg_left (hloℓ C).le hL.le
    convert h using 1
    field_simp [hL.ne']
  have hi : (m ℓ : ℝ) * ((D n).profile C + cost) ≤ L ℓ * (h C + ε) := by
    have h := mul_le_mul_of_nonneg_left (hhiℓ C).le hL.le
    convert h using 1
    field_simp [hL.ne']
  exact ⟨fun x ↦ ((bounds C).1 x).trans (exp_le_exp.mpr (by rw [Klog]; exact neg_le_neg lo)),
    (bounds C).2.trans hi⟩

end
end Sharing
