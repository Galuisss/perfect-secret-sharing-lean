import Sharing.GapFormula
import Mathlib.Analysis.LocallyConvex.Separation

/-! Separation in a finite orthant and extraction of probability weights. -/
open CsirmazAudit Finset
namespace Sharing
noncomputable section
open scoped Classical

structure Weights (I : Type) [Fintype I] where
  w : I → ℝ
  pos : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

variable {I J : Type} [Fintype I] [Fintype J]
def Weights.mean (w : Weights I) (f : I → ℝ) : ℝ := ∑ i, w.w i * f i
def Weights.marginal (w : Weights I) (f : I → J) : Weights J where
  w := margin f w.w
  pos := fun j ↦ sum_nonneg fun i _ ↦ by split <;> simp [w.pos]
  total := (margin_total f w.w).trans w.total

theorem Weights.mean_marginal (w : Weights I) (f : I → J) (g : J → ℝ) :
    (w.marginal f).mean g = w.mean (g ∘ f) := by
  unfold Weights.mean Weights.marginal margin
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem Weights.mean_const (w : Weights I) (x : ℝ) : w.mean (fun _ ↦ x) = x := by
  rw [Weights.mean, ← sum_mul, w.total, one_mul]

theorem Weights.mean_le (w : Weights I) {f : I → ℝ} {x : ℝ} (h : ∀ i, f i ≤ x) :
    w.mean f ≤ x := by
  exact (sum_le_sum (s := univ) fun i _ ↦ mul_le_mul_of_nonneg_left (h i)
    (w.pos i)).trans_eq (w.mean_const x)

theorem separate_weights (T : Set (I → ℝ)) (ht : Convex ℝ T) (hz : 0 ∈ T)
    (h : ∀ v ∈ T, ∃ i, 0 ≤ v i) : ∃ w : Weights I, ∀ v ∈ T, 0 ≤ w.mean v := by
  let N : Set (I → ℝ) := {v | ∀ i, v i < 0}
  have cv : Convex ℝ N := by
    intro x hx y hy a b ha hb hab i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rcases eq_or_lt_of_le ha with h0|h0
    · have he : b = 1 := by linarith
      simpa [← h0,he] using hy i
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h0 (hx i))
        (mul_nonpos_of_nonneg_of_nonpos hb (hy i).le)
  have op : IsOpen N := by
    have e : N = ⋂ i : I, {v : I → ℝ | v i < 0} := by ext; simp [N]
    rw [e]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (continuous_apply _) continuous_const
  have dj : Disjoint N T := by
    rw [Set.disjoint_left]
    intro v hv ht'
    obtain ⟨i,hi⟩ := h v ht'
    exact hi.not_gt (hv i)
  obtain ⟨f,u,hN,hT⟩ := geometric_hahn_banach_open cv op ht dj
  have hu : u ≤ 0 := by simpa using hT _ hz
  have h1 : 0 < f 1 := by
    have := hN (-1) (fun _ ↦ by simp)
    rw [map_neg] at this
    linarith
  have hu0 : 0 ≤ u := by
    by_contra! hn
    have hh := hN ((u / f 1) • (1 : I → ℝ))
      (fun _ ↦ by simpa using div_neg_of_neg_of_pos hn h1)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ h1.ne'] at hh
    exact lt_irrefl _ hh
  let e (i : I) : I → ℝ := Pi.single i 1
  have he (i : I) : 0 ≤ f (e i) := by
    by_contra! hi
    have hn : f (e i) • (1 : I → ℝ) - f 1 • e i ∈ N := by
      intro j
      have hp : 0 ≤ e i j := by simp [e,Pi.single_apply]; split <;> norm_num
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one]
      exact sub_neg.mpr (hi.trans_le (mul_nonneg h1.le hp))
    have hh := hN _ hn
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self] at hh
    exact hu.not_gt hh
  have form (v : I → ℝ) : ∑ i, f (e i) / f 1 * v i = f v / f 1 := by
    have eq : ∑ i, v i • e i = v := by
      ext j
      simp [Finset.sum_apply,e,Pi.single_apply]
    conv_rhs => rw [← eq, map_sum]
    rw [sum_div]
    apply sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul]
    ring
  let w : Weights I := ⟨fun i ↦ f (e i) / f 1,fun i ↦ div_nonneg (he i) h1.le,
    by simpa [h1.ne'] using form 1⟩
  exact ⟨w,fun v hv ↦ (div_nonneg (hu0.trans (hT v hv)) h1.le).trans_eq (form v).symm⟩

end
end Sharing
