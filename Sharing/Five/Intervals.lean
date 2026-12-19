import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Floor.Ring

open Real Finset
open scoped BigOperators

namespace Sharing.Five

def logArg (n : ℕ) : ℚ := ((n : ℚ) - 2 ^ n.log2) / ((n : ℚ) + 2 ^ n.log2)

def logPoly (x : ℚ) : ℚ := 2 * ∑ i ∈ range 14, x ^ (2*i+1) / (2*i+1)

def roundedDown (x : ℚ) : ℚ := (⌊10^9 * x⌋ : ℚ) / 10^9

def roundedUp (x : ℚ) : ℚ := (⌈10^9 * x⌉ : ℚ) / 10^9

theorem roundedDown_le (x : ℚ) : roundedDown x ≤ x := by
  exact (div_le_iff₀ (by norm_num)).mpr ((Int.floor_le _).trans_eq (mul_comm _ _))

theorem le_roundedUp (x : ℚ) : x ≤ roundedUp x := by
  exact (le_div_iff₀ (by norm_num)).mpr ((mul_comm _ _).trans_le (Int.le_ceil _))

def logLow (n : ℕ) : ℚ :=
  if n = 0 then 0 else
    roundedDown (n.log2 * (6931471803 / 10000000000) + logPoly (logArg n))

def logHigh (n : ℕ) : ℚ :=
  if n = 0 then 0 else
    roundedUp (n.log2 * (6931471808 / 10000000000) + logPoly (logArg n) +
      2 * (logArg n) ^ 29 / (1 - (logArg n)^2))

theorem log_interval (n : ℕ) : (logLow n : ℝ) ≤ log n ∧ log n ≤ (logHigh n : ℝ) := by
  by_cases h : n = 0
  · subst n
    simp [logLow, logHigh]
  let k := n.log2
  let p : ℝ := 2 ^ k
  let x : ℝ := (logArg n : ℝ)
  have ppos : 0 < p := by dsimp [p]; positivity
  have rn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h
  have hpn : p ≤ n := by
    have : 2 ^ k ≤ n := by
      apply le_of_not_gt
      intro e
      exact (lt_irrefl k) ((Nat.log2_lt h).2 e)
    change (2 : ℝ) ^ k ≤ (n : ℝ)
    exact_mod_cast this
  have xp : x = ((n : ℝ) - p) / ((n : ℝ) + p) := by
    simp only [x, logArg, Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast, p,k]
  have h₀ : 0 ≤ x := by rw [xp]; exact div_nonneg (sub_nonneg.mpr hpn) (add_pos rn ppos).le
  have hx : x < 1 := by rw [xp, div_lt_one (add_pos rn ppos)]; linarith
  have eq : p * ((1+x) / (1-x)) = n := by
    have hne : 1 - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx)
    rw [← mul_div_assoc]
    apply (div_eq_iff hne).mpr
    rw [xp]
    field_simp
    ring
  have hlog : log n = (k : ℝ) * log 2 + log ((1+x) / (1-x)) := by
    rw [← eq, log_mul ppos.ne' (div_pos (by linarith) (sub_pos.mpr hx)).ne',
      show p = (2 : ℝ)^k from rfl, log_pow]
  have hpoly : (logPoly (logArg n) : ℝ) = 2 * ∑ i ∈ range 14, x ^ (2*i+1) / (2*i+1) := by
    unfold logPoly
    push_cast
    rfl
  have flo : (6931471803 / 10000000000 : ℝ) = 0.6931471803 := by norm_num
  have fhi : (6931471808 / 10000000000 : ℝ) = 0.6931471808 := by norm_num
  have hlo : (n.log2 : ℝ) * (6931471803 / 10000000000) ≤ n.log2 * log 2 := by
    rw [flo]
    exact mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg _)
  have hhi : (n.log2 : ℝ) * log 2 ≤ n.log2 * (6931471808 / 10000000000) := by
    rw [fhi]
    exact mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg _)
  have hs₁ := sum_range_le_log_div h₀ hx 14
  have hs₂ := log_div_le_sum_range_add h₀ hx 14
  have hs₂' : 1 / 2 * log ((1 + x) / (1 - x)) ≤
      ∑ i ∈ range 14, x ^ (2 * i + 1) / (2*i+1) + x ^ 29 / (1 - x ^ 2) := hs₂
  dsimp only [k] at hlog
  rw [hlog]
  constructor
  · rw [logLow, ite_eq_right h]
    apply le_trans (Rat.cast_le.mpr (roundedDown_le _))
    push_cast
    rw [hpoly]
    linarith
  · rw [logHigh, ite_eq_right h]
    apply le_trans _ (Rat.cast_le.mpr (le_roundedUp _))
    push_cast
    rw [hpoly]
    change _ ≤ _ + 2 * x ^ 29 / (1 - x ^ 2)
    rw [mul_div_assoc]
    linarith only [hhi, hs₂']

end Sharing.Five
