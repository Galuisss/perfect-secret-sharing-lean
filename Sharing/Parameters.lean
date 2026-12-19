import Sharing.ColorSpec
import Sharing.Color.Bounds

/-! Choosing fixed moment and contraction orders for the coloring argument. -/
open Filter Real Topology
namespace Sharing
noncomputable section

private theorem fifth {t : ℝ} (ht : 0 < t) (h1 : t < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r ^ 5 = t := by
  refine ⟨exp (log t / 5), exp_pos _, exp_lt_one_iff.mpr (by linarith [log_neg ht h1]), ?_⟩
  rw [← exp_nat_mul, show (5 : ℕ) * (log t / 5) = log t by norm_num; ring, exp_log ht]

private theorem choose_order {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (D : ℝ) (hD : 0 < D) :
    ∃ q : ℕ, 0 < q ∧ D * r ^ q < 1 := by
  obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hD) hr1
  refine ⟨q+1, by omega, ?_⟩
  rw [mul_comm, ← lt_div_iff₀ hD]
  exact (pow_le_pow_of_le_one hr.le hr1.le (Nat.le_succ q)).trans_lt hq

private theorem moment_budget {r t α D : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hα : 0 < α) (hD : 1 ≤ D) (hr1 : r < 1) (hr5 : r ^ 5 = t * α)
    {q k : ℕ} (hq : t * D ^ 2 * r ^ q < 1) (hk : 1 ≤ k) (C : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ m : ℕ in atTop, ∀ K : ℝ, 0 ≤ K → K ≤ t ^ m →
      C * K * D ^ m * (D ^ m + 1) * (r⁻¹ ^ m) ^ (2*q*k) *
        (K * α ^ m) ^ (q*k) < (r ^ m) ^ (2*q*k) := by
  have hd : 0 < D := by linarith
  have decay := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq).const_mul (2*C)
  rw [mul_zero] at decay
  filter_upwards [decay.eventually (gt_mem_nhds zero_lt_one)] with m hm
  intro K hK hKt
  have hD1 : D ^ m + 1 ≤ 2 * D ^ m := by linarith [one_le_pow₀ hD (n := m)]
  have bound : K * α ^ m ≤ (r ^ m) ^ 5 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hr5, mul_pow]
    exact mul_le_mul_of_nonneg_right hKt (by positivity)
  have hpow : (r⁻¹ ^ m) ^ (2*q*k) * ((r ^ m) ^ 5) ^ (q*k) =
      (r ^ (q*k)) ^ m * (r ^ m) ^ (2*q*k) := by
    rw [← pow_mul r (q*k), Nat.mul_comm (q*k) m, pow_mul r m (q*k), inv_pow, inv_pow,
      inv_mul_eq_iff_eq_mul₀ (by positivity), ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    ring
  calc
    _ ≤ C * t ^ m * D ^ m * (2 * D ^ m) * (r⁻¹ ^ m) ^ (2*q*k) *
        ((r ^ m) ^ 5) ^ (q*k) := by gcongr
    _ = 2*C * (t * D ^ 2 * r ^ (q*k)) ^ m * (r ^ m) ^ (2*q*k) := by
      rw [mul_assoc _ ((r⁻¹ ^ m) ^ (2*q*k)), hpow, mul_pow, mul_pow, ← pow_mul D, Nat.mul_comm 2 m, pow_mul]
      ring
    _ ≤ 2*C * (t * D ^ 2 * r ^ q) ^ m * (r ^ m) ^ (2*q*k) := by
      have : r ^ (q*k) ≤ r ^ q := pow_le_pow_of_le_one hr.le hr1.le (Nat.le_mul_of_pos_right q hk)
      gcongr
    _ < _ := mul_lt_of_lt_one_left (by positivity) hm

/-- Uniform in the number of colors up to the target rate. -/
theorem choose_parameters {α R : ℝ} (hα : 0 < α) (hR : R < -log α)
    (N : ℕ) (hN : 0 < N) :
    ∃ (a c : ℝ) (L q : ℕ), 1 < a ∧ 0 < c ∧
      ∀ᶠ m : ℕ in atTop, ∀ K : ℕ, 0 < K → (K : ℝ) ≤ exp (m * R) →
        ∃ η : ℝ, ColoringBounds (N ^ m) K L q (a ^ m) (α ^ m) η ∧
          2 * (L + 1 : ℝ) * η < exp (-(c * m)) ∧ exp (-(c * m)) < 1 := by
  have h1 : exp R * α < 1 := by
    rw [← exp_log hα, ← exp_add, exp_lt_one_iff]
    linarith
  obtain ⟨r, hr, hr1, hr5⟩ := fifth (by positivity) h1
  have hD : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨l, _, hl⟩ := choose_order hr hr1 N (by positivity)
  obtain ⟨q, hq, hq'⟩ := choose_order hr hr1 (exp R * (N : ℝ)^2) (by positivity)
  let L := l + 1
  let C (k : ℕ) : ℝ := (L : ℝ) * (2 * (((2*q*k : ℕ) : ℝ) + 1)) ^ (2*q*k)
  let c := -log r / 2
  have hc : 0 < c := by unfold c; linarith [log_neg hr hr1]
  refine ⟨r⁻¹, c, L, q, one_lt_inv₀ hr |>.mpr hr1, hc, ?_⟩
  have ev : ∀ᶠ m : ℕ in atTop, ∀ k ∈ Finset.Icc 1 L, ∀ K : ℝ, 0 ≤ K → K ≤ exp R ^ m →
      C k * K * (N : ℝ)^m * ((N : ℝ)^m + 1) * (r⁻¹ ^ m) ^ (2*q*k) *
        (K * α ^ m) ^ (q*k) < (r ^ m) ^ (2*q*k) := by
    rw [eventually_all_finset]
    exact fun k hk ↦ moment_budget hr (exp_pos _) hα hD hr1 hr5 hq'
      (Finset.mem_Icc.mp hk).1 _ (by unfold C; positivity)
  have e1 := tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1
  have e2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-c)).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos hc))).const_mul (2 * (L + 1 : ℝ))
  rw [mul_zero] at e2
  filter_upwards [ev, e1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)),
    e2.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop 0] with m hm hhalf he hm0
  intro K hK hKR
  rw [exp_nat_mul] at hKR
  have hη : exp (-(c * m)) = exp (-c) ^ m := by rw [← exp_nat_mul]; congr 1; ring
  have hrm : r ^ m = exp (-(c * m)) * exp (-(c * m)) := by
    rw [← exp_add, ← exp_log hr, ← exp_nat_mul]
    unfold c
    congr 1
    ring
  refine ⟨r ^ m, ⟨hK, Nat.succ_pos _, hq, by positivity, by positivity, ?_, by positivity,
    hhalf.le, ?_, ?_⟩, ?_, exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hc (Nat.cast_pos.mpr hm0)))⟩
  · exact (mul_le_mul_of_nonneg_right hKR (pow_nonneg hα.le m)).trans
      (by rw [← mul_pow]; exact pow_le_one₀ (by positivity) h1.le)
  · rw [Nat.cast_pow, show L = l+1 from rfl, pow_succ, ← mul_assoc]
    apply mul_le_of_le_one_left (by positivity)
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow]
    exact pow_le_one₀ (by positivity) hl.le
  · intro k hk hkL
    rw [Nat.cast_pow]
    convert hm k (Finset.mem_Icc.mpr ⟨hk,hkL⟩) K (by positivity) hKR using 1
    unfold C
    ring
  · rw [hrm, ← mul_assoc, hη]
    exact mul_lt_of_lt_one_left (by positivity) he
end
end Sharing
