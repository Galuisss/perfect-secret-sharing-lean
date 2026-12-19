import Sharing.RowDecay
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Sharing

noncomputable section

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [DecidableEq ι]

theorem sum_powerset_exp {κ : Type*} [Fintype κ] [DecidableEq κ] (x : ℝ) :
    (∑ S : Finset κ, x ^ S.card) = (1 + x) ^ Fintype.card κ := by
  have h := Fintype.prod_add (fun _ : κ => x) (fun _ => (1 : ℝ))
  simpa only [Finset.prod_const, Finset.card_univ, Finset.prod_const_one, one_pow, mul_one, add_comm x 1] using h.symm

theorem choose_base_pow {b : ℝ} (hb : 1 < b) {n : ℕ} (hn : 0 < n) :
    ∃ q : ℝ, 1 < q ∧ q ^ n = b := by
  let q := b ^ ((n : ℝ)⁻¹)
  have h : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨q, Real.one_lt_rpow hb (inv_pos.mpr h), ?_⟩
  rw [show q = b ^ ((n : ℝ)⁻¹) from rfl, ← Real.rpow_mul_natCast
    (zero_le_one.trans hb.le), inv_mul_cancel₀ h.ne', Real.rpow_one]

/-- Each alternating difference has expansions with arbitrarily small exponential rate. -/
theorem projectionDifference_expansions [Fintype ι]
    (Q : ι → Matrix Ω Ω ℝ) (hQ : ∀ i, Q i * Q i = Q i) (hQt : ∀ i, (Q i)ᵀ = Q i)
    {B ρ : ℝ} (hB : 1 ≤ B) (hρ : 0 < ρ) (hρ' : ρ < 1) (hB' : 1 ≤ ρ * B)
    (hgap : ∀ J : Finset ι, ∀ T ∈ closedProducts Q J, ‖T * orthProj (intersectionRange Q J)ᗮ‖ ≤ ρ) :
    ∀ (J : Finset ι) (b : ℝ), 1 < b → ∃ K : ℝ, 0 < K ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ],
      HasExpansion Q B (· = J) (projectionDifference (tensorPower κ ∘ Q) J) (K * b ^ Fintype.card κ) := by
  have hn (i) : ‖Q i‖ ≤ 1 := by
    rw [← orthProj_eq_of_hermitian_idempotent (hQt i) (hQ i)]
    exact orthProj_norm_le _
  intro J
  induction J using Finset.strongInduction with
  | H J ih =>
    intro b hb
    by_cases hJ₀ : J = ∅
    · subst J
      refine ⟨1, zero_lt_one, fun κ _ _ => ?_⟩
      rw [projectionDifference_empty]
      exact (HasExpansion.zero Q B _).mono (fun _ h => h) (by positivity)
    by_cases hJ₁ : J.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hJ₁
      refine ⟨1, zero_lt_one, fun κ _ _ => ?_⟩
      have hs : ((tensorPower κ ∘ Q) i)ᵀ = (tensorPower κ ∘ Q) i := by
        change (tensorPower κ (Q i))ᵀ = tensorPower κ (Q i)
        rw [tensorPower_transpose, hQt i]
      rw [projectionDifference_singleton (tensorPower κ ∘ Q) i hs
        (tensorPower_idempotent (hQ i))]
      exact (singleton_tensor_expansion Q i (hQ i) B).mono (fun _ h => h)
        (by rw [one_mul]; exact one_le_pow₀ hb.le)
    have hJ : 1 < J.card := by
      have hj : 0 < J.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hJ₀)
      omega
    let W := orthProj (intersectionRange Q J)
    let G := orthProj (intersectionRange Q J)ᗮ
    have hW : Wᵀ = W := orthProj_transpose _
    have hG : Gᵀ = G := orthProj_transpose _
    have hW' : W * W = W := orthProj_mul_self _
    have hG' : G * G = G := orthProj_mul_self _
    have hnG : ‖G‖ ≤ 1 := orthProj_norm_le _
    have hGc : G = 1 - W := orthProj_compl _
    have hSum : G + W = 1 := by rw [hGc]; abel
    have hWm : W ∈ closedProducts Q J := intersectionProjection_mem_closedProducts Q hQt hQ J
    have hWL (i) (hi : i ∈ J) : Q i * W = W := by
      have hLE : intersectionRange Q J ≤ matrixRange (Q i) :=
        iInf_le_of_le i (iInf_le_of_le hi le_rfl)
      have he := orthProj_mul_orthProj_of_le hLE
      rw [orthProj_eq_of_hermitian_idempotent (hQt i) (hQ i)] at he
      exact he
    have hWR (i) (hi : i ∈ J) : W * Q i = W := by
      simpa only [Matrix.transpose_mul, hW, hQt] using congrArg Matrix.transpose (hWL i hi)
    have hComm (i) (hi : i ∈ J) : Q i * G = G * Q i := by
      rw [hGc, mul_sub, sub_mul, mul_one, one_mul, hWL i hi, hWR i hi]
    let a := (1 + ρ⁻¹) / 2
    have ha : 1 < a := by
      have h := (one_lt_inv₀ hρ).mpr hρ'
      dsimp [a]
      linarith
    let r := ρ * a
    have hr : 0 < r := mul_pos hρ (zero_lt_one.trans ha)
    have hr' : r < 1 := by
      dsimp [r, a]
      rw [← mul_div_assoc, mul_add, mul_one, mul_inv_cancel₀ hρ.ne']
      linarith
    obtain ⟨K, hK, hSm⟩ := proper_expansion_uniform (zero_le_one.trans ha.le) J
      (fun S hSJ => ih S hSJ a ha)
    have hD := reduced_difference_norm Q hQ hn hJ hG hG' hnG hComm hB hρ.le hB'
      (zero_le_one.trans ha.le) (zero_le_one.trans hK) (hgap J) hSm
    obtain ⟨C, hC, hSplit⟩ := split_reduced_projection_uniform Q hQ hn hG hG' hnG hComm hB ha
      (zero_le_one.trans hK) hr.le hr' hSm hD
    obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (x := (b - 1) / (B * a))
      (div_pos (sub_pos.mpr hb) (mul_pos (zero_lt_one.trans_le hB) (zero_lt_one.trans ha))) hr'
    have hLt : B * a * r ^ (L + 1) ≤ b - 1 := by
      have hx := (lt_div_iff₀ (show 0 < B * a by positivity)).mp hL
      rw [mul_comm] at hx
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr'.le (Nat.le_succ L))
        (by positivity)).trans hx.le
    obtain ⟨q, hq, hqPow⟩ := choose_base_pow hb (Nat.succ_pos L)
    obtain ⟨M, hM, hMq⟩ := proper_expansion_uniform (zero_le_one.trans hq.le) J
      (fun S hSJ => ih S hSJ q hq)
    let C₁ : ℝ := 2 ^ J.card * M ^ (L + 1)
    let C₂ : ℝ := C * K ^ (L + 1)
    refine ⟨1 + (L : ℝ) * C₁ + C₂, by
      dsimp [C₁, C₂]
      positivity, ?_⟩
    intro κ _ _
    let N := Fintype.card κ
    let A := tensorPower κ ∘ Q
    let D := projectionDifference A J
    let F := sumProjection A J - D
    have hproper := hMq κ
    have hF : HasExpansion Q B (· ⊆ J) F ((2 : ℝ) ^ J.card * (M * q ^ N)) :=
      expanded_remainder (by positivity) hproper
    have hshort (j) (hj : j ∈ Finset.range L) :
        HasExpansion Q B (· = J) (D ^ (j+1) * F) (C₁ * b ^ N) := by
      have h := expanded_remainder_power hB hn hJ
        (fun i hi => hproper _ (Finset.erase_ssubset hi))
        (by positivity : 0 ≤ M * q ^ N) F hF j
      refine h.mono (fun _ h => h) ?_
      have hj' : j + 1 + 1 ≤ L + 1 := by have := Finset.mem_range.mp hj; omega
      have hN : 1 ≤ M * q ^ N := one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hq.le)
      calc
        _ = (2 : ℝ) ^ J.card * (M * q ^ N) ^ (j + 1 + 1) := by rw [pow_succ]; ring
        _ ≤ (2 : ℝ) ^ J.card * (M * q ^ N) ^ (L + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN hj') (by positivity)
        _ = C₁ * b ^ N := by
          dsimp [C₁]
          rw [mul_pow, ← pow_mul, Nat.mul_comm N, pow_mul, hqPow]
          ring
    have htail :
        HasExpansion Q B (· = J) (D ^ (L+1)) (C₂ * b ^ N) := by
      have h := termExpansion_tail Q G W (fun i _ => hQ i) (fun i _ => hQt i) hG hG' hW hW'
        hComm hWL hSum hWm (Nat.succ_pos L) B (zero_le_one.trans hB)
        (fun d => C * a ^ d) (fun E : Finset κ => by
          simpa only [Fintype.card_coe] using hSplit E)
      refine h.mono (fun _ h => h) ?_
      have hPoint (E : Finset κ) :
          B ^ E.card * (C * a ^ E.card * ‖projectionDifference (reduceTensor E Q G) J ^ (L+1)‖) ≤
            C₂ * (b - 1) ^ E.card := by
        have hd : ‖projectionDifference (reduceTensor E Q G) J‖ ≤ K * r ^ E.card := by
          simpa only [Fintype.card_coe] using hD E
        have hd' := (norm_pow_le (projectionDifference (reduceTensor E Q G) J) (L+1)).trans
          (pow_le_pow_left₀ (norm_nonneg _) hd _)
        calc
          _ ≤ B ^ E.card * (C * a ^ E.card * (K * r ^ E.card) ^ (L+1)) := by gcongr
          _ = C₂ * (B * a * r ^ (L+1)) ^ E.card := by
            have hp : (K * r ^ E.card) ^ (L + 1) = K ^ (L + 1) * (r ^ (L + 1)) ^ E.card := by
              rw [mul_pow, ← pow_mul r, ← pow_mul r, Nat.mul_comm E.card (L + 1)]
            rw [hp, show C₂ = C * K ^ (L + 1) from rfl]
            simp only [mul_pow (B * a), mul_pow B a]
            ring
          _ ≤ _ := by gcongr
      refine (Finset.sum_le_sum fun E _ => hPoint E).trans_eq ?_
      rw [← Finset.mul_sum, sum_powerset_exp]
      congr 2
      ring
    have hshort' := HasExpansion.sum (Finset.range L) _ _ hshort
    have hh := hshort'.add htail
    rw [← projectionDifference_telescoping A J L] at hh
    refine hh.mono (fun _ h => h) ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    nlinarith [show 0 ≤ b ^ N by positivity]

end

end Sharing
