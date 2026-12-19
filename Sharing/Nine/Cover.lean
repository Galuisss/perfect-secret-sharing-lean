import Mathlib
import Sharing.Flat

/-! Finite covering used for the Ahlswede–Körner extension. -/
open Finset CsirmazAudit

namespace Sharing.Nine

theorem finite_cover {U Z : Type} [Fintype U] [Fintype Z] [Nonempty Z]
    (good : U → Z → Prop) [DecidableRel good] {n : ℕ} {r : ℝ} (_hr : r ≤ 1)
    (hdensity : ∀ u, (#({z | ¬ good u z} : Finset Z) : ℝ) ≤
      (1-r) * Fintype.card Z)
    (hprob : (Fintype.card U : ℝ) * (1-r)^n < 1) :
    ∃ code : Fin n → Z, ∀ u : U, ∃ j : Fin n, good u (code j) := by
  classical
  let V (u : U) : Finset Z := {z | ¬ good u z}
  let bad (u : U) := Fintype.piFinset (fun _ : Fin n => V u)
  have hbad (u : U) :
      (bad u).card = (V u).card ^ n := by
    simp [bad, Fintype.card_piFinset]
  let B := Finset.univ.biUnion bad
  have hcard : (B.card : ℝ) < Fintype.card (Fin n → Z) := by
    calc
      _ ≤ ∑ u : U, ((bad u).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := (Finset.univ : Finset U)) (t := bad))
      _ ≤ ∑ _u : U, ((1-r) * (Fintype.card Z : ℝ))^n := by
        apply Finset.sum_le_sum
        intro u _
        rw [hbad, Nat.cast_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hdensity u) _
      _ < _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, ← mul_assoc,
          Fintype.card_fun, Nat.cast_pow, Fintype.card_fin]
        exact mul_lt_of_lt_one_left (by positivity) hprob
  have hnot : ∃ code : Fin n → Z, code ∉ B := by
    by_contra! hnone
    have he : B = Finset.univ := Finset.eq_univ_of_forall hnone
    rw [he, Finset.card_univ] at hcard
    exact (lt_irrefl _ hcard)
  obtain ⟨code,hcode⟩ := hnot
  refine ⟨code, fun u => ?_⟩
  by_contra! hn
  apply hcode
  exact Finset.mem_biUnion.mpr
    ⟨u, Finset.mem_univ u, Fintype.mem_piFinset.mpr (fun j => by simp [V, hn j])⟩

theorem covering_length {a ρ : ℝ} (ha : 1 ≤ a) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ n : ℕ, 0 < n ∧ a * (1 - ρ)^n < 1 ∧
      Real.log n ≤ -Real.log ρ + Real.log (2 + Real.log a) := by
  let x := (1 + Real.log a) / ρ
  let n := ⌈x⌉₊
  have hla : 0 ≤ Real.log a := Real.log_nonneg ha
  have hx : 0 < x := by dsimp [x]; positivity
  have hn : 0 < n := Nat.ceil_pos.mpr hx
  refine ⟨n, hn, ?_, ?_⟩
  · have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hρ1) ((show 1 - ρ ≤ Real.exp (-ρ) from by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-ρ))) n
    have hn' : x ≤ (n : ℝ) := Nat.le_ceil _
    have hm : 1 + Real.log a ≤ ρ * (n : ℝ) := by
      exact ((div_le_iff₀ hρ).mp hn').trans_eq (mul_comm _ _)
    calc
      _ ≤ a * (Real.exp (-ρ))^n := by
        exact mul_le_mul_of_nonneg_left (by simpa [sub_eq_add_neg] using hpow) (by positivity)
      _ = Real.exp (Real.log a - ρ * (n : ℝ)) := by
        rw [← Real.exp_nat_mul, Real.exp_sub, Real.exp_log (by positivity : 0 < a), mul_comm ρ]
        simp [Real.exp_neg, div_eq_mul_inv, mul_comm]
      _ < _ := Real.exp_lt_one_iff.mpr (by linarith)
  · have hna : (n : ℝ) ≤ (2 + Real.log a) / ρ := by
      have hceil := (Nat.ceil_lt_add_one (by linarith : 0 ≤ x)).le
      have h1 : 1 ≤ 1 / ρ := (le_div_iff₀ hρ).mpr (by simpa using hρ1)
      change (n : ℝ) ≤ (2 + Real.log a) / ρ
      calc
        _ ≤ x + 1 := hceil
        _ ≤ x + 1 / ρ := add_le_add_right h1 _
        _ = _ := by unfold x; rw [← add_div]; congr 1; ring
    have hu := Real.log_le_log (Nat.cast_pos.mpr hn) hna
    rw [Real.log_div (by positivity) hρ.ne'] at hu
    linarith

end Sharing.Nine
