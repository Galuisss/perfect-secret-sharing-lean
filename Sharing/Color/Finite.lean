import Sharing.Color.Moment
import Sharing.Color.Bounds

open scoped BigOperators Matrix Matrix.Norms.Operator NNReal
open Finset

namespace Sharing

variable {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq Ω] [DecidableEq A]
  {K L q : ℕ} {b α η : ℝ}

private def testVec (j : Option Ω) : Ω → ℝ :=
  match j with
  | none => 1
  | some y => Pi.single y 1

omit [Fintype Ω] in
private theorem testVec_abs (j : Option Ω) (z : Ω) : |testVec j z| ≤ 1 := by
  classical
  cases j with
  | none => simp [testVec]
  | some y =>
    by_cases h : z = y
    · subst z
      simp [testVec]
    · simp [testVec, Pi.single_eq_of_ne h]

private theorem color_tests [Nonempty Ω] (P : Matrix Ω Ω ℝ) (X : Ω → A)
    (B : ColoringBounds (Fintype.card Ω) K L q b α η)
    (hrow : ∀ z, ∑ y, |P z y| ≤ b)
    (hfiber : ∀ z x, ∑ y, (if X y = x then |P z y| else 0) ≤ b * α) :
    ∃ g : A → Fin K,
      ∀ (a : Fin K) (k : ℕ), 0 < k → k ≤ L →
        ∀ (z : Ω) (j : Option Ω),
          |((colorOperator P X g a ^ k).mulVec (testVec j)) z| ≤ η ^ k := by
  classical
  let Test := Fin L × Fin K × Ω × Option Ω
  let : Nonempty (Fin L) := ⟨⟨0, B.hL⟩⟩
  let : Nonempty (Fin K) := ⟨⟨0, B.hK⟩⟩
  have hcTest : (Fintype.card Test : ℝ) =
      (L : ℝ) * K * (Fintype.card Ω : ℝ) * ((Fintype.card Ω : ℝ) + 1) := by
    simp [Test, mul_assoc]
  have hpTest : 0 < (Fintype.card Test : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Test)
  have hpColors : 0 < (Fintype.card (A → Fin K) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (A → Fin K))
  let value (g : A → Fin K) (t : Test) :=
    |((colorOperator P X g t.2.1 ^ (t.1.val + 1)).mulVec (testVec t.2.2.2)) t.2.2.1|
  let energy (g : A → Fin K) (t : Test) :=
    value g t ^ (2*q) / η ^ (2*q*(t.1.val + 1))
  have he_nonneg (g : A → Fin K) (t : Test) : 0 ≤ energy g t := by
    unfold energy value
    have := B.hη
    positivity
  have htest (t : Test) :
      (∑ g, energy g t) / (Fintype.card (A → Fin K) : ℝ) <
        1 / (Fintype.card Test : ℝ) := by
    let k := t.1.val + 1
    have hk : 0 < k := Nat.zero_lt_succ _
    have hkL : k ≤ L := t.1.isLt
    have hmoment := color_moment P X t.2.1 (testVec t.2.2.2) t.2.2.1 k q
      B.hb B.hα B.hsmall hrow hfiber (testVec_abs _)
    have hηpow : 0 < η ^ (2*q*k) := pow_pos B.hη _
    have hu := B.hunion k hk hkL
    rw [← hcTest] at hu
    unfold energy value
    rw [← Finset.sum_div, div_right_comm]
    apply (div_lt_div_iff₀ hηpow hpTest).2
    rw [one_mul]
    have hm (K : ℕ) : (Fintype.card (A → Fin K) : ℝ) = (K : ℝ)^Fintype.card A := by simp
    rw [hm]
    exact (mul_le_mul_of_nonneg_right hmoment hpTest.le).trans_lt (by simpa [mul_comm] using hu)
  have hall : (∑ g : A → Fin K, ∑ t : Test, energy g t) /
      (Fintype.card (A → Fin K) : ℝ) < 1 := by
    rw [Finset.sum_comm, Finset.sum_div]
    calc
      _ < ∑ _t : Test, 1 / (Fintype.card Test : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun t _ => htest t
      _ = _ := by simp [ne_of_gt hpTest]
  by_contra! h
  have hbad (g : A → Fin K) : 1 ≤ ∑ t : Test, energy g t := by
    obtain ⟨a, k, hk, hkL, z, j, hbad⟩ := h g
    let t : Test := (⟨k - 1, by omega⟩, a, z, j)
    have htk : t.1.val + 1 = k := by dsimp [t]; omega
    have hval : η ^ k ≤ value g t := by
      apply le_of_lt
      simpa [value, htk, t, Nat.sub_add_cancel hk] using hbad
    have hener : 1 ≤ energy g t := by
      have hp := pow_pos B.hη (2*q*k)
      refine (le_div_iff₀ (by simpa only [htk] using hp)).2 ?_
      rw [one_mul, htk, Nat.mul_comm (2*q) k, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg B.hη.le k) hval _
    exact hener.trans (Finset.single_le_sum (fun i _ => he_nonneg g i) (Finset.mem_univ t))
  have hge : (Fintype.card (A → Fin K) : ℝ) ≤
      ∑ g : A → Fin K, ∑ t : Test, energy g t := by
    simpa using (Finset.sum_le_sum fun g (_ : g ∈ (Finset.univ : Finset (A → Fin K))) => hbad g)
  exact (not_lt_of_ge ((le_div_iff₀ hpColors).2 (by simpa using hge))) hall


private theorem bounded_power_solution (T : Matrix Ω Ω ℝ)
    (hL : 0 < L) (hη : 0 < η) (hhalf : η ≤ 1 / 2)
    (hc : ‖T ^ L‖ ≤ η)
    (hiter : ∀ k : ℕ, 0 < k → k ≤ L → ‖(T ^ k).mulVec 1‖ ≤ η ^ k) :
    ∃ w : Ω → ℝ, w - T.mulVec w = 1 ∧ ‖w - 1‖ ≤ (2 * ((L : ℝ) + 1)) * η := by
  classical
  let S : Matrix Ω Ω ℝ := ∑ i ∈ Finset.range L, T ^ i
  have hleft : (1 - T) * S = 1 - T ^ L := mul_neg_geom_sum T L
  have hright : S * (1 - T) = 1 - T ^ L := geom_sum_mul_neg T L
  let G : Matrix Ω Ω ℝ := ∑' i : ℕ, (T ^ L) ^ i
  have hinv : (1 - T ^ L) * G = 1 :=
    mul_neg_geom_series _ (hc.trans_lt (by linarith))
  let w := S.mulVec (G.mulVec 1)
  have hw : (1 - T).mulVec w = 1 := by
    change (1 - T).mulVec (S.mulVec (G.mulVec 1)) = 1
    rw [Matrix.mulVec_mulVec, hleft, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hw' : w - T.mulVec w = 1 := by simpa [Matrix.sub_mulVec] using hw
  refine ⟨w, hw', ?_⟩
  have hres : w - (T ^ L).mulVec w = S.mulVec 1 := by
    calc
      _ = (1 - T ^ L).mulVec w := by simp [Matrix.sub_mulVec]
      _ = S.mulVec ((1 - T).mulVec w) := by rw [Matrix.mulVec_mulVec w S (1 - T), hright]
      _ = S.mulVec 1 := congrArg S.mulVec hw
  have he : w - 1 = (S.mulVec 1 - 1) + (T ^ L).mulVec w := by
    rw [← hres]
    abel
  have hs : ‖S.mulVec 1 - 1‖ ≤ (L : ℝ) * η := by
    change ‖(∑ i ∈ Finset.range L, T ^ i).mulVec 1 - 1‖ ≤ _
    rw [Matrix.sum_mulVec,
      ← Finset.sum_erase_add (Finset.range L) _ (Finset.mem_range.mpr hL),
      pow_zero, Matrix.one_mulVec, add_sub_cancel_right]
    calc
      _ ≤ ∑ k ∈ (Finset.range L).erase 0, ‖(T ^ k).mulVec 1‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ (Finset.range L).erase 0, η := by
        apply Finset.sum_le_sum
        intro k hk
        obtain ⟨h0,hkL⟩ := Finset.mem_erase.mp hk
        have h0' := Nat.pos_of_ne_zero h0
        exact (hiter k h0' (Finset.mem_range.mp hkL).le).trans
          (by simpa using pow_le_pow_of_le_one hη.le (by linarith : η ≤ 1) h0')
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by
            have hn : #((Finset.range L).erase 0) ≤ L := by
              simpa using Finset.card_le_card (Finset.erase_subset 0 (Finset.range L))
            exact_mod_cast hn) hη.le
  have h1 : ‖(1 : Ω → ℝ)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp
  have htriangle : ‖w‖ ≤ ‖w - 1‖ + 1 := by
    calc
      ‖w‖ = ‖(w - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right h1 _)
  have hwL : ‖(T ^ L).mulVec w‖ ≤ η * (‖w - 1‖ + 1) :=
    (Matrix.linfty_opNorm_mulVec _ _).trans
      (mul_le_mul hc htriangle (norm_nonneg _) hη.le)
  have hwbound : ‖w - 1‖ ≤ (L : ℝ) * η + η * (‖w - 1‖ + 1) :=
    (congrArg norm he).le.trans ((norm_add_le _ _).trans (add_le_add hs hwL))
  have hhalf' : η * ‖w - 1‖ ≤ (1 / 2 : ℝ) * ‖w - 1‖ :=
    mul_le_mul_of_nonneg_right hhalf (norm_nonneg _)
  linarith [show η * (‖w - 1‖ + 1) = η * ‖w - 1‖ + η by ring]

private theorem matrix_opNorm_le_rows (M : Matrix Ω Ω ℝ) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ z, ∑ y, |M z y| ≤ r) : ‖M‖ ≤ r := by
  rw [Matrix.linfty_opNorm_def]
  change ((Finset.univ.sup fun z => ∑ y, ‖M z y‖₊ : ℝ≥0) : ℝ) ≤
    ((⟨r, hr⟩ : ℝ≥0) : ℝ)
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun z _ => NNReal.coe_le_coe.mp ?_)
  change ((∑ y, ‖M z y‖₊ : ℝ≥0) : ℝ) ≤ r
  simpa [NNReal.coe_sum, Real.norm_eq_abs] using h z

omit [Fintype A] [DecidableEq A] in
private theorem correction_from_tests [Nonempty Ω] (P : Matrix Ω Ω ℝ) (X : Ω → A)
    (g : A → Fin K) (a : Fin K) (B : ColoringBounds (Fintype.card Ω) K L q b α η)
    (hP : P * P = P) (hP1 : P.mulVec 1 = 1)
    (ht : ∀ k : ℕ, 0 < k → k ≤ L → ∀ (z : Ω) (j : Option Ω),
      |((colorOperator P X g a ^ k).mulVec (testVec j)) z| ≤ η ^ k) :
    ∃ w : Ω → ℝ,
      P.mulVec (fun y => if g (X y) = a then (K : ℝ) * w y else 0) = 1 ∧
      ∀ y, |w y - 1| ≤ (2 * ((L : ℝ) + 1)) * η := by
  classical
  let T := colorOperator P X g a
  have hen (y z : Ω) : |(T ^ L) z y| ≤ η ^ L := by
    simpa [testVec, Matrix.mulVec_single_one, T] using ht L B.hL le_rfl z (some y)
  have hc : ‖T ^ L‖ ≤ η := by
    apply le_trans (matrix_opNorm_le_rows (T ^ L) (by have := B.hη; positivity) _)
      B.hcontract
    intro z
    simpa [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum fun y (_ : y ∈ (Finset.univ : Finset Ω)) => hen y z)
  have hiter (k : ℕ) (hk : 0 < k) (hkL : k ≤ L) : ‖(T ^ k).mulVec 1‖ ≤ η ^ k :=
    (pi_norm_le_iff_of_nonneg (pow_nonneg B.hη.le _)).2 fun z => by
      simpa [Real.norm_eq_abs, testVec, T] using ht k hk hkL z none
  obtain ⟨w, hw, hbnd⟩ := bounded_power_solution T B.hL B.hη B.hhalf hc hiter
  refine ⟨w, ?_, ?_⟩
  · let M : Matrix Ω Ω ℝ := Matrix.diagonal (fun y => if g (X y) = a then (K : ℝ) else 0)
    have hT : T = P - P * M := by
      ext z y
      simp only [T, colorOperator, colorFactor, Matrix.sub_apply, Matrix.mul_diagonal, M]
      split_ifs <;> ring
    have hPT : P * T = T := by rw [hT, mul_sub, ← mul_assoc, hP]
    have hwP : P.mulVec w = w := by
      have hh := congrArg P.mulVec hw
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hPT, hP1] at hh
      exact sub_left_injective (hh.trans hw.symm)
    have hMw : M.mulVec w = fun y => if g (X y) = a then (K : ℝ) * w y else 0 := by
      ext y
      simp [M, Matrix.mulVec_diagonal, ite_mul]
    rw [← hMw, Matrix.mulVec_mulVec]
    rw [hT, Matrix.sub_mulVec, hwP] at hw
    simpa using hw
  · intro y
    have hn : 0 ≤ (2 * ((L : ℝ) + 1)) * η := by have := B.hη; positivity
    simpa [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg hn).1 hbnd y

/-- A coloring with a correction vector for each color, obtained from simultaneous row bounds. -/
theorem finite_exact_coloring (P : Matrix Ω Ω ℝ) (X : Ω → A)
    (B : ColoringBounds (Fintype.card Ω) K L q b α η)
    (hP : P * P = P) (hP1 : P.mulVec 1 = 1)
    (hrow : ∀ z, ∑ y, |P z y| ≤ b)
    (hfiber : ∀ z x, ∑ y, (if X y = x then |P z y| else 0) ≤ b * α) :
    ∃ (g : A → Fin K) (w : Fin K → Ω → ℝ),
      (∀ a, P.mulVec (fun y => if g (X y) = a then (K : ℝ) * w a y else 0) = 1) ∧
      (∀ a y, |w a y - 1| ≤ (2 * ((L : ℝ) + 1)) * η) := by
  classical
  cases isEmpty_or_nonempty Ω with
  | inl he =>
    refine ⟨fun _ => ⟨0, B.hK⟩, fun _ _ => 1, ?_, ?_⟩
    · intro a
      ext y
      exact isEmptyElim y
    · exact fun a y => isEmptyElim y
  | inr he =>
    obtain ⟨g, hg⟩ := color_tests P X B hrow hfiber
    have h := fun a => correction_from_tests P X g a B hP hP1 (hg a)
    choose w hw hs using h
    exact ⟨g, w, hw, hs⟩

end Sharing
