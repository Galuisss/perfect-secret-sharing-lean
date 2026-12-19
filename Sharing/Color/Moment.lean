import Mathlib

/-! Finite color moments, with repeated labels counted in path order. -/

open scoped BigOperators Matrix
open Finset

namespace Sharing

variable {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq Ω] [DecidableEq A]
  {K : ℕ}

/-- The multiplier in the correction equation for a single color. -/
def colorFactor (a : Fin K) (c : Fin K) : ℝ :=
  1 - (K : ℝ) * (if c = a then 1 else 0)

def colorOperator (P : Matrix Ω Ω ℝ) (X : Ω → A) (g : A → Fin K) (a : Fin K) :
    Matrix Ω Ω ℝ :=
  fun z y => P z y * colorFactor a (g (X y))

private theorem sum_colorFactor (a : Fin K) :
    ∑ c, colorFactor a c = 0 := by
  simp [colorFactor, sum_sub_distrib]

private theorem colorFactor_moment (a : Fin K) (j : ℕ) (hj : 0 < j) :
    (∑ c, |colorFactor a c| ^ j) / (K : ℝ) ≤ 2 * (K : ℝ) ^ (j - 1) := by
  have hK : 0 < (K : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt a.isLt
  have hK1 : 1 ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by have := a.isLt; omega)
  rw [div_le_iff₀ hK]
  have hexp : j - 1 + 1 = j := by omega
  rw [mul_assoc, ← pow_succ, hexp]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
  have hr : ∑ x ∈ (Finset.univ.erase a), |colorFactor a x| ^ j =
      (#(Finset.univ.erase a) : ℝ) := by
    refine (Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) ?_).trans ?_
    · intro c hc
      simp [colorFactor, (Finset.mem_erase.mp hc).1]
    · simp
  rw [hr]
  have hb : (#((Finset.univ : Finset (Fin K)).erase a) : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (Finset.card_le_card (Finset.erase_subset a Finset.univ)).trans
      (by simp : #(Finset.univ : Finset (Fin K)) ≤ K)
  have h₁ : (K : ℝ) ≤ (K : ℝ) ^ j := by
    simpa using (pow_le_pow_right₀ hK1 (show 1 ≤ j by omega))
  have h₂ : |colorFactor a a| ^ j ≤ (K : ℝ) ^ j := by
    apply pow_le_pow_left₀ (abs_nonneg _)
    simp [colorFactor, abs_of_nonpos (sub_nonpos.mpr hK1)]
  linarith

private theorem factor_moments {ι : Type*} [Fintype ι] (x : ι → A) (a : Fin K) :
    (∑ g : A → Fin K, ∏ i, colorFactor a (g (x i))) /
        (K : ℝ) ^ Fintype.card A =
      ∏ u : A, ((∑ c, colorFactor a c ^ #({i | x i = u} : Finset ι)) / (K : ℝ)) := by
  classical
  have hg (g : A → Fin K) :
      (∏ i, colorFactor a (g (x i))) =
        ∏ u : A, colorFactor a (g u) ^ #({i | x i = u} : Finset ι) := by
    simpa only [Finset.prod_const] using
      (Finset.prod_fiberwise' Finset.univ x (fun u => colorFactor a (g u))).symm
  simp_rw [hg, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  congr 1
  exact (Fintype.prod_sum (fun (u : A) (c : Fin K) =>
    colorFactor a c ^ #({i | x i = u} : Finset ι))).symm

private theorem factor_vanishes {ι : Type*} [Fintype ι] (x : ι → A) (a : Fin K)
    (h : ∃ u : A, #({i | x i = u} : Finset ι) = 1) :
    (∑ g : A → Fin K, ∏ i, colorFactor a (g (x i))) /
        (K : ℝ) ^ Fintype.card A = 0 := by
  rw [factor_moments]
  obtain ⟨u, hu⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ u) (by simp [hu, sum_colorFactor])

private theorem factor_bound {ι : Type*} [Fintype ι] (x : ι → A) (a : Fin K) :
    |(∑ g : A → Fin K, ∏ i, colorFactor a (g (x i))) /
        (K : ℝ) ^ Fintype.card A| ≤
      ∏ u ∈ Finset.univ.image x, (2 * (K : ℝ) ^ (#({i | x i = u} : Finset ι) - 1)) := by
  classical
  have hK : 0 < (K : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt a.isLt
  rw [factor_moments, Finset.abs_prod]
  have hzero (u : A) (hu : u ∉ Finset.univ.image x) :
      #({i | x i = u} : Finset ι) = 0 := by
    rw [Finset.card_eq_zero]
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hi
    exact hu (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image x))
    (fun u _ hu => by simp [hzero u hu, ne_of_gt hK])]
  apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro u hu
  rw [abs_div, abs_of_pos hK]
  apply le_trans (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hK.le)
  simp_rw [abs_pow]
  apply colorFactor_moment
  rw [Finset.card_pos]
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  exact ⟨i, by simp⟩


private def pathPrefix {n : ℕ} (ys : Fin n → Ω) (i : Fin n) : Fin i.val → Ω :=
  fun j => ys ⟨j.val, j.isLt.trans i.isLt⟩

omit [Fintype Ω] [DecidableEq Ω] in
private theorem pathPrefix_snoc_castSucc {n : ℕ} (ys : Fin n → Ω) (y : Ω) (i : Fin n) :
    pathPrefix (Fin.snoc ys y) i.castSucc = pathPrefix ys i := by
  funext j
  exact @Fin.snoc_castSucc n (fun _ => Ω) y ys ⟨j.val, j.isLt.trans i.isLt⟩

omit [Fintype Ω] [DecidableEq Ω] in
private theorem pathPrefix_snoc_last {n : ℕ} (ys : Fin n → Ω) (y : Ω) :
    pathPrefix (Fin.snoc ys y) (Fin.last n) = ys := by
  funext j
  exact @Fin.snoc_castSucc n (fun _ => Ω) y ys j

omit [DecidableEq Ω] in
/-- Sum backwards, using a row bound uniform in the pathPrefix. -/
private theorem triangular_sum_le (n : ℕ) (B : (i : Fin n) → (Fin i.val → Ω) → Ω → ℝ)
    (b : Fin n → ℝ) (hB : ∀ i p y, 0 ≤ B i p y) (hb : ∀ i, 0 ≤ b i)
    (hs : ∀ i p, ∑ y, B i p y ≤ b i) :
    (∑ ys : Fin n → Ω, ∏ i, B i (pathPrefix ys i) (ys i)) ≤ ∏ i, b i := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => Ω)).sum_comp, Fin.prod_univ_castSucc,
      Fintype.sum_prod_type]
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.prod_univ_castSucc,
      pathPrefix_snoc_castSucc, pathPrefix_snoc_last, Fin.snoc_castSucc, Fin.snoc_last]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    apply le_trans (Finset.sum_le_sum fun ys _ =>
      mul_le_mul_of_nonneg_left (hs (Fin.last n) ys)
        (Finset.prod_nonneg fun i _ => hB i.castSucc _ _))
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (hb (Fin.last n))
    apply ih (fun i => B i.castSucc) (fun i => b i.castSucc)
    · exact fun i => hB i.castSucc
    · exact fun i => hb i.castSucc
    · exact fun i => hs i.castSucc

private abbrev Pattern (n : ℕ) := (i : Fin n) → Option (Fin i.val)

private noncomputable def repeatPattern {n : ℕ} (x : Fin n → A) : Pattern n := by
  classical
  exact fun i => if h : ∃ j : Fin i.val, x ⟨j, j.isLt.trans i.isLt⟩ = x i then
    some h.choose else none

omit [Fintype A] in
private theorem repeatPattern_none {n : ℕ} (x : Fin n → A) (i : Fin n) :
    repeatPattern x i = none ↔ ∀ j : Fin n, j < i → x j ≠ x i := by
  classical
  simp only [repeatPattern]
  split_ifs with h
  · exact iff_of_false (by simp) (by
      obtain ⟨j, hj⟩ := h
      intro h'
      exact h' ⟨j, j.isLt.trans i.isLt⟩ j.isLt hj)
  · simp only [true_iff]
    intro j hj he
    exact h ⟨⟨j, hj⟩, he⟩

omit [Fintype A] in
private theorem repeatPattern_correct {n : ℕ} (x : Fin n → A) (i : Fin n)
    (j : Fin i.val) (h : repeatPattern x i = some j) :
    x ⟨j, j.isLt.trans i.isLt⟩ = x i := by
  classical
  unfold repeatPattern at h
  split at h
  · next he =>
    have hj : he.choose = j := Option.some.inj h
    rw [← hj]
    exact he.choose_spec
  · simp at h

omit [Fintype A] in
private theorem repeatPattern_first_card {n : ℕ} (x : Fin n → A) :
    #({i | repeatPattern x i = none} : Finset (Fin n)) = #(Finset.univ.image x) := by
  classical
  let s : Finset (Fin n) := {i | repeatPattern x i = none}
  have hins : Set.InjOn x s := by
    intro i hi j hj he
    have hi' := (repeatPattern_none x i).mp (Finset.mem_filter.mp hi).2
    have hj' := (repeatPattern_none x j).mp (Finset.mem_filter.mp hj).2
    exact le_antisymm (le_of_not_gt fun h => hi' j h he.symm)
      (le_of_not_gt fun h => hj' i h he)
  rw [← Finset.card_image_of_injOn hins]
  congr 1
  apply Finset.Subset.antisymm (Finset.image_subset_image (Finset.subset_univ _))
  intro u hu
  let t : Finset (Fin n) := {i | x i = u}
  have ht : t.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hu
    exact ⟨i, by simp [t, hi]⟩
  let i := t.min' ht
  have hi : x i = u := (Finset.mem_filter.mp (t.min'_mem ht)).2
  apply Finset.mem_image.mpr
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (repeatPattern_none x i).mpr ?_⟩, hi⟩
  intro j hj he
  exact (not_le_of_gt hj) (t.min'_le j (by simp [t, he, hi]))

private def repeatCount {n : ℕ} (r : Pattern n) : ℕ :=
  #({i | r i ≠ none} : Finset (Fin n))

omit [Fintype A] in
private theorem repeatCount_actual {n : ℕ} (x : Fin n → A) :
    repeatCount (repeatPattern x) = n - #(Finset.univ.image x) := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin n => repeatPattern x i = none)
  change #({i | repeatPattern x i = none} : Finset (Fin n)) +
    repeatCount (repeatPattern x) = _ at h
  rw [repeatPattern_first_card] at h
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

omit [Fintype A] in
private theorem fiber_card_sum {n : ℕ} (x : Fin n → A) :
    (∑ u ∈ Finset.univ.image x, #({i | x i = u} : Finset (Fin n))) = n := by
  classical
  simpa using (Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n))) (t := Finset.univ.image x)
    (g := x) (fun i hi => Finset.mem_image_of_mem x hi) (fun _ => (1 : ℕ)))

omit [Fintype A] in
private theorem fiber_count_ge {n : ℕ} (x : Fin n → A)
    (h : ¬ ∃ u : A, #({i | x i = u} : Finset (Fin n)) = 1) :
    n / 2 ≤ repeatCount (repeatPattern x) := by
  classical
  rw [repeatCount_actual]
  have hb : ∑ u ∈ Finset.univ.image x, (2 : ℕ) ≤
      ∑ u ∈ Finset.univ.image x, #({i | x i = u} : Finset (Fin n)) := by
    apply Finset.sum_le_sum
    intro u hu
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hu
    have hp : 0 < #({j | x j = u} : Finset (Fin n)) :=
      Finset.card_pos.mpr ⟨i, by simp [hi]⟩
    have hn : #({i | x i = u} : Finset (Fin n)) ≠ 1 := fun he => h ⟨u, he⟩
    omega
  rw [fiber_card_sum] at hb
  simp only [Finset.sum_const, smul_eq_mul] at hb
  omega

private theorem factor_bound_repeat {n : ℕ} (x : Fin n → A) (a : Fin K) :
    |(∑ g : A → Fin K, ∏ i, colorFactor a (g (x i))) /
        (K : ℝ) ^ Fintype.card A| ≤ (2 : ℝ)^n * (K : ℝ) ^ repeatCount (repeatPattern x) := by
  classical
  apply le_trans (factor_bound x a)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, repeatCount_actual]
  have hp (u : A) (hu : u ∈ Finset.univ.image x) :
      1 ≤ #({i | x i = u} : Finset (Fin n)) := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hu
    exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
  have hx := Finset.sum_tsub_distrib (Finset.univ.image x) (g := fun _ => 1) hp
  rw [fiber_card_sum, Finset.sum_const, smul_eq_mul, mul_one] at hx
  rw [hx]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg _) _)
  apply pow_le_pow_right₀ (by norm_num)
  simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := x))


private def patternWeight {n : ℕ} (P : Matrix Ω Ω ℝ) (X : Ω → A)
    (source : (i : Fin n) → (Fin i.val → Ω) → Ω)
    (r : Pattern n) (i : Fin n) (p : Fin i.val → Ω) (y : Ω) (K : ℕ) : ℝ :=
  |P (source i p) y| *
    match r i with
    | none => 1
    | some j => if X y = X (p j) then (K : ℝ) else 0

omit [Fintype Ω] [Fintype A] [DecidableEq Ω] in
private theorem patternWeight_nonneg {n : ℕ} (P : Matrix Ω Ω ℝ) (X : Ω → A)
    (source : (i : Fin n) → (Fin i.val → Ω) → Ω)
    (r : Pattern n) (i : Fin n) (p : Fin i.val → Ω) (y : Ω) (K : ℕ) :
    0 ≤ patternWeight P X source r i p y K := by
  refine mul_nonneg (abs_nonneg _) ?_
  cases r i <;> simp
  positivity

omit [Fintype Ω] [DecidableEq Ω] in
omit [Fintype A] in
private theorem patternWeight_actual {n : ℕ} (P : Matrix Ω Ω ℝ) (X : Ω → A)
    (source : (i : Fin n) → (Fin i.val → Ω) → Ω) (ys : Fin n → Ω) (K : ℕ) :
    (∏ i, patternWeight P X source (repeatPattern (X ∘ ys)) i (pathPrefix ys i) (ys i) K) =
      (∏ i, |P (source i (pathPrefix ys i)) (ys i)|) *
        (K : ℝ) ^ repeatCount (repeatPattern (X ∘ ys)) := by
  classical
  unfold patternWeight
  rw [Finset.prod_mul_distrib]
  congr 1
  unfold repeatCount
  rw [← Finset.prod_const, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  cases hr : repeatPattern (X ∘ ys) i with
  | none => simp
  | some j =>
    have h := repeatPattern_correct (X ∘ ys) i j hr
    change X (pathPrefix ys i j) = X (ys i) at h
    simp [h]

omit [Fintype A] [DecidableEq Ω] in
private theorem patternWeight_sum {n : ℕ} (P : Matrix Ω Ω ℝ) (X : Ω → A)
    (source : (i : Fin n) → (Fin i.val → Ω) → Ω) (r : Pattern n) (K : ℕ)
    {b α : ℝ} (hb : 0 ≤ b) (hα : 0 ≤ α)
    (hrow : ∀ z, ∑ y, |P z y| ≤ b)
    (hfiber : ∀ z x, ∑ y, (if X y = x then |P z y| else 0) ≤ b * α) :
    (∑ ys : Fin n → Ω, ∏ i, patternWeight P X source r i (pathPrefix ys i) (ys i) K) ≤
      b ^ n * ((K : ℝ) * α) ^ repeatCount r := by
  classical
  let B i := b * (if r i = none then 1 else (K : ℝ) * α)
  have hB (i : Fin n) : 0 ≤ B i := by
    apply mul_nonneg hb
    split_ifs <;> positivity
  have hs (i : Fin n) (p : Fin i.val → Ω) :
      ∑ y, patternWeight P X source r i p y K ≤ B i := by
    cases hr : r i with
    | none => simpa [patternWeight, B, hr] using hrow (source i p)
    | some j =>
      have he (y : Ω) : patternWeight P X source r i p y K =
          (if X y = X (p j) then |P (source i p) y| else 0) * (K : ℝ) := by
        simp only [patternWeight, hr]
        split_ifs <;> simp
      simp_rw [he, ← Finset.sum_mul]
      simpa [B, hr, mul_left_comm (K : ℝ), mul_comm α, mul_assoc] using
        mul_le_mul_of_nonneg_right (hfiber (source i p) (X (p j))) (Nat.cast_nonneg K)
  refine (triangular_sum_le n _ B (fun i p y => patternWeight_nonneg P X source r i p y K)
    hB hs).trans (le_of_eq ?_)
  unfold B repeatCount
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.prod_const, Finset.prod_filter]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by split_ifs <;> simp_all

private theorem card_pattern_le (n : ℕ) : Fintype.card (Pattern n) ≤ (n + 1) ^ n := by
  calc
    _ = ∏ i : Fin n, Fintype.card (Option (Fin i.val)) := Fintype.card_pi
    _ ≤ ∏ _i : Fin n, (n + 1) := by
      gcongr with i
      simp only [Fintype.card_option, Fintype.card_fin]
      omega
    _ = _ := by simp

omit [DecidableEq Ω] in
private theorem word_moment {n : ℕ} (P : Matrix Ω Ω ℝ) (X : Ω → A)
    (source : (i : Fin n) → (Fin i.val → Ω) → Ω) (a : Fin K)
    (C : (Fin n → Ω) → ℝ) {b α : ℝ} (hb : 0 ≤ b) (hα : 0 ≤ α)
    (hsmall : (K : ℝ) * α ≤ 1)
    (hrow : ∀ z, ∑ y, |P z y| ≤ b)
    (hfiber : ∀ z x, ∑ y, (if X y = x then |P z y| else 0) ≤ b * α)
    (hC : ∀ ys, |C ys| ≤ ∏ i, |P (source i (pathPrefix ys i)) (ys i)|) :
    (∑ ys : Fin n → Ω, C ys *
      ((∑ g : A → Fin K, ∏ i, colorFactor a (g (X (ys i)))) /
        (K : ℝ) ^ Fintype.card A)) ≤
      (2 * ((n : ℝ) + 1)) ^ n * b ^ n * ((K : ℝ) * α) ^ (n / 2) := by
  classical
  let D (r : Pattern n) (ys : Fin n → Ω) :=
    if n / 2 ≤ repeatCount r then
      ∏ i, patternWeight P X source r i (pathPrefix ys i) (ys i) K else 0
  have hD (r : Pattern n) (ys : Fin n → Ω) : 0 ≤ D r ys := by
    unfold D
    split_ifs
    · exact Finset.prod_nonneg fun i _ => patternWeight_nonneg P X source r i _ _ _
    · exact le_rfl
  have hentry (ys : Fin n → Ω) :
      C ys * ((∑ g : A → Fin K, ∏ i, colorFactor a (g (X (ys i)))) /
        (K : ℝ) ^ Fintype.card A) ≤ (2 : ℝ) ^ n * ∑ r, D r ys := by
    by_cases hh : ∃ u : A, #({i | (X ∘ ys) i = u} : Finset (Fin n)) = 1
    · have he := factor_vanishes (X ∘ ys) a hh
      simp only [Function.comp_apply] at he
      rw [he, mul_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => hD r ys)
    · let r := repeatPattern (X ∘ ys)
      have hr : n / 2 ≤ repeatCount r := fiber_count_ge (X ∘ ys) hh
      calc
        _ ≤ |C ys * ((∑ g : A → Fin K, ∏ i, colorFactor a (g (X (ys i)))) /
            (K : ℝ) ^ Fintype.card A)| := le_abs_self _
        _ ≤ (∏ i, |P (source i (pathPrefix ys i)) (ys i)|) *
            ((2 : ℝ) ^ n * (K : ℝ) ^ repeatCount r) := by
          rw [abs_mul]
          apply mul_le_mul (hC ys) (factor_bound_repeat (X ∘ ys) a) (abs_nonneg _)
          exact Finset.prod_nonneg fun _ _ => abs_nonneg _
        _ = (2 : ℝ) ^ n * D r ys := by
          change _ = (2 : ℝ) ^ n *
            (if n / 2 ≤ repeatCount r then ∏ i,
              patternWeight P X source r i (pathPrefix ys i) (ys i) K else 0)
          rw [ite_eq_left hr]
          unfold r
          rw [patternWeight_actual]
          ring
        _ ≤ (2 : ℝ) ^ n * ∑ s, D s ys := by
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun s _ => hD s ys) (Finset.mem_univ r)) (by positivity)
  have hsum (r : Pattern n) :
      ∑ ys, D r ys ≤ b ^ n * ((K : ℝ) * α) ^ (n / 2) := by
    by_cases hh : n / 2 ≤ repeatCount r
    · simp_rw [D, ite_eq_left hh]
      exact (patternWeight_sum P X source r K hb hα hrow hfiber).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (mul_nonneg (Nat.cast_nonneg _) hα) hsmall hh) (pow_nonneg hb _))
    · simp only [D, ite_eq_right hh, Finset.sum_const_zero]
      positivity
  calc
    _ ≤ ∑ ys, (2 : ℝ) ^ n * ∑ r, D r ys := Finset.sum_le_sum fun ys _ => hentry ys
    _ = (2 : ℝ) ^ n * ∑ r, ∑ ys, D r ys := by
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ (2 : ℝ) ^ n * ∑ _r : Pattern n, (b ^ n * ((K : ℝ) * α) ^ (n / 2)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hsum r) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow (2 : ℝ) ((n : ℝ) + 1) n]
      have hc : (Fintype.card (Pattern n) : ℝ) ≤ ((n : ℝ) + 1) ^ n := by
        exact_mod_cast card_pattern_le n
      calc
        _ ≤ (2 : ℝ) ^ n * (((n : ℝ) + 1) ^ n *
              (b ^ n * ((K : ℝ) * α) ^ (n / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
        _ = _ := by ring


private def walkStart {k : ℕ} (z : Ω) (ys : Fin k → Ω) (i : Fin k) : Ω :=
  if _h : 0 < i.val then ys ⟨i.val - 1, (Nat.sub_le ..).trans_lt i.isLt⟩ else z

private def walkEnd {k : ℕ} (z : Ω) (ys : Fin k → Ω) : Ω :=
  if h : 0 < k then ys ⟨k - 1, Nat.sub_lt h Nat.one_pos⟩ else z

omit [Fintype Ω] [DecidableEq Ω] in
private theorem walkStart_cons_succ {k : ℕ} (z y : Ω) (ys : Fin k → Ω) (i : Fin k) :
    walkStart z (Fin.cons y ys) i.succ = walkStart y ys i := by
  unfold walkStart
  rw [dite_eq_left (by simp)]
  split
  · next hi =>
    let j : Fin k := ⟨i.val - 1, (Nat.sub_le ..).trans_lt i.isLt⟩
    have hj : (⟨i.succ.val - 1, (Nat.sub_le ..).trans_lt i.succ.isLt⟩ : Fin (k + 1)) = j.succ := by
      apply Fin.ext
      simp [j]
      omega
    rw [hj, Fin.cons_succ]
  · next hi =>
    have hj : (⟨i.succ.val - 1, (Nat.sub_le ..).trans_lt i.succ.isLt⟩ : Fin (k + 1)) = 0 := by
      apply Fin.ext
      simp
      omega
    rw [hj, Fin.cons_zero]

omit [Fintype Ω] [DecidableEq Ω] in
private theorem walkEnd_cons {k : ℕ} (z y : Ω) (ys : Fin k → Ω) :
    walkEnd z (Fin.cons y ys) = walkEnd y ys := by
  unfold walkEnd
  rw [dite_eq_left (by omega : 0 < k + 1)]
  split
  · next hk =>
    let j : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
    have hj : (⟨k + 1 - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ : Fin (k + 1)) = j.succ := by
      apply Fin.ext
      simp [j]
      omega
    rw [hj, Fin.cons_succ]
  · next hk =>
    have hj : (⟨k + 1 - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ : Fin (k + 1)) = 0 := by
      apply Fin.ext
      simp
      omega
    rw [hj, Fin.cons_zero]

private theorem mulVec_pow_paths (M : Matrix Ω Ω ℝ) (f : Ω → ℝ) (k : ℕ) (z : Ω) :
    ((M ^ k).mulVec f) z =
      ∑ ys : Fin k → Ω, (∏ i, M (walkStart z ys i) (ys i)) * f (walkEnd z ys) := by
  classical
  induction k generalizing z with
  | zero => simp [walkEnd, Matrix.one_mulVec]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct,
      ← (Fin.consEquiv (fun _ : Fin (k + 1) => Ω)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      walkStart_cons_succ, walkEnd_cons]
    have hz (y : Ω) (p : Fin k → Ω) : walkStart z (Fin.cons y p) 0 = z := rfl
    simp_rw [hz, ih, Finset.mul_sum, mul_assoc]

private def manyPaths (r k : ℕ) : (Fin (r * k) → Ω) ≃ (Fin r → Fin k → Ω) where
  toFun ys u i := ys (finProdFinEquiv (u, i))
  invFun ps i := ps (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  left_inv ys := by
    funext i
    exact congrArg ys (finProdFinEquiv.apply_symm_apply i)
  right_inv ps := by funext u i; simp

private def flattenedSource (z : Ω) (k : ℕ) {n : ℕ}
    (i : Fin n) (p : Fin i.val → Ω) : Ω :=
  if i.val % k = 0 then z
  else if h : 0 < i.val then p ⟨i.val - 1, Nat.sub_lt h Nat.one_pos⟩ else z

omit [Fintype Ω] [DecidableEq Ω] in
private theorem flattenedSource_eq {r k : ℕ} (z : Ω)
    (ys : Fin (r * k) → Ω) (u : Fin r) (i : Fin k) :
    flattenedSource z k (finProdFinEquiv (u, i)) (pathPrefix ys (finProdFinEquiv (u, i))) =
      walkStart z (manyPaths r k ys u) i := by
  unfold flattenedSource walkStart
  have hm : (finProdFinEquiv (u, i)).val % k = i.val := by
    change (i.val + k * u.val) % k = i.val
    simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  rw [hm]
  by_cases hi : 0 < i.val
  · have hp : 0 < (finProdFinEquiv (u, i)).val := by
      change 0 < i.val + k * u.val
      omega
    simp only [ite_eq_right (Nat.ne_of_gt hi), dite_eq_left hp, dite_eq_left hi]
    unfold pathPrefix manyPaths
    congr 1
    apply Fin.ext
    change (i.val + k * u.val) - 1 = i.val - 1 + k * u.val
    omega
  · rw [ite_eq_left (show i.val = 0 by omega), dite_eq_right hi]

private theorem manyPaths_prod {r k : ℕ} (F : Fin (r * k) → ℝ) :
    (∏ u : Fin r, ∏ i : Fin k, F (finProdFinEquiv (u, i))) = ∏ j, F j := by
  rw [← Fintype.prod_prod_type']
  exact finProdFinEquiv.prod_comp F

omit [Fintype A] [DecidableEq A] in
private theorem color_pow_expansion (P : Matrix Ω Ω ℝ) (X : Ω → A)
    (g : A → Fin K) (a : Fin K) (f : Ω → ℝ) (z : Ω) (r k : ℕ) :
    |(((colorOperator P X g a) ^ k).mulVec f) z| ^ (2 * r) =
      ∑ ys : Fin (2*r*k) → Ω,
        ((∏ i, P (flattenedSource z k i (pathPrefix ys i)) (ys i)) *
          (∏ u : Fin (2*r), f (walkEnd z (manyPaths (2*r) k ys u)))) *
        (∏ i, colorFactor a (g (X (ys i)))) := by
  classical
  rw [show ∀ x : ℝ, |x| ^ (2 * r) = x ^ (2 * r) by
    intro x
    rw [pow_mul, pow_mul, sq_abs]]
  rw [mulVec_pow_paths, Fintype.sum_pow, ← (manyPaths (2*r) k).sum_comp]
  apply Finset.sum_congr rfl
  intro ys _
  simp_rw [colorOperator, Finset.prod_mul_distrib]
  have hP : (∏ u : Fin (2*r), ∏ i : Fin k,
      P (walkStart z (manyPaths (2*r) k ys u) i) (manyPaths (2*r) k ys u i)) =
        ∏ i, P (flattenedSource z k i (pathPrefix ys i)) (ys i) := by
    rw [← manyPaths_prod (fun i => P (flattenedSource z k i (pathPrefix ys i)) (ys i))]
    apply Finset.prod_congr rfl
    intro u _
    apply Finset.prod_congr rfl
    intro i _
    rw [flattenedSource_eq]
    rfl
  have hD : (∏ u : Fin (2*r), ∏ i : Fin k,
      colorFactor a (g (X (manyPaths (2*r) k ys u i)))) =
      ∏ i, colorFactor a (g (X (ys i))) := manyPaths_prod (fun i => colorFactor a (g (X (ys i))))
  rw [hP, hD]
  ring

/-- A finite high-moment bound for powers of the coloring operator. -/
theorem color_moment (P : Matrix Ω Ω ℝ) (X : Ω → A)
    (a : Fin K) (f : Ω → ℝ) (z : Ω) (k q : ℕ) {b α : ℝ}
    (hb : 0 ≤ b) (hα : 0 ≤ α) (hsmall : (K : ℝ) * α ≤ 1)
    (hrow : ∀ z, ∑ y, |P z y| ≤ b)
    (hfiber : ∀ z x, ∑ y, (if X y = x then |P z y| else 0) ≤ b * α)
    (hf : ∀ y, |f y| ≤ 1) :
    (∑ g : A → Fin K, |(((colorOperator P X g a) ^ k).mulVec f) z| ^ (2*q)) /
        (K : ℝ) ^ Fintype.card A ≤
      (2 * (((2*q*k : ℕ) : ℝ) + 1)) ^ (2*q*k) * b ^ (2*q*k) *
        ((K : ℝ) * α) ^ (q*k) := by
  classical
  let C (ys : Fin (2*q*k) → Ω) :=
    (∏ i, P (flattenedSource z k i (pathPrefix ys i)) (ys i)) *
      (∏ u : Fin (2*q), f (walkEnd z (manyPaths (2*q) k ys u)))
  have hC (ys : Fin (2*q*k) → Ω) :
      |C ys| ≤ ∏ i, |P (flattenedSource z k i (pathPrefix ys i)) (ys i)| := by
    simp only [C, abs_mul, Finset.abs_prod]
    apply mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hf _)
  have he : 2 * q * k / 2 = q * k := by
    rw [Nat.mul_assoc]
    omega
  simp_rw [color_pow_expansion P X _ a f z q k]
  change (∑ g : A → Fin K, ∑ ys : Fin (2*q*k) → Ω,
    C ys * ∏ i, colorFactor a (g (X (ys i)))) / _ ≤ _
  rw [Finset.sum_comm, Finset.sum_div]
  simp_rw [← Finset.mul_sum, mul_div_assoc]
  simpa only [he] using
    word_moment P X (flattenedSource z k) a C hb hα hsmall hrow hfiber hC

end Sharing
