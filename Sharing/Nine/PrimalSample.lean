import Sharing.Nine.PrimalCertificates
import Sharing.Nine.PrimalSpec
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots

open Finset MvPolynomial
open scoped BigOperators

namespace Sharing.Nine

noncomputable section

private def primalBadPolynomial : MvPolynomial (Fin 6) (ZMod 2) :=
  ∏ j : Fin 72, ∏ i ∈ primalCircuit j, primalLeadPolynomial j i

private theorem primalBadPolynomial_ne_zero : primalBadPolynomial ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun i hi =>
    primalLeadPolynomial_ne_zero j i hi

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

private def binaryMap : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K

private def goodInputs : Finset (Fin 6 → K) :=
  Finset.univ.filter fun x => MvPolynomial.eval₂ binaryMap x primalBadPolynomial ≠ 0

private theorem goodInputs_large (hK : 2 * primalBadPolynomial.totalDegree ≤ Fintype.card K) :
    (Fintype.card K) ^ 6 ≤ 2 * (goodInputs (K := K)).card := by
  let f : ZMod 2 →+* K := binaryMap
  let p := MvPolynomial.map f primalBadPolynomial
  have hf : Function.Injective f := ZMod.castHom_injective K
  have hp : p ≠ 0 := fun h => primalBadPolynomial_ne_zero (MvPolynomial.map_injective f hf <|
    h.trans (map_zero _).symm)
  have hdeg : p.totalDegree ≤ primalBadPolynomial.totalDegree :=
    Finset.sup_mono (MvPolynomial.support_map_subset f _)
  let q := Fintype.card K
  let bad := Finset.univ.filter fun x : Fin 6 → K => MvPolynomial.eval x p = 0
  have hqp : 0 < (q : ℚ≥0) := by exact_mod_cast Fintype.card_pos
  have hSZ := MvPolynomial.schwartz_zippel_totalDegree hp (Finset.univ : Finset K)
  simp only [Fintype.piFinset_univ, Finset.card_univ] at hSZ
  change (bad.card : ℚ≥0) / (q ^ 6 : ℚ≥0) ≤ (p.totalDegree : ℚ≥0) / (q : ℚ≥0) at hSZ
  have hd : 2 * p.totalDegree ≤ q := (Nat.mul_le_mul_left _ hdeg).trans hK
  have hHalf : (p.totalDegree : ℚ≥0) / (q : ℚ≥0) ≤ (1 : ℚ≥0) / 2 := by
    apply (div_le_div_iff₀ hqp (by norm_num)).mpr
    simp only [one_mul]
    exact_mod_cast (mul_comm 2 p.totalDegree ▸ hd)
  have hb := (div_le_div_iff₀ (pow_pos hqp 6) (by norm_num : (0 : ℚ≥0) < 2)).mp (hSZ.trans hHalf)
  have hb' : 2 * bad.card ≤ q ^ 6 := by
    rw [one_mul, mul_comm] at hb
    exact_mod_cast hb
  have hcount : bad.card + (goodInputs (K := K)).card = q ^ 6 := by
    have hgood : goodInputs (K := K) =
        Finset.univ.filter fun x : Fin 6 → K => MvPolynomial.eval x p ≠ 0 := by
      ext x
      simp only [goodInputs, Finset.mem_filter, p, f, MvPolynomial.eval₂_eq_eval_map]
    rw [hgood]
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, q] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6 → K)))
        (fun x => MvPolynomial.eval x p = 0))
  change q ^ 6 ≤ 2 * (goodInputs (K := K)).card
  omega

private theorem leadValue_ne_zero {x : Fin 6 → K} (hx : x ∈ goodInputs)
    (j : Fin 72) (i : E) (hi : i ∈ primalCircuit j) :
    primalLeadValue (fun a => primalValue a x) j i ≠ 0 := by
  rw [← primalLeadPolynomial_eval₂ binaryMap x j i]
  have hh : MvPolynomial.eval₂ binaryMap x primalBadPolynomial ≠ 0 :=
    (Finset.mem_filter.mp hx).2
  change MvPolynomial.eval₂Hom binaryMap x primalBadPolynomial ≠ 0 at hh
  rw [primalBadPolynomial, map_prod] at hh
  have hh' := (Finset.prod_ne_zero_iff.mp hh) j (Finset.mem_univ j)
  have hEval : MvPolynomial.eval₂Hom binaryMap x
      (∏ i ∈ primalCircuit j, primalLeadPolynomial j i) =
        ∏ i ∈ primalCircuit j, MvPolynomial.eval₂Hom binaryMap x (primalLeadPolynomial j i) :=
    map_prod _ _ _
  rw [hEval] at hh'
  exact (Finset.prod_ne_zero_iff.mp hh') i hi

private def restValue (f : E → K) (i : E) (m : List E) : K :=
  ((m.filter fun a => a != i).map f).prod

omit [Fintype K] [DecidableEq K] [CharP K 2] in
private theorem monomial_split (f : E → K) (i : E) (m : List E) :
    (m.map f).prod = restValue f i m * f i ^ m.count i := by
  induction m with
  | nil => simp [restValue]
  | cons a l ih =>
    simp only [restValue] at ih ⊢
    by_cases ha : a = i
    · subst a
      simp [ih, pow_succ, mul_comm, mul_assoc]
    · have hab : (a != i) = true := bne_iff_ne.mpr ha
      simp [ih, hab, ha, mul_assoc]

private def fiberPolynomial (j : Fin 72) (i : E) (x : Fin 6 → K) : Polynomial K :=
  ((primalRelation j).map fun m =>
    Polynomial.C (restValue (fun a => primalValue a x) i m) * Polynomial.X ^ m.count i).sum

omit [Fintype K] [DecidableEq K] [CharP K 2] in
private theorem fiberPolynomial_coeff (j : Fin 72) (i : E) (x : Fin 6 → K) :
    (fiberPolynomial j i x).coeff (primalDegree j i) =
      primalLeadValue (fun a => primalValue a x) j i := by
  rw [fiberPolynomial, Polynomial.coeff_list_sum_map]
  unfold primalLeadValue primalLeadWords
  simp only [List.map_map, Function.comp_def, Polynomial.coeff_C_mul_X_pow, restValue]
  generalize primalDegree j i = d
  generalize primalRelation j = l
  induction l with
  | nil => simp
  | cons m l ih =>
    by_cases h : d = m.count i
    · have hb : (m.count i == d) = true := beq_iff_eq.mpr h.symm
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ite_eq_left h, hb, ite_true, ih]
    · have hb : (m.count i == d) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ite_eq_right h, hb,
        Bool.false_eq_true, ite_false, zero_add, ih]

omit [Fintype K] [DecidableEq K] [CharP K 2] in
private theorem fiberPolynomial_degree (j : Fin 72) (i : E) (x : Fin 6 → K) :
    (fiberPolynomial j i x).natDegree ≤ 6 := by
  have h (m : List E) (hm : m ∈ primalRelation j) : m.count i ≤ 6 :=
    (Finset.le_sup (f := fun m : List E => m.count i) (List.mem_toFinset.mpr hm)).trans
      (primalDegree_bound j i)
  unfold fiberPolynomial
  let M (m : List E) := Polynomial.C (restValue (fun a => primalValue a x) i m) *
    Polynomial.X ^ m.count i
  change ((primalRelation j).map M).sum.natDegree ≤ 6
  generalize hl : primalRelation j = l at h ⊢
  clear hl
  induction l with
  | nil => simp
  | cons m l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (h m List.mem_cons_self))
      (ih fun n hn => h n (List.mem_cons_of_mem _ hn)))

omit [Fintype K] [DecidableEq K] in
private theorem fiberPolynomial_eval_zero (j : Fin 72) (i : E) (x y : Fin 6 → K)
    (hxy : ∀ a ∈ (primalCircuit j).erase i, primalValue a y = primalValue a x) :
    (fiberPolynomial j i x).eval (primalValue i y) = 0 := by
  have hRel := primalRelation_eval_zero (binaryMap (K := K)) y j
  have hM (m : List E) (hm : m ∈ primalRelation j) :
      restValue (fun a => primalValue a x) i m = restValue (fun a => primalValue a y) i m := by
    unfold restValue
    congr 1
    refine List.map_congr_left fun a ha => ?_
    simp only [List.mem_filter, bne_iff_ne] at ha
    exact (hxy a (Finset.mem_erase.mpr ⟨ha.2, List.mem_toFinset.mpr
      (List.mem_flatMap.mpr ⟨m, hm, ha.1⟩)⟩)).symm
  unfold fiberPolynomial
  change Polynomial.evalRingHom (primalValue i y) _ = 0
  rw [map_list_sum]
  trans ((primalRelation j).map (fun m => (m.map fun a => primalValue a y).prod)).sum
  · congr 1
    simp only [List.map_map, Function.comp_def]
    refine List.map_congr_left fun m hm => ?_
    change Polynomial.eval (primalValue i y) _ = _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      hM m hm, monomial_split]
  · exact hRel

private theorem goodInputs_fiber (S : Finset E) (i : E)
    (hi : i ∈ S ∨ ∃ j : Fin 72, i ∈ primalCircuit j ∧ (primalCircuit j).erase i ⊆ S)
    (x : Fin 6 → K) (hx : x ∈ goodInputs) :
    ((goodInputs.filter (fun y => ∀ j ∈ S, primalValue j y = primalValue j x)).image
      (primalValue i)).card ≤ 6 := by
  rcases hi with hi | ⟨j, hj, hS⟩
  · have hh :
        (goodInputs.filter (fun y => ∀ j ∈ S, primalValue j y = primalValue j x)).image
          (primalValue i) ⊆ {primalValue i x} := by
      intro y hy
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_singleton.mpr ((Finset.mem_filter.mp hu).2 i hi)
    exact (Finset.card_le_card hh).trans (by simp)
  · let p := fiberPolynomial j i x
    have hp : p ≠ 0 := by
      intro h
      have h' := fiberPolynomial_coeff j i x
      rw [show fiberPolynomial j i x = 0 from h, Polynomial.coeff_zero] at h'
      exact leadValue_ne_zero hx j i hj h'.symm
    refine (Polynomial.card_le_degree_of_subset_roots (p := p) ?_).trans
      (fiberPolynomial_degree j i x)
    intro y hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hy)
    exact (Polynomial.mem_roots hp).mpr (fiberPolynomial_eval_zero j i x u
      (fun a ha => (Finset.mem_filter.mp hu).2 a (hS ha)))

omit [Fintype K] [DecidableEq K] [CharP K 2] in
private theorem primalValue_joint_inj : Function.Injective (fun x : Fin 6 → K => fun i => primalValue i x) := by
  intro x y h
  ext j
  fin_cases j
  · exact congrFun h (0 : E)
  · exact congrFun h (1 : E)
  · exact congrFun h (2 : E)
  · exact congrFun h (7 : E)
  · exact congrFun h (8 : E)
  · exact congrFun h (9 : E)

/-- Large evaluation samples whose conditional support sizes are bounded by the circuit relations. -/
theorem primal_samples (cl : Finset E → Finset E)
    (hcl : ∀ S i, i ∈ cl S → i ∈ S ∨
      ∃ j : Fin 72, i ∈ primalCircuit j ∧ (primalCircuit j).erase i ⊆ S) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 2],
      N ≤ Fintype.card K → ∃ good f, PrimalSample (K := K) cl good f := by
  refine ⟨2 * primalBadPolynomial.totalDegree, ?_⟩
  intro K _ _ _ _ hK
  exact ⟨goodInputs, primalValue, goodInputs_large hK,
    fun S i hi => goodInputs_fiber S i (hcl S i hi),
    fun x _ y _ h => primalValue_joint_inj (funext h)⟩

end

end Sharing.Nine
