import Sharing.Nine.Rank
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.NormNum

/-! Polynomial relations for the circuits of the primal nine-participant rank. -/

namespace Sharing.Nine

open MvPolynomial

/-- The input polynomials, in the label order of the paper. -/
noncomputable def primalPolynomial (i : E) : MvPolynomial (Fin 6) (ZMod 2) :=
  let t := MvPolynomial.X (R := ZMod 2) (σ := Fin 6)
  (![t 0, t 1, t 2, t 0 * t 1 * t 2 * (t 3 + t 5),
    t 0 * t 2 * (t 3 + t 4 + t 5), t 0 ^ 2 * t 1 * t 2 * (t 3 + t 4),
    t 0 * t 1 * (t 4 + t 5), t 3, t 4, t 5] : Fin 10 → _) i

/-- Each list represents a sum of monomials, with one entry per factor in a monomial. -/
def primalRelationData : Array (List (List E)) :=
  #[[[0, 1, 8], [0, 1, 9], [6]],
   [[0, 2, 6], [0, 3], [5]],
   [[0, 1, 2, 8], [1, 4], [3]],
   [[0, 1, 2, 7], [0, 1, 2, 9], [3]],
   [[0, 0, 1, 2, 9], [0, 1, 4], [5]],
   [[0, 1, 2, 7], [1, 4], [2, 6]],
   [[0, 0, 1, 2, 7], [0, 0, 1, 2, 8], [5]],
   [[0, 2, 7], [0, 2, 8], [0, 2, 9], [4]],
   [[0, 3, 7], [0, 3, 8], [5, 7], [5, 9]],
   [[1, 4, 7], [1, 4, 9], [3, 7], [3, 8], [3, 9]],
   [[2, 6, 7], [2, 6, 9], [3, 8], [3, 9]],
   [[4, 6, 7], [4, 6, 8], [5, 7, 8], [5, 7, 9], [5, 8, 8], [5, 9, 9]],
   [[0, 0, 1, 2, 7], [0, 1, 4], [0, 3], [5]],
   [[0, 1, 2, 9], [1, 4], [2, 6], [3]],
   [[0, 0, 1, 2, 8], [0, 0, 1, 2, 9], [0, 3], [5]],
   [[0, 1, 2, 7], [0, 1, 2, 8], [2, 6], [3]],
   [[0, 0, 1, 2, 8], [0, 1, 4], [0, 2, 6], [5]],
   [[0, 0, 1, 2, 7], [0, 0, 1, 2, 9], [0, 2, 6], [5]],
   [[0, 0, 1, 3, 7], [0, 1, 4, 6], [0, 1, 5, 7], [0, 3, 6], [5, 6]],
   [[0, 1, 3, 8], [1, 4, 6], [1, 5, 8], [3, 6]],
   [[0, 0, 1, 3, 9], [0, 1, 4, 6], [0, 1, 5, 9], [5, 6]],
   [[0, 1, 4, 7], [0, 1, 4, 8], [0, 3, 7], [0, 3, 8], [5, 8]],
   [[0, 1, 4, 7], [0, 1, 4, 9], [0, 3, 9], [5, 7], [5, 9]],
   [[0, 1, 4, 8], [0, 1, 4, 9], [0, 3, 9], [5, 8]],
   [[0, 1, 1, 4, 7], [0, 1, 1, 4, 8], [0, 1, 3, 7], [1, 4, 6], [3, 6]],
   [[0, 1, 1, 4, 7], [0, 1, 1, 4, 9], [0, 1, 3, 7], [3, 6]],
   [[0, 0, 1, 3, 7], [0, 0, 1, 3, 8], [0, 1, 5, 7], [0, 1, 5, 8], [5, 6]],
   [[0, 1, 3, 7], [0, 1, 3, 9], [1, 5, 7], [1, 5, 9], [3, 6]],
   [[0, 0, 1, 1, 4, 7], [0, 0, 1, 1, 4, 8], [0, 1, 5, 7], [5, 6]],
   [[0, 0, 1, 1, 4, 7], [0, 0, 1, 1, 4, 9], [0, 1, 4, 6], [0, 1, 5, 7], [5, 6]],
   [[0, 1, 4, 7], [0, 1, 4, 8], [5, 7], [5, 8], [5, 9]],
   [[0, 0, 2, 3, 7], [0, 0, 2, 3, 8], [0, 2, 5, 8], [4, 5]],
   [[0, 2, 3, 9], [2, 5, 7], [2, 5, 9], [3, 4]],
   [[0, 0, 2, 3, 9], [0, 2, 5, 8], [0, 3, 4], [4, 5]],
   [[0, 2, 2, 6, 8], [0, 2, 3, 7], [2, 4, 6], [3, 4]],
   [[0, 2, 2, 6, 7], [0, 2, 2, 6, 9], [0, 2, 3, 7], [3, 4]],
   [[0, 2, 6, 8], [0, 3, 8], [0, 3, 9], [4, 6]],
   [[0, 0, 2, 2, 6, 7], [0, 0, 2, 2, 6, 8], [0, 2, 5, 7], [4, 5]],
   [[0, 0, 2, 2, 6, 9], [0, 2, 4, 6], [0, 2, 5, 7], [4, 5]],
   [[0, 2, 6, 9], [4, 6], [5, 8], [5, 9]],
   [[0, 2, 6, 7], [0, 2, 6, 8], [5, 8], [5, 9]],
   [[0, 0, 3, 3, 7], [0, 0, 3, 3, 8], [0, 3, 5, 7], [4, 5, 6], [5, 5, 8]],
   [[0, 0, 3, 3, 9], [0, 3, 4, 6], [0, 3, 5, 7], [5, 5, 7], [5, 5, 9]],
   [[0, 3, 9], [4, 6], [5, 8]],
   [[0, 3, 7, 8], [0, 3, 7, 9], [0, 3, 8, 8], [0, 3, 9, 9], [4, 6, 7], [4, 6, 9]],
   [[1, 2, 4, 6], [1, 2, 5, 7], [1, 3, 4], [2, 2, 6, 6], [2, 3, 6]],
   [[1, 2, 4, 6], [1, 2, 5, 8], [1, 3, 4], [2, 3, 6], [3, 3]],
   [[1, 2, 4, 6], [1, 2, 5, 9], [1, 3, 4], [2, 2, 6, 6], [3, 3]],
   [[1, 1, 4, 4, 7], [1, 1, 4, 4, 8], [1, 2, 5, 8, 8], [3, 3, 7], [3, 3, 8]],
   [[1, 2, 5, 7, 7], [1, 2, 5, 9, 9], [1, 3, 4, 7], [1, 3, 4, 9], [3, 3, 9]],
   [[1, 1, 4, 4, 8], [1, 1, 4, 4, 9], [1, 2, 5, 8, 8], [1, 3, 4, 8], [3, 3, 9]],
   [[1, 4, 7], [1, 4, 8], [2, 6, 8], [3, 7]],
   [[1, 4, 7], [1, 4, 9], [2, 6, 7], [2, 6, 9], [3, 7]],
   [[1, 4, 8], [1, 4, 9], [2, 6, 8], [3, 8], [3, 9]],
   [[1, 2, 5, 7], [1, 2, 5, 8], [2, 2, 6, 6], [3, 3]],
   [[1, 2, 5, 7], [1, 2, 5, 9], [2, 3, 6], [3, 3]],
   [[1, 5, 8], [1, 5, 9], [2, 6, 6], [3, 6]],
   [[1, 2, 5, 7, 7], [1, 2, 5, 9, 9], [3, 3, 7], [3, 3, 8]],
   [[1, 1, 4, 4, 7], [1, 1, 4, 4, 8], [1, 2, 5, 7, 7], [2, 2, 6, 6, 7], [2, 2, 6, 6, 8]],
   [[1, 1, 4, 4, 7], [1, 1, 4, 4, 9], [1, 2, 4, 6, 7], [1, 2, 5, 7, 7], [2, 2, 6, 6, 9]],
   [[1, 4, 6, 8], [1, 4, 6, 9], [1, 5, 8, 8], [1, 5, 9, 9], [2, 6, 6, 9]],
   [[1, 4, 4, 7], [1, 4, 4, 8], [2, 5, 7, 7], [2, 5, 8, 8], [2, 5, 9, 9]],
   [[1, 4, 8], [1, 4, 9], [2, 6, 7], [2, 6, 8], [2, 6, 9]],
   [[1, 5, 8, 8], [1, 5, 9, 9], [2, 6, 6, 7], [2, 6, 6, 8]],
   [[1, 1, 4, 4, 6, 7], [1, 1, 4, 4, 6, 8], [1, 1, 4, 5, 7, 8], [1, 1, 4, 5, 8, 8], [1, 3, 5, 7, 8], [3, 3, 6, 7], [3, 3, 6, 8]],
   [[1, 1, 4, 5, 7, 7], [1, 1, 4, 5, 9, 9], [1, 3, 4, 6, 7], [1, 3, 4, 6, 9], [1, 3, 5, 7, 7], [1, 3, 5, 7, 9], [3, 3, 6, 9]],
   [[1, 4, 6, 8], [1, 4, 6, 9], [1, 5, 8, 8], [1, 5, 8, 9], [3, 6, 9]],
   [[1, 5, 7, 8], [1, 5, 7, 9], [1, 5, 8, 9], [1, 5, 9, 9], [3, 6, 7], [3, 6, 8]],
   [[2, 2, 4, 6, 6], [2, 2, 5, 6, 8], [2, 3, 5, 7], [3, 3, 4]],
   [[2, 2, 5, 6, 7], [2, 2, 5, 6, 9], [2, 3, 4, 6], [2, 3, 5, 7], [3, 3, 4]],
   [[2, 4, 6, 6], [2, 5, 6, 8], [3, 4, 6], [3, 5, 8], [3, 5, 9]],
   [[2, 5, 7, 7], [2, 5, 7, 8], [2, 5, 8, 9], [2, 5, 9, 9], [3, 4, 7], [3, 4, 8]]]

def primalRelation (j : Fin 72) : List (List E) :=
  primalRelationData[j.val]'(show j.val < 72 from j.isLt)

def primalCircuit (j : Fin 72) : Finset E :=
  ((primalRelation j).flatMap id).toFinset

noncomputable def primalRelationOnInputs (j : Fin 72) : MvPolynomial (Fin 6) (ZMod 2) :=
  ((primalRelation j).map fun m => (m.map primalPolynomial).prod).sum

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem primalRelation_zero (j : Fin 72) : primalRelationOnInputs j = 0 := by
  have htwo : (2 : MvPolynomial (Fin 6) (ZMod 2)) = 0 := CharP.cast_eq_zero _ 2
  have hfour : (4 : MvPolynomial (Fin 6) (ZMod 2)) = 0 := by
    rw [show (4 : MvPolynomial (Fin 6) (ZMod 2)) = 2 * 2 by norm_num, htwo, zero_mul]
  have hsix : (6 : MvPolynomial (Fin 6) (ZMod 2)) = 0 := by
    rw [show (6 : MvPolynomial (Fin 6) (ZMod 2)) = 2 * 3 by norm_num, htwo, zero_mul]
  have height : (8 : MvPolynomial (Fin 6) (ZMod 2)) = 0 := by
    rw [show (8 : MvPolynomial (Fin 6) (ZMod 2)) = 2 * 4 by norm_num, htwo, zero_mul]
  have hten : (10 : MvPolynomial (Fin 6) (ZMod 2)) = 0 := by
    rw [show (10 : MvPolynomial (Fin 6) (ZMod 2)) = 2 * 5 by norm_num, htwo, zero_mul]
  have htwelve : (12 : MvPolynomial (Fin 6) (ZMod 2)) = 0 := by
    rw [show (12 : MvPolynomial (Fin 6) (ZMod 2)) = 2 * 6 by norm_num, htwo, zero_mul]
  fin_cases j <;> simp [primalRelationOnInputs, primalRelation, primalRelationData, primalPolynomial] <;>
    ring_nf <;> simp [htwo, hfour, hsix, height, hten, htwelve]


variable {K : Type*}

/-- The Larson–Le coordinate functions, evaluated over a ring. -/
def primalValue [CommRing K] (i : E) (t : Fin 6 → K) : K :=
  (![t 0, t 1, t 2, t 0 * t 1 * t 2 * (t 3 + t 5),
    t 0 * t 2 * (t 3 + t 4 + t 5), t 0 ^ 2 * t 1 * t 2 * (t 3 + t 4),
    t 0 * t 1 * (t 4 + t 5), t 3, t 4, t 5] : Fin 10 → K) i

theorem primalPolynomial_eval₂ [CommRing K] (f : ZMod 2 →+* K) (t : Fin 6 → K) (i : E) :
    MvPolynomial.eval₂ f t (primalPolynomial i) = primalValue i t := by
  fin_cases i <;> simp [primalValue, primalPolynomial, eval₂_add, eval₂_mul, eval₂_pow]

/-- Degree of the circuit relation when regarded as a polynomial in coordinate i. -/
def primalDegree (j : Fin 72) (i : E) : ℕ :=
  (primalRelation j).toFinset.sup (fun m => m.count i)

theorem primalDegree_bound : ∀ (j : Fin 72) (i : E), primalDegree j i ≤ 6 := by decide

/-- Remove the distinguished variable from the terms of maximal degree in it. -/
def primalLeadWords (j : Fin 72) (i : E) : List (List E) :=
  ((primalRelation j).filter fun w => w.count i == primalDegree j i).map
    (List.filter fun a => a != i)

def primalLeadValue [CommRing K] (f : E → K) (j : Fin 72) (i : E) : K :=
  ((primalLeadWords j i).map (fun m => (m.map f).prod)).sum

noncomputable def primalLeadPolynomial (j : Fin 72) (i : E) : MvPolynomial (Fin 6) (ZMod 2) :=
  primalLeadValue primalPolynomial j i

theorem primalLeadPolynomial_eval₂ [CommRing K] (f : ZMod 2 →+* K) (t : Fin 6 → K)
    (j : Fin 72) (i : E) :
    MvPolynomial.eval₂ f t (primalLeadPolynomial j i) = primalLeadValue (fun a => primalValue a t) j i := by
  change MvPolynomial.eval₂Hom f t (primalLeadPolynomial j i) = _
  have hh (a : E) : MvPolynomial.eval₂Hom f t (primalPolynomial a) = primalValue a t :=
    primalPolynomial_eval₂ f t a
  simp only [primalLeadPolynomial, primalLeadValue, map_list_sum, map_list_prod, List.map_map,
    Function.comp_def, hh]

theorem primalRelation_eval_zero [CommRing K] (f : ZMod 2 →+* K) (t : Fin 6 → K)
    (j : Fin 72) : ((primalRelation j).map (fun m => (m.map fun a => primalValue a t).prod)).sum = 0 := by
  have h := congrArg (MvPolynomial.eval₂Hom f t) (primalRelation_zero j)
  have hh (a : E) : MvPolynomial.eval₂Hom f t (primalPolynomial a) = primalValue a t :=
    primalPolynomial_eval₂ f t a
  simpa only [map_zero, primalRelationOnInputs, map_list_sum, map_list_prod, List.map_map,
    Function.comp_def, hh] using h

/-- Six bits specify a witness over the prime field for a leading coefficient. -/
private def leadWitnessData : Array (Array ℕ) :=
  #[#[34, 33, 0, 0, 0, 0, 0, 0, 3, 3],
   #[23, 0, 35, 1, 0, 0, 5, 0, 0, 0],
   #[22, 37, 19, 0, 2, 0, 0, 0, 7, 0],
   #[38, 37, 35, 0, 0, 0, 0, 7, 0, 7],
   #[38, 21, 35, 0, 3, 0, 0, 0, 0, 7],
   #[14, 37, 35, 0, 2, 0, 4, 7, 0, 0],
   #[22, 21, 19, 0, 0, 0, 0, 7, 7, 0],
   #[36, 0, 33, 0, 0, 0, 0, 5, 5, 5],
   #[55, 0, 0, 17, 0, 32, 0, 39, 39, 23],
   #[0, 37, 0, 32, 34, 0, 0, 23, 39, 23],
   #[0, 0, 35, 32, 0, 0, 36, 39, 39, 23],
   #[0, 0, 0, 0, 19, 32, 21, 39, 23, 23],
   #[14, 37, 11, 1, 3, 0, 0, 7, 0, 0],
   #[38, 21, 19, 0, 2, 0, 4, 0, 0, 7],
   #[38, 37, 35, 1, 0, 0, 0, 0, 7, 7],
   #[22, 21, 35, 0, 0, 0, 4, 7, 7, 0],
   #[22, 37, 35, 0, 3, 0, 5, 0, 7, 0],
   #[38, 37, 19, 0, 0, 0, 5, 7, 0, 7],
   #[15, 39, 0, 35, 35, 35, 15, 39, 0, 0],
   #[55, 39, 0, 35, 35, 18, 23, 0, 39, 0],
   #[39, 23, 0, 35, 35, 19, 39, 0, 0, 39],
   #[23, 21, 0, 17, 19, 16, 0, 23, 15, 0],
   #[55, 37, 0, 33, 35, 32, 0, 39, 0, 15],
   #[23, 37, 0, 33, 35, 16, 0, 0, 39, 23],
   #[23, 21, 0, 35, 35, 0, 23, 23, 39, 0],
   #[39, 37, 0, 35, 35, 0, 39, 23, 0, 39],
   #[55, 23, 0, 19, 0, 35, 23, 39, 39, 0],
   #[39, 39, 0, 19, 0, 34, 39, 39, 0, 39],
   #[23, 21, 0, 0, 19, 35, 23, 39, 39, 0],
   #[39, 37, 0, 0, 19, 35, 39, 39, 0, 39],
   #[23, 21, 0, 0, 19, 32, 0, 39, 39, 23],
   #[55, 0, 23, 21, 23, 37, 0, 39, 39, 0],
   #[39, 0, 39, 21, 39, 36, 0, 23, 0, 39],
   #[39, 0, 39, 21, 39, 37, 0, 0, 23, 39],
   #[23, 0, 19, 37, 23, 0, 37, 39, 39, 0],
   #[39, 0, 35, 37, 39, 0, 37, 23, 0, 39],
   #[39, 0, 19, 33, 35, 0, 37, 0, 23, 39],
   #[23, 0, 19, 0, 23, 37, 21, 39, 39, 0],
   #[39, 0, 35, 0, 39, 37, 21, 23, 0, 39],
   #[39, 0, 35, 0, 35, 32, 21, 0, 23, 39],
   #[23, 0, 19, 0, 0, 32, 21, 39, 39, 23],
   #[55, 0, 0, 17, 23, 16, 23, 39, 39, 0],
   #[39, 0, 0, 33, 39, 32, 39, 23, 0, 39],
   #[39, 0, 0, 33, 35, 16, 37, 0, 23, 39],
   #[39, 0, 0, 33, 35, 0, 37, 23, 39, 39],
   #[0, 23, 35, 15, 23, 14, 4, 23, 0, 0],
   #[0, 55, 55, 0, 23, 22, 23, 0, 23, 0],
   #[0, 23, 35, 0, 23, 38, 4, 0, 0, 23],
   #[0, 21, 23, 16, 18, 22, 0, 23, 23, 0],
   #[0, 39, 55, 32, 39, 38, 0, 23, 0, 23],
   #[0, 37, 23, 32, 34, 22, 0, 0, 23, 23],
   #[0, 21, 19, 8, 18, 0, 20, 23, 15, 0],
   #[0, 37, 35, 8, 34, 0, 36, 39, 0, 15],
   #[0, 37, 19, 32, 34, 0, 20, 0, 39, 23],
   #[0, 23, 35, 0, 0, 22, 4, 23, 23, 0],
   #[0, 55, 39, 0, 0, 38, 39, 23, 0, 23],
   #[0, 23, 35, 35, 0, 34, 4, 0, 23, 23],
   #[0, 55, 55, 16, 0, 38, 0, 23, 39, 23],
   #[0, 21, 19, 0, 18, 14, 20, 23, 15, 0],
   #[0, 37, 35, 0, 34, 14, 36, 23, 0, 15],
   #[0, 39, 35, 0, 35, 34, 36, 0, 23, 23],
   #[0, 21, 23, 0, 18, 36, 0, 23, 23, 23],
   #[0, 37, 35, 0, 34, 0, 36, 39, 15, 15],
   #[0, 23, 19, 0, 0, 34, 20, 39, 23, 23],
   #[0, 0, 0, 19, 19, 23, 23, 55, 23, 0],
   #[0, 15, 0, 35, 39, 39, 55, 23, 0, 23],
   #[0, 39, 0, 35, 35, 18, 23, 0, 23, 55],
   #[0, 0, 0, 19, 0, 34, 55, 39, 39, 23],
   #[0, 0, 39, 37, 23, 23, 37, 55, 23, 0],
   #[0, 0, 0, 37, 55, 39, 39, 23, 0, 23],
   #[0, 0, 39, 39, 23, 39, 37, 0, 23, 55],
   #[0, 0, 15, 21, 55, 36, 0, 23, 39, 23]]

private def leadWitness (j : Fin 72) (i : E) (v : Fin 6) : ZMod 2 :=
  if ((leadWitnessData[j.val]!)[i.val]!).testBit v.val then 1 else 0

private def exceptionalWitness (j : Fin 72) (i : E) : Prop :=
  (j = 64 ∧ i = 1) ∨ (j = 67 ∧ i = 1) ∨ (j = 69 ∧ i = 2)

instance (j : Fin 72) (i : E) : Decidable (exceptionalWitness j i) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem leadWitness_valid :
    ∀ j i, i ∈ primalCircuit j → ¬ exceptionalWitness j i →
      primalLeadValue (fun a => primalValue a (leadWitness j i)) j i ≠ 0 := by
  decide

private noncomputable def specialWitness (v : Fin 6) : Polynomial (ZMod 2) :=
  (![1, 1, 1, 0, 1, Polynomial.X] : Fin 6 → Polynomial (ZMod 2)) v

private theorem exceptional_lead_ne_zero {j : Fin 72} {i : E} (h : exceptionalWitness j i) :
    primalLeadValue (fun a => primalValue a specialWitness) j i ≠ 0 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h : primalLeadValue (fun a => primalValue a specialWitness) 64 1 =
        Polynomial.X ^ 3 + Polynomial.X ^ 2 := by
      have htwo : (2 : Polynomial (ZMod 2)) = 0 := CharP.cast_eq_zero _ 2
      have hthree : (3 : Polynomial (ZMod 2)) = 1 := by
        rw [show (3 : Polynomial (ZMod 2)) = 2 + 1 by norm_num, htwo, zero_add]
      have hfour : (4 : Polynomial (ZMod 2)) = 0 := by
        rw [show (4 : Polynomial (ZMod 2)) = 2 * 2 by norm_num, htwo, zero_mul]
      have hd : primalDegree 64 1 = 2 := by decide
      simp [primalLeadValue, primalLeadWords, hd, primalRelation,
        primalRelationData, primalValue, specialWitness]
      ring_nf
      simp [htwo, hthree, hfour]
    rw [h]
    intro hn
    have hh := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 3) hn
    simp at hh
  · have h : primalLeadValue (fun a => primalValue a specialWitness) 67 1 =
        Polynomial.X ^ 2 + Polynomial.X := by
      have htwo : (2 : Polynomial (ZMod 2)) = 0 := CharP.cast_eq_zero _ 2
      have hd : primalDegree 67 1 = 1 := by decide
      simp [primalLeadValue, primalLeadWords, hd, primalRelation,
        primalRelationData, primalValue, specialWitness]
      ring_nf
    rw [h]
    intro hn
    have hh := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 2) hn
    simp [Polynomial.coeff_X] at hh
  · have h : primalLeadValue (fun a => primalValue a specialWitness) 69 2 =
        Polynomial.X ^ 2 + Polynomial.X := by
      have htwo : (2 : Polynomial (ZMod 2)) = 0 := CharP.cast_eq_zero _ 2
      have hd : primalDegree 69 2 = 2 := by decide
      simp [primalLeadValue, primalLeadWords, hd, primalRelation,
        primalRelationData, primalValue, specialWitness]
      ring_nf
    rw [h]
    intro hn
    have hh := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 2) hn
    simp [Polynomial.coeff_X] at hh

theorem primalLeadPolynomial_ne_zero (j : Fin 72) (i : E) (hi : i ∈ primalCircuit j) :
    primalLeadPolynomial j i ≠ 0 := by
  intro h
  by_cases he : exceptionalWitness j i
  · have hn := exceptional_lead_ne_zero he
    apply hn
    rw [← primalLeadPolynomial_eval₂ Polynomial.C specialWitness j i, h, MvPolynomial.eval₂_zero]
  · apply leadWitness_valid j i hi he
    rw [← primalLeadPolynomial_eval₂ (RingHom.id (ZMod 2)) (leadWitness j i) j i, h,
      MvPolynomial.eval₂_zero]

end Sharing.Nine
