import Sharing.Five.FacetData
import Sharing.AK
import Sharing.Rate

open Sharing.Nine CsirmazAudit Finset
namespace Sharing.Five
open Facet
noncomputable section

variable {h : Profile (Fin 5)} {t : Target}

private theorem extend_common (hl : LinearProfile h) (a b : ℕ) (ha : a < 64) (hb : b < 64) :
    ∃ g, ExtendedLaw h g ∧ ∀ k, (commonForms a b k).eval (atMask g) = 0 := by
  obtain ⟨g,hg,old,hA,hB,hC⟩ := hl.common (orig a) (orig b)
  refine ⟨g,⟨hg.empty,hg.mono,hg.submod,old⟩,?_⟩
  have e : nodes (a ||| b) = (orig a ∪ orig b).image some := by
    rw [mask_or, old_nodes a ha, old_nodes b hb, image_union]
  intro k
  match k with
  | 0 => simp [commonForms,Form.eval,atMask,high a ha,old_nodes a ha,hA,old]
  | 1 => simp [commonForms,Form.eval,atMask,high b hb,old_nodes b hb,hB,old]
  | _+2 =>
    simp [commonForms,Form.eval,atMask,e,old_nodes a ha,old_nodes b hb,old,
      show nodes 64 = {none} by decide,hC]
    ring

private theorem coordinates {g} (s : ValidProfile t h) (e : ExtendedLaw h g) :
    atMask g 1 = 1 ∧ atMask g 2 = h {some 0} ∧ atMask g 4 = h {some 1} ∧
    atMask g 8 = h {some 2} ∧ atMask g 16 = h {some 3} ∧ atMask g 32 = h {some 4} := by
  have eq (m) (S : Finset Ground) (he : nodes m = S.image some) : atMask g m = h S := by
    rw [atMask,he,e.old]
  exact ⟨(eq 1 {none} (by decide)).trans s.unit, eq 2 _ (by decide),eq 4 _ (by decide),
    eq 8 _ (by decide),eq 16 _ (by decide),eq 32 _ (by decide)⟩

theorem linear_facet_of_profile (t : Target) (hl : LinearProfile h)
    (s : ValidProfile t h) :
    (threshold t : ℝ) ≤ ∑ i, (normal t i : ℝ) * h {some i} := by
  have p : (pair t).1 < 64 ∧ (pair t).2 < 64 := by cases t <;> decide
  obtain ⟨g,e,he⟩ := extend_common hl _ _ p.1 p.2
  have H := cert s e he _ _ (linear_check t).1 (linear_check t).2
  rw [Form.eval_normalize _ (by rw [atMask,show nodes 0 = ∅ by decide,e.empty])] at H
  obtain ⟨z,a,b,c,d,f⟩ := coordinates s e
  simp only [targetForm,Form.eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Int.cast_neg,Int.cast_natCast,z,a,b,c,d,f] at H
  rw [Fin.sum_univ_five]
  linarith

theorem linear_facet (t : Target) (hl : LinearProfile h) (s : Slice (auth t) h) :
    (threshold t : ℝ) ≤ ∑ i, (normal t i : ℝ) * h {some i} :=
  linear_facet_of_profile t hl ⟨s.unit,s.qualified,s.forbidden⟩

private theorem extend_ak (hh : EntropyApproximable h) :
    ∃ g, ExtendedLaw h g ∧ ∀ k, (akForms k).eval (atMask g) = 0 := by
  obtain ⟨g,hg,old,full,cond⟩ := ak_extension hh (orig 24) (orig 32)
  refine ⟨g,⟨cone_empty hg,cone_mono hg,cone_submod hg,old⟩,?_⟩
  have old' (a) (ha : a < 64) : atMask g a = h (orig a) := by
    rw [atMask, old_nodes _ ha, old]
  have fresh : atMask g 64 = g {none} := by rw [atMask,show nodes 64 = {none} by decide]
  have eq : atMask g 88 = atMask g 24 := by
    rw [old' 24 (by decide),atMask,show nodes 88 = insert none ((orig 24).image some) by decide,full]
  have aux (a x y : ℕ) (ha : orig a ⊆ orig 24) (hx : nodes x = insert none ((orig a).image some))
      (hy : orig y = orig a ∪ orig 32) (hy' : y < 64) :
      atMask g x - atMask g 64 = atMask g y - atMask g 32 := by
    rw [fresh,old' y hy',old' 32 (by decide),atMask,hx,hy,cond _ ha]
  have A := aux 8 72 40 (by decide) (by decide) (by decide) (by decide)
  have B := aux 16 80 48 (by decide) (by decide) (by decide) (by decide)
  have C := aux 24 88 56 (by decide) (by decide) (by decide) (by decide)
  rintro (_|_|_|k) <;> simp [akForms,Form.eval] <;> linarith

theorem gamma30_weighted (s : Slice (auth .g30) h) :
    14 ≤ 2*h {some 0} + 3*h {some 1} + 3*h {some 2} + h {some 3} := by
  obtain ⟨g,e,he⟩ := extend_ak s.cone
  have vh : ValidProfile .g30 h := ⟨s.unit,s.qualified,s.forbidden⟩
  have H := cert vh e he _ _ lower_check.1 lower_check.2
  obtain ⟨z,a,b,c,d,_⟩ := coordinates vh e
  norm_num [lowerForm,Form.eval,z,a,b,c,d] at H
  linarith

theorem gamma30_lower : 14/9 ≤ relaxed (auth .g30) := by
  obtain ⟨v,hv,eq,_⟩ := optimum (target_access .g30)
  linarith [gamma30_weighted hv, le_cost v 0,le_cost v 1,le_cost v 2,le_cost v 3]

theorem gamma30_linear_lower (hl : LinearProfile h) (s : ValidProfile .g30 h) :
    5/3 ≤ cost h := by
  have b := linear_facet_of_profile .g30 hl s
  norm_num [Fin.sum_univ_five,threshold,normal] at b
  linarith [le_cost h 0,le_cost h 1,le_cost h 2]

end
end Sharing.Five
