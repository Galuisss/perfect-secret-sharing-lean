import Sharing.Five.GroupData
import Sharing.Five.GroupBounds
import Sharing.Five.LinearBounds

/-! Exact interval certificate for the ten-component Γ30 construction. -/

open CsirmazAudit Real Finset Sharing

namespace Sharing.Five
noncomputable section

private def nonlinear (isN6 : Bool) : Summary :=
  groupSummary (fun i ↦ GroupEncoding.ofOrbit (Gamma30Data.table isN6 i))

private theorem nonlinear_certified (isN6 : Bool) : (nonlinear isN6).Certified :=
  groupSummary_certified _ (fun i ↦ GroupEncoding.ofOrbit_valid _
    (Gamma30Data.catalogue_valid _)) (by cases isN6 <;> decide +kernel)

private def gammaComponents : List (ℕ × Summary) :=
  [(6749199924, L1.summary), (3003200305, L2.summary), (514483339, L4.summary), (514483339, L5.summary), (3003200305, L9.summary), (1615758140, L23.summary), (266883567, L37.summary), (1615758140, L42.summary), (1854981115, nonlinear false), (12249493991, nonlinear true)]
private theorem gammaComponents_certified : (mix gammaComponents).Certified := by
  apply mix_certified
  intro x hx
  simp only [gammaComponents, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact L1.certified
  · exact L2.certified
  · exact L4.certified
  · exact L5.certified
  · exact L9.certified
  · exact L23.certified
  · exact L37.certified
  · exact L42.certified
  · exact nonlinear_certified false
  · exact nonlinear_certified true

set_option maxRecDepth 35000 in
set_option maxHeartbeats 800000 in
theorem gamma30_upper : ∃ h : Finset (Option Players) → ℝ, Slice (auth .g30) h ∧
    ∀ i, h {some i} < (8251 : ℝ) / 5000 := by
  let a : ℚ := 5133441796897/500
  let d : ℚ := 9999999942567/1000
  have hd : 0 < d := by decide +kernel
  have upper : ∀ i, (mix gammaComponents).shareHi i < (8251 : ℚ) / 5000 * d := by decide +kernel
  obtain ⟨v,hv,hb⟩ := normalized_of_summary .g30 (mix gammaComponents) gammaComponents_certified
    a d hd {{0}, {2, 3}, {1, 4}, {2, 4}, {3, 4}} (by decide) (by decide +kernel) (by decide +kernel)
  refine ⟨v,hv,fun i ↦ (hb i).trans_lt ((div_lt_iff₀ (Rat.cast_pos.mpr hd)).mpr ?_)⟩
  simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt.mpr (upper i) : (_ : ℝ) < _)

end
end Sharing.Five
