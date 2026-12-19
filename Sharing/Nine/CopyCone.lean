import Sharing.Nine.Copy
import Mathlib.Topology.Sequences

open CsirmazAudit Finset Filter Topology

namespace Sharing.Nine

variable {E : Type} [Fintype E] [DecidableEq E]

structure CopyExtension (h : Finset E → ℝ) (K : Finset E)
    (H : Finset (E ⊕ E) → ℝ) : Prop where
  cone : EntropyApproximable H
  old (A : Finset E) : H (leftSet A) = h A
  marginal (T B : Finset E) (hT : T ⊆ K) : H (rightSet B ∪ leftSet T) = h (B ∪ T)
  independent (A B : Finset E) :
    H ((leftSet A ∪ rightSet B) ∪ leftSet K) + H (leftSet K) =
      H (leftSet (A ∪ K)) + H (rightSet B ∪ leftSet K)

theorem copy_extension {h : Finset E → ℝ} (hh : EntropyApproximable h) (K : Finset E) :
    ∃ H : Finset (E ⊕ E) → ℝ, CopyExtension h K H := by
  classical
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  choose b D hb hD using (fun n => hh (ε n) (by unfold ε; positivity))
  let G (n : ℕ) (S : Finset (E ⊕ E)) : ℝ := (copyObservations (D n) K).profile S / b n
  have hG (n : ℕ) : EntropyApproximable (G n) := by
    simpa only [G, div_eq_inv_mul] using
      (entropyApproximable_profile (copyObservations (D n) K)).smul_pos _ (inv_pos.mpr (hb n))
  have hOld (n : ℕ) (S : Finset E) : G n (leftSet S) = (D n).profile S / b n := by
    simp [G, copy_profile_left]
  have hPair (n : ℕ) (T B : Finset E) (hT : T ⊆ K) :
      G n (rightSet B ∪ leftSet T) = (D n).profile (B ∪ T) / b n := by
    simp [G, copy_profile_pair_of_subset _ hT]
  have hIndep (n : ℕ) (A B : Finset E) :
      G n ((leftSet A ∪ rightSet B) ∪ leftSet K) + G n (leftSet K) =
        G n (leftSet (A ∪ K)) + G n (rightSet B ∪ leftSet K) := by
    simp only [G, ← add_div, copy_profile_triple]
  have hE : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hDlim (S : Finset E) : Tendsto (fun n => (D n).profile S / b n) atTop (𝓝 (h S)) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro δ hδ
    filter_upwards [hE.eventually (gt_mem_nhds hδ)] with n hn
    rw [Real.dist_eq]
    exact (hD n S).trans hn
  let R := 2 * (h Finset.univ + 1)
  have hBound (n : ℕ) : G n ∈ Set.Icc 0 (fun _ => R) := by
    refine ⟨cone_nonneg (hG n), fun S => ?_⟩
    let A : Finset E := Finset.univ
    have hu : leftSet A ∪ rightSet A = (Finset.univ : Finset (E ⊕ E)) := by
      ext i
      cases i <;> simp [A, leftSet, rightSet, Finset.mem_map]
    have hA : (D n).profile A / b n ≤ h A + 1 := by
      have he : ε n ≤ 1 := by
        unfold ε
        exact (div_le_one (by positivity)).2 (by norm_num)
      linarith [(abs_lt.mp (hD n A)).2]
    have hR : G n (rightSet A) ≤ (D n).profile A / b n := by
      refine (cone_mono (hG n) (Finset.subset_union_left (s₂ := leftSet K))).trans_eq ?_
      rw [hPair n K A (Finset.Subset.refl _), Finset.union_eq_left.mpr (Finset.subset_univ _)]
    calc
      _ ≤ G n (leftSet A ∪ rightSet A) := cone_mono (hG n) (hu ▸ Finset.subset_univ S)
      _ ≤ G n (leftSet A) + G n (rightSet A) := cone_subadd (hG n) _ _
      _ ≤ R := by rw [hOld]; dsimp [R,A] at *; linarith
  obtain ⟨H,_,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq hBound
  have hHLim (S : Finset (E ⊕ E)) :
      Tendsto (fun n => G (φ n) S) atTop (𝓝 (H S)) := tendsto_pi_nhds.mp hlim S
  have hDLim (S : Finset E) :
      Tendsto (fun n => (D (φ n)).profile S / b (φ n)) atTop (𝓝 (h S)) :=
    (hDlim S).comp hφ.tendsto_atTop
  refine ⟨H, ⟨?_, ?_, ?_, ?_⟩⟩
  · exact cone_closed.mem_of_tendsto hlim (Eventually.of_forall fun n => hG (φ n))
  · intro A
    exact tendsto_nhds_unique (hHLim (leftSet A))
      ((hDLim A).congr fun n => (hOld (φ n) A).symm)
  · intro T B hT
    exact tendsto_nhds_unique (hHLim (rightSet B ∪ leftSet T))
      ((hDLim (B ∪ T)).congr fun n => (hPair (φ n) T B hT).symm)
  · intro A B
    exact tendsto_nhds_unique ((hHLim _).add (hHLim _))
      (((hHLim (leftSet (A ∪ K))).add (hHLim (rightSet B ∪ leftSet K))).congr
        fun n => (hIndep (φ n) A B).symm)

end Sharing.Nine
