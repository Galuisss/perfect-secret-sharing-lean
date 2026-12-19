import Sharing.Spec

/-! Closedness, Shannon inequalities and normalization. -/
open CsirmazAudit Real Filter Finset
namespace Sharing
noncomputable section
variable {E P : Type} [DecidableEq E] [Fintype E]

def scaled : Set (Finset E → ℝ) :=
  {h | ∃ (D : ObservationLaw E) (b : ℝ), 0 < b ∧ h = fun S ↦ D.profile S / b}

theorem cone_eq_closure :
    {h : Finset E → ℝ | EntropyApproximable h} = closure scaled := by
  ext h
  rw [Metric.mem_closure_iff]
  constructor
  · intro good ε hε
    obtain ⟨a,D,ha,hd⟩ := good ε hε
    exact ⟨_, ⟨D,a,ha,rfl⟩, (dist_pi_lt_iff hε).mpr (fun S ↦ by
      rw [dist_comm, Real.dist_eq]; exact hd S)⟩
  · intro hx ε hε
    obtain ⟨_, ⟨D,b,hb,rfl⟩, hd⟩ := hx ε hε
    exact ⟨b,D,hb,fun S ↦ by
      have H := (dist_pi_lt_iff hε).mp hd S
      rw [dist_comm,Real.dist_eq] at H
      exact H⟩

theorem cone_closed : IsClosed {h : Finset E → ℝ | EntropyApproximable h} := by
  rw [cone_eq_closure]
  exact isClosed_closure

theorem cone_extend {T : Set (Finset E → ℝ)} (hT : IsClosed T)
    (on_laws : ∀ (D : ObservationLaw E) (b : ℝ), 0 < b → (fun S ↦ D.profile S / b) ∈ T)
    {h : Finset E → ℝ} (good : EntropyApproximable h) : h ∈ T := by
  apply closure_minimal (s := scaled) _ hT
  · rw [← cone_eq_closure]; exact good
  · rintro _ ⟨D,b,hb,rfl⟩
    exact on_laws D b hb

variable {h : Finset E → ℝ}

theorem cone_empty (good : EntropyApproximable h) : h ∅ = 0 :=
  cone_extend (isClosed_eq (continuous_apply ∅) (continuous_const (y := (0 : ℝ))))
    (fun D b _ ↦ by simp [D.profile_empty]) good

theorem cone_mono (good : EntropyApproximable h) : Monotone h := by
  intro S T hST
  exact cone_extend (isClosed_le (continuous_apply S) (continuous_apply T))
    (fun D b hb ↦ div_le_div_of_nonneg_right (D.profile_mono hST) hb.le) good

theorem cone_nonneg (good : EntropyApproximable h) (S : Finset E) : 0 ≤ h S :=
  (cone_empty good).symm.le.trans (cone_mono good (empty_subset S))

theorem cone_submod (good : EntropyApproximable h) (S T : Finset E) :
    h (S ∪ T) + h (S ∩ T) ≤ h S + h T := by
  apply cone_extend (T := {g | g (S ∪ T) + g (S ∩ T) ≤ g S + g T})
    (isClosed_le (by fun_prop) (by fun_prop)) _ good
  intro D b hb
  simp only [Set.mem_ofPred_eq, ← add_div]
  exact div_le_div_of_nonneg_right (D.profile_submod S T) hb.le

theorem cone_subadd (good : EntropyApproximable h) (S T : Finset E) :
    h (S ∪ T) ≤ h S + h T :=
  (le_add_of_nonneg_right (cone_nonneg good _)).trans (cone_submod good S T)

theorem cone_sum (good : EntropyApproximable h) (S : Finset E) :
    h S ≤ ∑ i ∈ S, h {i} := by
  induction S using Finset.induction_on with
  | empty => simp [cone_empty good]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, ← singleton_union]
    exact (cone_subadd good _ _).trans (add_le_add_right ih _)

variable [DecidableEq P] [Fintype P] {auth : Finset P → Prop} {v : Finset (Option P) → ℝ}

theorem cond_antitone (good : EntropyApproximable v) : Antitone (cond v) := by
  intro A B h
  have sub : A.image some ⊆ B.image some := image_mono some h
  have aux := cone_submod good (insert none (A.image some)) (B.image some)
  rw [insert_union, union_eq_right.mpr sub, insert_inter_of_notMem (by simp),
    inter_eq_left.mpr sub] at aux
  unfold cond
  linarith

theorem slice_closed (auth : Finset P → Prop) :
    IsClosed {v : Finset (Option P) → ℝ | Slice auth v} := by
  have cc (A : Finset P) : Continuous (fun v : Finset (Option P) → ℝ ↦ cond v A) :=
    (continuous_apply _).sub (continuous_apply _)
  have eq : {v : Finset (Option P) → ℝ | Slice auth v} =
      {v | EntropyApproximable v} ∩ {v | v {none} = 1} ∩
      (⋂ A, ⋂ (_ : auth A), {v | cond v A = 0}) ∩
      (⋂ A, ⋂ (_ : ¬auth A), {v | cond v A = 1}) := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun s ↦ ⟨⟨⟨s.cone,s.unit⟩,s.qualified⟩,s.forbidden⟩,
      fun s ↦ ⟨s.1.1.1,s.1.1.2,s.1.2,s.2⟩⟩
  rw [eq]
  exact ((cone_closed.inter (isClosed_eq (continuous_apply _) continuous_const)).inter
    (isClosed_iInter fun A ↦ isClosed_iInter fun _ ↦ isClosed_eq (cc A) continuous_const)).inter
    (isClosed_iInter fun A ↦ isClosed_iInter fun _ ↦ isClosed_eq (cc A) continuous_const)

def normalized (D : FiniteScheme P) (C : Finset (Option P)) :=
  D.observations.profile C / D.secretEntropy

omit [Fintype P] in
theorem normalized_slice {D : FiniteScheme P} (hp : D.perfect auth)
    (hs : 0 < D.secretEntropy) : Slice auth (normalized D) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold normalized
    simpa only [div_eq_inv_mul] using
      (entropyApproximable_profile D.observations).smul_pos _ (inv_pos.mpr hs)
  · rw [normalized, D.observation_secret, div_self hs.ne']
  · intro A ha
    simp [cond, normalized, D.observation_access hp A, ha]
  · intro A ha
    simp [cond, normalized, D.observation_access hp A, ha, add_div, div_self hs.ne']

end
end Sharing
