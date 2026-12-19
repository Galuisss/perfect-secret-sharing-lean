import Sharing.Gap
import Sharing.Existence
import Mathlib.Topology.Order.Compact

/-! Compact sublevels and attainment on the normalized cone. -/
open CsirmazAudit Finset Filter
namespace Sharing
noncomputable section
variable {P : Type} [Fintype P] {auth : Finset P → Prop}

theorem Access.inhabited (ha : Access auth) : Nonempty P := by
  by_contra! e
  exact ha.empty (by simpa using ha.full)

variable [Nonempty P]
abbrev Profile (P : Type) := Finset (Option P) → ℝ

def cost (h : Profile P) : ℝ := univ.sup' univ_nonempty fun i : P ↦ h {some i}

variable {h : Profile P}

theorem cost_le {t : ℝ} (a : ∀ i : P, h {some i} ≤ t) : cost h ≤ t :=
  Finset.sup'_le _ _ (fun i _ ↦ a i)

theorem le_cost (h : Profile P) (i : P) : h {some i} ≤ cost h :=
  Finset.le_sup' (fun j : P ↦ h {some j}) (mem_univ i)

theorem cost_attained (h : Profile P) : ∃ i : P, cost h = h {some i} := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty (fun j : P ↦ h {some j})
  exact ⟨i,hi⟩

theorem cost_continuous : Continuous (cost (P := P)) :=
  Continuous.finset_sup'_apply (f := fun i : P ↦ fun h : Profile P ↦ h {some i})
    univ_nonempty (fun _ _ ↦ continuous_apply _)

variable [DecidableEq P]

theorem cost_nonneg (good : EntropyApproximable h) : 0 ≤ cost h :=
  (cone_nonneg good _).trans (le_cost h (Classical.arbitrary P))

theorem pivot (ha : Access auth) (s : Slice auth h) : 1 ≤ cost h := by
  classical
  let T := univ.filter auth
  obtain ⟨A,hA,minA⟩ := exists_min_image T card ⟨univ,mem_filter.mpr ⟨mem_univ _,ha.full⟩⟩
  have a := (mem_filter.mp hA).2
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (show A ≠ ∅ from fun e ↦ ha.empty (e ▸ a))
  let B := A.erase i
  have n : ¬auth B := fun hb ↦ (card_erase_lt_of_mem hi).not_ge
    (minA B (mem_filter.mpr ⟨mem_univ _,hb⟩))
  have eq : insert (some i) (B.image some) = A.image some := by
    rw [← image_insert, insert_erase hi]
  have sub := cone_mono s.cone (show insert none (B.image some) ⊆ insert none (A.image some)
    from insert_subset_insert none (image_mono some (erase_subset i A)))
  have upper := cone_subadd s.cone {some i} (B.image some)
  rw [singleton_union, eq] at upper
  have hq := s.qualified A a
  have hf := s.forbidden B n
  unfold cond at hq hf
  linarith [le_cost h i]

theorem joint_bound (ha : Access auth) (s : Slice auth h) (C : Finset (Option P)) :
    h C ≤ Fintype.card P * cost h := by
  have eq : (univ : Finset (Option P)) = insert none (univ.image some) := by
    ext i; cases i <;> simp
  have high := cone_mono s.cone (subset_univ C)
  rw [eq, sub_eq_zero.mp (s.qualified _ ha.full)] at high
  apply high.trans
  apply (cone_sum s.cone _).trans
  have inj : Function.Injective (some : P → Option P) := Option.some_injective _
  rw [sum_image inj.injOn]
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    (sum_le_sum (s := univ) (fun i _ ↦ le_cost h i))

omit [Nonempty P] in
theorem slice_nonempty (ha : Access auth) : ∃ h, Slice auth h := by
  obtain ⟨D,hp,_,hs⟩ := perfect_scheme_exists ha
  exact ⟨_,normalized_slice hp (by rw [hs]; exact Real.log_pos (by norm_num))⟩

def relaxed (auth : Finset P → Prop) : ℝ :=
  sInf (cost '' {h : Profile P | Slice auth h})

theorem optimum (ha : Access auth) :
    ∃ h : Profile P, Slice auth h ∧ cost h = relaxed auth ∧
      ∀ v : Profile P, Slice auth v → relaxed auth ≤ cost v := by
  obtain ⟨h,hs⟩ := slice_nonempty ha
  let T := {v : Profile P | Slice auth v} ∩ {v | cost v ≤ cost h}
  have ht : IsClosed T := (slice_closed auth).inter (isClosed_le cost_continuous continuous_const)
  have sub : T ⊆ Set.Icc 0 (fun _ ↦ (Fintype.card P : ℝ) * cost h) := by
    rintro v ⟨hv,hc⟩
    exact ⟨cone_nonneg (Slice.cone hv),fun C ↦ (joint_bound ha hv C).trans
      (mul_le_mul_of_nonneg_left hc (by positivity))⟩
  have comp := isCompact_Icc.of_isClosed_subset ht sub
  obtain ⟨v,hv,hm⟩ := comp.exists_isMinOn ⟨h,hs,le_refl (cost h)⟩ cost_continuous.continuousOn
  have least : IsLeast (cost '' {g : Profile P | Slice auth g}) (cost v) := by
    refine ⟨⟨v,hv.1,rfl⟩,?_⟩
    rintro _ ⟨g,hg,rfl⟩
    rcases le_total (cost g) (cost h) with hle|hle
    · exact hm ⟨hg,hle⟩
    · exact le_trans hv.2 hle
  rw [relaxed, least.csInf_eq]
  exact ⟨v,hv.1,rfl,fun w hw ↦ least.2 ⟨w,hw,rfl⟩⟩

theorem relaxed_one (ha : Access auth) : 1 ≤ relaxed auth := by
  obtain ⟨v,hv,he,_⟩ := optimum ha
  exact (pivot ha hv).trans_eq he

theorem relaxed_le (ha : Access auth) (s : Slice auth h) : relaxed auth ≤ cost h := by
  obtain ⟨_,_,_,hmin⟩ := optimum ha
  exact hmin h s

theorem gap_bound (ha : Access auth) (good : EntropyApproximable h)
    {a d : ℝ} (gap : GapAt auth h a d) : relaxed auth * d ≤ cost h := by
  rcases le_or_gt d 0 with hd|hd
  · exact (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans (relaxed_one ha)) hd).trans
      (cost_nonneg good)
  obtain ⟨v,hv,hle⟩ := normalize_gap ha good gap hd
  apply (le_div_iff₀ hd).mp
  exact (relaxed_le ha hv).trans (cost_le fun i ↦ (hle i).trans
    (div_le_div_of_nonneg_right (le_cost h i) hd.le))

end
end Sharing
