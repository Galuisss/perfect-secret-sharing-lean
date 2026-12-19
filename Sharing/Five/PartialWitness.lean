import Sharing.Five.LinearWitness
import Sharing.Five.Targets
import Sharing.Gap

open CsirmazAudit Finset
open scoped BigOperators

namespace Sharing.Five

structure Summary where
  condLo : Finset Players → ℚ
  condHi : Finset Players → ℚ
  shareHi : Players → ℚ

def Summary.Certified (s : Summary) : Prop :=
  ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧
    (∀ A, (s.condLo A : ℝ) ≤ cond h A ∧ cond h A ≤ (s.condHi A : ℝ)) ∧
    ∀ p, h {some p} ≤ (s.shareHi p : ℝ)

def linearSummary (sets : Finset (Finset Players)) (cost : Players → ℕ) : Summary where
  condLo A := if generatedAccess sets A then 0 else 1
  condHi A := if generatedAccess sets A then 0 else 1
  shareHi p := cost p

theorem linearSummary_certified (sets : Finset (Finset Players)) (cost : Players → ℕ)
    (w : ∃ h : Finset (Option Players) → ℝ, EntropyApproximable h ∧ h {none} = 1 ∧
      (∀ A, cond h A = if generatedAccess sets A then 0 else 1) ∧ ∀ p, h {some p} ≤ cost p) :
    (linearSummary sets cost).Certified := by
  obtain ⟨h,hg,_,hc,hp⟩ := w
  refine ⟨h,hg,fun A ↦ ?_,fun p ↦ ?_⟩
  · simp only [linearSummary, hc]
    split <;> norm_num
  · simpa only [linearSummary, Rat.cast_natCast] using hp p

/-- Bounds on the normalized conditional entropies from any simultaneous
enclosures of the raw coalition entropies. -/
def rawSummaryWith (low high : Finset (Option Players) → ℚ) (l u : ℚ) : Summary where
  condLo A :=
    max 0 (low (insert none (A.image some)) - high (A.image some)) / u
  condHi A :=
    max 0 (high (insert none (A.image some)) - low (A.image some)) / l
  shareHi p := high {some p} / l

theorem rawSummaryWith_certified (low high : Finset (Option Players) → ℚ) (l u : ℚ) (b : ℝ)
    (h : Finset (Option Players) → ℝ) (hh : EntropyApproximable h)
    (secret : 0 < l) (blo : (l : ℝ) ≤ b) (bhi : b ≤ (u : ℝ)) (near : ∀ C, (low C : ℝ) ≤ h C ∧ h C ≤ (high C : ℝ)) :
    (rawSummaryWith low high l u).Certified := by
  classical
  have slo : (0 : ℝ) < l := by exact_mod_cast secret
  have sh : 0 < b := slo.trans_le blo
  have shi : (0 : ℝ) < u := sh.trans_le bhi
  refine ⟨fun C ↦ h C / b, ?_, fun A ↦ ?_, fun p ↦ ?_⟩
  · simpa only [div_eq_inv_mul] using hh.smul_pos _ (inv_pos.mpr sh)
  · dsimp only [rawSummaryWith, cond]
    rw [← sub_div]
    push_cast
    let B := A.image some
    let S := insert none B
    have hd : 0 ≤ h S - h B := sub_nonneg.mpr (cone_mono hh (Finset.subset_insert _ _))
    have h₁ := sub_le_sub (near S).1 (near B).2
    have h₂ := sub_le_sub (near S).2 (near B).1
    constructor
    · refine (div_le_div_of_nonneg_right (max_le hd h₁) shi.le).trans ?_
      exact div_le_div_of_nonneg_left hd sh bhi
    · refine (div_le_div_of_nonneg_left hd slo blo).trans ?_
      exact div_le_div_of_nonneg_right (h₂.trans (le_max_right _ _)) slo.le
  · dsimp only [rawSummaryWith]
    push_cast
    exact (div_le_div_of_nonneg_left (cone_nonneg hh _) slo blo).trans
      (div_le_div_of_nonneg_right (near _).2 slo.le)

def rawSummary (low high : Finset (Option Players) → ℚ) : Summary :=
  rawSummaryWith low high (low {none}) (high {none})

theorem rawSummary_certified (low high : Finset (Option Players) → ℚ)
    (h : Finset (Option Players) → ℝ) (hh : EntropyApproximable h)
    (secret : 0 < low {none}) (near : ∀ C, (low C : ℝ) ≤ h C ∧ h C ≤ (high C : ℝ)) :
    (rawSummary low high).Certified :=
  rawSummaryWith_certified low high _ _ _ h hh secret (near _).1 (near _).2 near

def mix : List (ℕ × Summary) → Summary
  | [] => ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩
  | (w,s) :: rest =>
      let tail := mix rest
      ⟨fun A ↦ w * s.condLo A + tail.condLo A,
       fun A ↦ w * s.condHi A + tail.condHi A,
       fun i ↦ w * s.shareHi i + tail.shareHi i⟩

theorem mix_certified (xs : List (ℕ × Summary)) (hs : ∀ x ∈ xs, x.2.Certified) : (mix xs).Certified := by
  induction xs with
  | nil => exact ⟨fun _ ↦ 0, entropyApproximable_zero, by simp [mix, cond], by simp [mix]⟩
  | cons x xs ih =>
    obtain ⟨h,hg,hc,hs₁⟩ := hs x (List.mem_cons_self)
    obtain ⟨g,gg,gc,hs₂⟩ := ih (fun y hy ↦ hs y (List.mem_cons_of_mem _ hy))
    refine ⟨fun C ↦ (x.1 : ℝ) * h C + g C, (hg.mul_nonneg _ (Nat.cast_nonneg _)).add gg, ?_, ?_⟩
    · intro A
      have eq : cond (fun C ↦ (x.1 : ℝ) * h C + g C) A = x.1 * cond h A + cond g A := by
        unfold cond
        ring
      rw [eq]
      rcases x with ⟨w,s⟩
      simp only [mix, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast]
      exact ⟨add_le_add (mul_le_mul_of_nonneg_left (hc A).1 (Nat.cast_nonneg _)) (gc A).1,
        add_le_add (mul_le_mul_of_nonneg_left (hc A).2 (Nat.cast_nonneg _)) (gc A).2⟩
    · intro p
      rcases x with ⟨w,s⟩
      simp only [mix, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast]
      exact add_le_add (mul_le_mul_of_nonneg_left (hs₁ p) (Nat.cast_nonneg _)) (hs₂ p)

theorem normalized_of_summary (t : Target) (s : Summary) (cert : s.Certified)
    (a d : ℚ) (hd : 0 < d) (F : Finset (Finset Players))
    (covers : ∀ B, ¬auth t B → ∃ C ∈ F, B ⊆ C)
    (qual : ∀ A ∈ generators t, s.condHi A ≤ a)
    (forb : ∀ B ∈ F, a + d ≤ s.condLo B) :
    ∃ v : Finset (Option Players) → ℝ, Slice (auth t) v ∧
      ∀ p, v {some p} ≤ (s.shareHi p : ℝ) / d := by
  obtain ⟨h,hg,hc,hp⟩ := cert
  have gap : GapAt (auth t) h (a : ℝ) (d : ℝ) := by
    constructor
    · rintro A ⟨C,hC,sub⟩
      exact (cond_antitone hg sub).trans ((hc C).2.trans (Rat.cast_le.mpr (qual C hC)))
    · intro A hn
      obtain ⟨C,hC,sub⟩ := covers A hn
      have b : (a : ℝ) + d ≤ (s.condLo C : ℝ) := by exact_mod_cast forb C hC
      exact b.trans ((hc C).1.trans (cond_antitone hg sub))
  have dpos : (0 : ℝ) < d := Rat.cast_pos.mpr hd
  obtain ⟨v,hv,hc⟩ := normalize_gap (target_access t) hg gap dpos
  exact ⟨v,hv,fun p ↦ (hc p).trans (div_le_div_of_nonneg_right (hp p) dpos.le)⟩

theorem separated_of_summary (t : Target) (s : Summary) (cert : s.Certified)
    (a d : ℚ) (hd : 0 < d) (F : Finset (Finset Players))
    (covers : ∀ B, ¬auth t B → ∃ C ∈ F, B ⊆ C)
    (qual : ∀ A ∈ generators t, s.condHi A ≤ a)
    (forb : ∀ B ∈ F, a + d ≤ s.condLo B)
    (capacity : (∑ i, (normal t i : ℚ) * s.shareHi i) < threshold t * d) :
    ∃ v : Finset (Option Players) → ℝ, Slice (auth t) v ∧
      (∑ i, (normal t i : ℝ) * v {some i}) < (threshold t : ℝ) := by
  obtain ⟨v,hv,hc⟩ := normalized_of_summary t s cert a d hd F covers qual forb
  have dpos : (0 : ℝ) < d := Rat.cast_pos.mpr hd
  refine ⟨v,hv,lt_of_le_of_lt (Finset.sum_le_sum (fun i _ ↦
    mul_le_mul_of_nonneg_left (hc i) (Nat.cast_nonneg _))) ?_⟩
  change (∑ i, (normal t i : ℝ) * ((s.shareHi i : ℝ) / d)) < (threshold t : ℝ)
  simp only [← mul_div_assoc, ← Finset.sum_div]
  exact (div_lt_iff₀ dpos).mpr (by exact_mod_cast capacity)

end Sharing.Five
