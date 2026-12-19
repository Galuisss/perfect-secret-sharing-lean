import Sharing.Cone

/-! Equivalence between approximating by rescaled finite profiles and
taking the ordinary closure of entropy vectors in bits. -/
open CsirmazAudit Finset Filter Real Topology
namespace Sharing
noncomputable section

variable {Ω X : Type} [Fintype Ω] [Fintype X] [DecidableEq X]
private def eraseLaw (μ : FiniteLaw Ω) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    FiniteLaw (Option Ω) where
  prob
    | none => 1-p
    | some x => p * μ.prob x
  nonneg
    | none => sub_nonneg.mpr hp.2
    | some x => mul_nonneg hp.1 (μ.nonneg x)
  total := by rw [Fintype.sum_option]; simp [← Finset.mul_sum,μ.total]

private theorem erase_entropy (μ : FiniteLaw Ω) (f : Ω → X) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    entropy (margin (Option.map f) (eraseLaw μ hp).prob) =
      negMulLog (1-p) + negMulLog p + p * entropy (margin f μ.prob) := by
  have none_mass : margin (Option.map f) (eraseLaw μ hp).prob none = 1-p := by
    rw [margin,Fintype.sum_option]
    simp [eraseLaw]
  have some_mass (x) : margin (Option.map f) (eraseLaw μ hp).prob (some x) =
      p * margin f μ.prob x := by
    rw [margin,Fintype.sum_option]
    simp [eraseLaw,margin,Finset.mul_sum,mul_ite]
  rw [entropy,Fintype.sum_option,none_mass]
  simp only [some_mass,Real.negMulLog_mul,Finset.sum_add_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,margin_total,μ.total,one_mul,entropy]
  ring

variable {E : Type} [DecidableEq E]

private def visible (D : ObservationLaw E) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ObservationLaw E where
  Row := Option D.Row
  finiteRow := inferInstance
  law := eraseLaw D.law hp
  Alphabet i := Option (D.Alphabet i)
  finiteAlphabet _ := inferInstance
  eqAlphabet _ := inferInstance
  coordinate i := Option.map (D.coordinate i)

private theorem visible_profile (D : ObservationLaw E) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (S : Finset E) (hs : S.Nonempty) :
    (visible D hp).profile S =
      negMulLog (1-p) + negMulLog p + p * D.profile S := by
  obtain ⟨i,hi⟩ := hs
  let e : Option ((j : S) → D.Alphabet j.val) ↪ ((j : S) → (visible D hp).Alphabet j.val) :=
    ⟨fun z j ↦ Option.map (fun v ↦ v j) z,by
      intro x y h
      have h' (j : S) : Option.map (fun v ↦ v j) x = Option.map (fun v ↦ v j) y :=
        congrFun h j
      cases x <;> cases y
      · rfl
      · exact False.elim (by simpa using h' ⟨i,hi⟩)
      · exact False.elim (by simpa using h' ⟨i,hi⟩)
      · exact congrArg some (funext fun j ↦ Option.some.inj (h' j))⟩
  have eq : (visible D hp).restrict S = e ∘ Option.map (D.restrict S) := by
    funext x j
    change Option D.Row at x
    cases x <;> rfl
  rw [ObservationLaw.profile, eq]
  exact (entropy_margin_embedding _ e (eraseLaw D.law hp).prob).trans
    (erase_entropy D.law (D.restrict S) hp)

def bitProfile (D : ObservationLaw E) : Finset E → ℝ :=
  fun S ↦ D.profile S / log 2

variable [Fintype E]

private theorem rescaled_limit (D : ObservationLaw E) (a : ℝ) (ha : 0 < a) :
    (fun S ↦ a * D.profile S) ∈ closure (Set.range (bitProfile (E := E))) := by
  let p (n : ℕ) := a * log 2 / (n : ℝ)
  have lp : 0 < log 2 := log_pos (by norm_num)
  have lim : Tendsto p atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have err : Tendsto (fun n ↦ (negMulLog (1-p n) + negMulLog (p n)) / log 2)
      atTop (𝓝 0) := by
    simpa using ((continuous_negMulLog.continuousAt.tendsto.comp
      (tendsto_const_nhds (x := (1:ℝ)) |>.sub lim)).add
      (continuous_negMulLog.continuousAt.tendsto.comp lim)).div_const (log 2)
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨n,⟨hn,hp⟩,hε⟩ := (((eventually_gt_atTop (0 : ℕ)).and
    (lim.eventually_lt_const zero_lt_one)).and (Metric.tendsto_nhds.mp err ε he)).exists
  have hb : p n ∈ Set.Icc (0:ℝ) 1 := ⟨by unfold p; positivity,hp.le⟩
  let V := visible (repeatObservations D n) hb
  refine ⟨_,⟨V,rfl⟩,(dist_pi_lt_iff he).mpr ?_⟩
  intro S
  rw [dist_comm,Real.dist_eq,bitProfile]
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simpa only [D.profile_empty,V.profile_empty,mul_zero,zero_div,sub_zero,abs_zero] using he
  · unfold V
    rw [visible_profile _ hb S hs,repeat_profile,add_div]
    have eq : p n * (n * D.profile S) / log 2 = a * D.profile S := by
      unfold p
      field_simp
    rw [eq,add_sub_cancel_right]
    simpa only [Real.dist_eq,sub_zero] using hε

theorem almost_entropic_iff {h : Finset E → ℝ} :
    EntropyApproximable h ↔ h ∈ closure (Set.range (bitProfile (E := E))) := by
  constructor
  · apply cone_extend isClosed_closure
    intro D b hb
    simpa only [div_eq_inv_mul] using rescaled_limit D b⁻¹ (inv_pos.mpr hb)
  · intro hx
    apply closure_minimal _ cone_closed hx
    rintro _ ⟨D,rfl⟩
    exact fun ε he ↦ ⟨log 2,D,log_pos (by norm_num),fun S ↦ by simpa [bitProfile] using he⟩

end
end Sharing
