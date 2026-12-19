import Sharing.Nine.PrimalSpec
import Mathlib.FieldTheory.Finite.GaloisField

/-! The rank profile from bounded lists of field values on dense sets. -/
namespace Sharing.Nine
open CsirmazAudit Finset Real Filter Topology
noncomputable section

private theorem entropy_factor {Ω A B : Type} [Fintype Ω] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (μ : FiniteLaw Ω) (f : Ω → A) (g : Ω → B)
    (factor : ∀ x y, f x = f y → g x = g y) :
    entropy (margin g μ.prob) ≤ entropy (margin f μ.prob) := by
  classical
  have : Nonempty Ω := by by_contra! hx; simpa using μ.total
  let b : A → B := fun _ ↦ g (Classical.arbitrary Ω)
  let u := Function.extend f g b
  have fac : Function.FactorsThrough g f := fun {x y} ↦ factor x y
  have eq : u ∘ f = g := fac.extend_comp b
  let e : A ↪ A × B := ⟨fun a ↦ (a,u a),fun _ _ h ↦ congrArg Prod.fst h⟩
  have joint := entropy_margin_embedding f e μ.prob
  change entropy (margin (fun x ↦ (f x,(u ∘ f) x)) μ.prob) = _ at joint
  rw [eq,entropy_chain] at joint
  rw [← joint]
  exact le_add_of_nonneg_right (sum_nonneg (fun y _ ↦ mul_nonneg
    ((pushLaw g μ).nonneg y) (entropy_nonnegative (pushLaw f (μ.condition g y)))))

variable {K : Type} [Fintype K] [DecidableEq K] {cl : Finset E → Finset E}
  {good : Finset (Fin 6 → K)} {f : E → (Fin 6 → K) → K}

def readOut (f : E → (Fin 6 → K) → K) (S : Finset E) (x : ↥good) : S → K :=
  fun i ↦ f i.val x.val

private theorem encode (sample : PrimalSample cl good f) (S : Finset E)
    (i : E) (hi : i ∈ cl S) :
    ∃ a : ↥good → Fin 6, ∀ x y : ↥good, readOut f S x = readOut f S y →
      a x = a y → f i x.val = f i y.val := by
  classical
  let V := Set.range (readOut (good := good) f S)
  let t (v : V) := (good.filter fun y ↦ ∀ j : S, f j.val y = v.val j).image (f i)
  have hcard (v : V) : (t v).card ≤ 6 := by
    obtain ⟨_,x,rfl⟩ := v
    simpa [t,readOut] using! sample.bound S i hi x.val x.property
  let enc (v : V) : ↥(t v) ↪ Fin 6 := (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (by rw [Fintype.card_coe]; exact hcard v))
  let v (x : ↥good) : V := ⟨_,x,rfl⟩
  let u (x : ↥good) : ↥(t (v x)) :=
    ⟨_,mem_image.mpr ⟨x.val,mem_filter.mpr ⟨x.property,fun _ ↦ rfl⟩,rfl⟩⟩
  refine ⟨fun x ↦ enc (v x) (u x),fun x y hxy e ↦ ?_⟩
  have same (p q : V) (h : p = q) (b : ↥(t p)) (c : ↥(t q))
      (e : enc p b = enc q c) : b.val = c.val := by
    subst q
    exact congrArg Subtype.val ((enc p).injective e)
  exact same _ _ (Subtype.ext hxy) (u x) (u y) e

abbrev output (f : E → (Fin 6 → K) → K) (good : Finset (Fin 6 → K)) [Nonempty ↥good] :
    ObservationLaw E where
  Row := ↥good
  finiteRow := inferInstance
  law := uniformLaw _
  Alphabet _ := K
  finiteAlphabet _ := inferInstance
  eqAlphabet _ := inferInstance
  coordinate i x := f i x.val

variable [Nonempty ↥good]

private theorem bounded_info (sample : PrimalSample cl good f) (S A : Finset E) (sub : A ⊆ cl S) :
    (output f good).profile A ≤ (output f good).profile S + 10 * log 6 := by
  choose a ha using fun i : A ↦ encode sample S i.val (sub i.property)
  let g (x : ↥good) (i : A) := a i x
  let μ := uniformLaw ↥good
  have factor (x y : ↥good) (e : (readOut f S x,g x) = (readOut f S y,g y)) :
      readOut f A x = readOut f A y := by
    funext i
    exact ha i _ _ (Prod.mk.inj e).1 (congrFun (Prod.mk.inj e).2 i)
  refine (entropy_factor μ _ _ factor).trans ((entropy_joint_le μ (readOut f S) g).trans ?_)
  apply add_le_add le_rfl
  have b := entropy_le_log_card (pushLaw g μ)
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow,Nat.cast_ofNat,log_pow] at b
  have hs : A.card ≤ 10 := by simpa [E] using card_le_univ A
  exact b.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (log_nonneg (by norm_num)))

private theorem output_cap (S : Finset E) :
    (output f good).profile S ≤ S.card * log (Fintype.card K) := by
  have b := entropy_le_log_card (pushLaw (readOut f S) (uniformLaw ↥good))
  rw [Fintype.card_fun,Fintype.card_coe,Nat.cast_pow,Real.log_pow] at b
  exact b

private theorem output_joint (sample : PrimalSample cl good f) :
    (output f good).profile univ = log good.card := by
  let e : ↥good ↪ (↥(univ : Finset E) → K) :=
    ⟨readOut f univ,fun x y h ↦ Subtype.ext (sample.inj _ x.property _ y.property
      (fun i ↦ congrFun h ⟨i,mem_univ _⟩))⟩
  have same := entropy_margin_embedding id e (uniformLaw ↥good).prob
  have eq : margin id (uniformLaw ↥good).prob = (uniformLaw ↥good).prob := by
    funext x; simp [margin]
  rw [eq,uniform_entropy,Fintype.card_coe] at same
  exact same

private theorem output_bounds (sample : PrimalSample cl good f) (rk : RankClosure cl)
    (S : Finset E) (hq : 1 < Fintype.card K) :
    |(output f good).profile S - (rankN S : ℝ) * log (Fintype.card K)| ≤
      log 2 + 10 * log 6 := by
  obtain ⟨B,sub,r,inc,T,add,full⟩ := rk S
  let d := output f good
  have b := bounded_info sample B S inc
  have c := output_cap (f := f) (good := good) B
  have lo := bounded_info sample (B ∪ T) univ (by rw [full])
  rw [output_joint sample] at lo
  have subadd := cone_subadd (entropyApproximable_profile d) B T
  have mono := d.profile_mono sub
  have t := output_cap (f := f) (good := good) T
  have l2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  have lb : 6 * log (Fintype.card K) ≤ log 2 + log good.card := by
    have gpos : 0 < good.card := card_pos.mpr (by obtain ⟨x⟩ := ‹Nonempty ↥good›; exact ⟨x,x.property⟩)
    have qpos : 0 < Fintype.card K := by omega
    have bnd := log_le_log (show (0 : ℝ) < (Fintype.card K : ℝ)^6 by positivity)
      (show (Fintype.card K : ℝ)^6 ≤ 2 * (good.card : ℝ) by exact_mod_cast sample.large)
    rw [log_pow,log_mul (by positivity) (by positivity)] at bnd
    norm_num at bnd
    exact bnd
  have e : (T.card : ℝ) + B.card = 6 := by exact_mod_cast add
  have eq := congrArg (fun x : ℝ ↦ x * log (Fintype.card K)) e
  dsimp [d] at mono subadd
  rw [← r]
  exact abs_le.mpr ⟨by linarith only [lo,subadd,mono,t,lb,eq],by linarith only [b,c,l2]⟩

theorem primal_entropy (data : PrimalData) :
    EntropyApproximable (fun A : Finset E ↦ (rankN A : ℝ)) := by
  classical
  obtain ⟨cl,rk,N,sample⟩ := data
  intro ε he
  have growth := tendsto_natCast_atTop_atTop.atTop_mul_const (log_pos (by norm_num : (1 : ℝ) < 2))
  obtain ⟨n,hn,hn',hl⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (((tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).eventually
      (eventually_ge_atTop N)).and (growth.eventually
      (eventually_gt_atTop ((log 2 + 10 * log 6)/ε))))).exists
  let F := GaloisField 2 n
  let : Fintype F := Fintype.ofFinite _
  have card : Fintype.card F = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 n hn.ne'
  have hq : 1 < Fintype.card F := card.symm ▸ one_lt_pow₀ (by decide) hn.ne'
  obtain ⟨G,f,hf⟩ := sample F (by rw [card];exact hn')
  have : Nonempty ↥G := by
    have gp : 0 < 2 * G.card := lt_of_lt_of_le (pow_pos (by omega) _) hf.large
    exact (card_pos.mp (by omega : 0 < G.card)).to_subtype
  have hlog : 0 < log (Fintype.card F) := log_pos (by exact_mod_cast hq)
  refine ⟨log (Fintype.card F), output f G,hlog,fun S ↦ ?_⟩
  have hi : log 2 + 10 * log 6 < ε * log (Fintype.card F) := by
    rw [mul_comm ε,card,Nat.cast_pow,Nat.cast_ofNat,log_pow]
    exact (div_lt_iff₀ he).mp hl
  have hb := (div_lt_iff₀ hlog).mpr ((output_bounds hf rk S hq).trans_lt hi)
  simpa only [abs_of_pos hlog, sub_div, mul_div_cancel_right₀ _ hlog.ne'] using
    (show |((output f G).profile S - (rankN S : ℝ) * log (Fintype.card F)) /
        log (Fintype.card F)| < ε from by rw [abs_div];simpa [abs_of_pos hlog] using hb)
end
end Sharing.Nine
