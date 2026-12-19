import Sharing.AK
import Sharing.Nine.CertificateRows

open CsirmazAudit Finset

namespace Sharing.Nine

private def replace (p i : Fin 21) : Option (Fin 21) := if i = p then none else some i

private theorem replace_image {S : Finset (Fin 21)} {p : Fin 21} (hp : p ∉ S) :
    S.image (replace p) = S.image some :=
  Finset.image_congr fun i hi => by
    have hn : i ≠ p := by
      intro he
      exact hp (by simpa [he] using hi)
    simp [replace, hn]

theorem ak_ambient {h : Finset (Fin 21) → ℝ} (hh : EntropyApproximable h)
    (p : Fin 21) (U Z C : Finset (Fin 21)) (hpU : p ∉ U) (hpZ : p ∉ Z) (hpC : p ∉ C) :
    ∃ H : Finset (Fin 21) → ℝ,
      EntropyApproximable H ∧
      (∀ S : Finset (Fin 21), p ∉ S → H S = h S) ∧
      H (insert p (U ∪ C)) = H (U ∪ C) ∧
      ∀ T, T ⊆ U → H (insert p (T ∪ C)) - H (insert p C) = H (T ∪ Z ∪ C) - H (Z ∪ C) := by
  obtain ⟨F,hF,hOld,hFull,hsub⟩ := ak_extension hh (U ∪ C) (Z ∪ C)
  let H (S : Finset (Fin 21)) := F (S.image (replace p))
  have hpres (S : Finset (Fin 21)) (hp : p ∉ S) : H S = h S := by
    simp [H, replace_image hp, hOld]
  have himage (S : Finset (Fin 21)) (hp : p ∉ S) :
      H (insert p S) = F (insert none (S.image some)) := by
    simp [H, Finset.image_insert, replace_image hp, replace]
  refine ⟨H,hF.reindex (replace p),hpres,?_,?_⟩
  · have hu : p ∉ U ∪ C := by simp [hpU,hpC]
    rw [himage _ hu, hFull, hpres _ hu]
  · intro T hT
    have hpT : p ∉ T := fun e => hpU (hT e)
    have hTC : p ∉ T ∪ C := by simp [hpT,hpC]
    have hTZC : p ∉ T ∪ Z ∪ C := by simp [hpT,hpZ,hpC]
    have hZC : p ∉ Z ∪ C := by simp [hpZ,hpC]
    rw [himage _ hTC, himage _ hpC, hpres _ hTZC, hpres _ hZC]
    have a := hsub (T ∪ C) (Finset.union_subset_union hT (Finset.Subset.refl _))
    have b := hsub C Finset.subset_union_right
    have e₁ : (T ∪ C) ∪ (Z ∪ C) = T ∪ Z ∪ C := by
      ext i
      simp only [Finset.mem_union]
      tauto
    rw [e₁] at a
    rw [Finset.union_eq_right.mpr Finset.subset_union_right, sub_self] at b
    linarith

def Preserves (h H : Finset (Fin 21) → ℝ) (B : ℕ) : Prop :=
  ∀ a, a < B → H (maskSet 21 a) = h (maskSet 21 a)

theorem Preserves.trans {h H G : Finset (Fin 21) → ℝ} {B C : ℕ}
    (h₁ : Preserves h H B) (h₂ : Preserves H G C) (hBC : B ≤ C) :
    Preserves h G B := fun a ha => (h₂ a (ha.trans_le hBC)).trans (h₁ a ha)

theorem Preserves.restrict {h H : Finset (Fin 21) → ℝ} {B C : ℕ}
    (h₁ : Preserves h H B) (hBC : C ≤ B) : Preserves h H C := fun a ha => h₁ a (ha.trans_le hBC)

theorem preserves_form {h H : Finset (Fin 21) → ℝ} {B : ℕ} (hh : Preserves h H B)
    (l : Form) (hl : ∀ x ∈ l, x.1 < B) :
    l.eval (fun a => H (maskSet 21 a)) = l.eval (fun a => h (maskSet 21 a)) := by
  unfold Form.eval
  congr 1
  apply List.map_congr_left
  intro x hx
  obtain ⟨a,w⟩ := x
  change (w : ℝ) * H (maskSet 21 a) = (w : ℝ) * h (maskSet 21 a)
  rw [hh _ (hl (a,w) hx)]

private theorem akMasks_bounds :
    ∀ p ∈ knownAK, let (x,y,z) := akMasks p
      0 < p ∧ p ≤ 21 ∧ x < 2^(p-1) ∧ y < 2^(p-1) ∧ z < 2^(p-1) ∧
        (if 20 ≤ p then contractionMask else 0) < 2^(p-1) := by decide

private theorem akForm_bound₀ :
    ∀ p ∈ knownAK, ∀ i ∈ ([0,1,2,3] : List ℕ), ∀ x ∈ akForm p i, x.1 < 2^p := by
  decide

theorem akForm_bound {p i : ℕ} (hp : p ∈ knownAK) (hi : i ≤ 3) :
    ∀ x ∈ akForm p i, x.1 < 2^p := by
  apply akForm_bound₀ p hp i
  have q : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases q with rfl | rfl | rfl | rfl <;> decide

private theorem mask_disjoint_slot {p : Fin 21} {a : ℕ} (ha : a < 2^p.val) :
    p ∉ maskSet 21 a := by
  simp [maskSet, Nat.testBit_eq_false_of_lt ha]

theorem ak_step {h : Finset (Fin 21) → ℝ} (hh : EntropyApproximable h)
    (p : ℕ) (hp : p ∈ knownAK) :
    ∃ H : Finset (Fin 21) → ℝ, EntropyApproximable H ∧
      Preserves h H (2^(p-1)) ∧ ∀ i, i ≤ 3 → (akForm p i).eval (fun a => H (maskSet 21 a)) = 0 := by
  rcases hp' : akMasks p with ⟨x,y,z⟩
  have hb := akMasks_bounds p hp
  rw [hp'] at hb
  obtain ⟨hp0,hp21,hx,hy,hz,hc⟩ := hb
  let P : Fin 21 := ⟨p-1, by omega⟩
  let X := maskSet 21 x
  let Y := maskSet 21 y
  let Z := maskSet 21 z
  let c := if 20 ≤ p then contractionMask else 0
  let C := maskSet 21 c
  have hu : P ∉ X ∪ Y := by
    simp [X,Y,mask_disjoint_slot (p := P) hx, mask_disjoint_slot (p := P) hy]
  obtain ⟨H,hH,hpres,hfull,hcond⟩ := ak_ambient hh P (X ∪ Y) Z C hu
    (mask_disjoint_slot (p := P) hz) (mask_disjoint_slot (p := P) hc)
  refine ⟨H,hH,fun a ha => hpres _ (mask_disjoint_slot (p := P) ha),?_⟩
  have haug (a : ℕ) : maskSet 21 (augmented p a) = maskSet 21 a ∪ C := by
    simp [augmented, C, c]
    split <;> simp_all
  have hpow : maskSet 21 (2^(p-1)) = {P} := maskSet_single P
  intro i hi
  have q : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hx' := hcond X (Finset.subset_union_left (s₂ := Y))
  have hy' := hcond Y (Finset.subset_union_right (s₁ := X))
  have hxy := hcond (X ∪ Y) (Finset.Subset.refl _)
  rcases q with rfl | rfl | rfl | rfl
  · simp [akForm, hp', Form.eval, haug, hpow, -Finset.union_assoc, X, Y, hfull]
  · simp only [akForm, hp', Nat.one_ne_zero, ↓reduceIte, Form.eval, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, Int.cast_neg, one_mul, neg_mul, add_zero,
      haug, maskSet_or, hpow, Finset.singleton_union]
    simp only [Finset.insert_union]
    change H (insert P (X ∪ C)) + (H (Z ∪ C) + (-H (insert P C) + -H (X ∪ Z ∪ C))) = 0
    linarith
  · simp only [akForm, hp', show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      ↓reduceIte, Form.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.cast_one, Int.cast_neg, one_mul, neg_mul, add_zero,
      haug, maskSet_or, hpow, Finset.singleton_union]
    simp only [Finset.insert_union]
    change H (insert P (Y ∪ C)) + (H (Z ∪ C) + (-H (insert P C) + -H (Y ∪ Z ∪ C))) = 0
    linarith
  · simp only [akForm, hp', show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, Form.eval, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Int.cast_one, Int.cast_neg, one_mul, neg_mul, add_zero,
      haug, maskSet_or, hpow, Finset.singleton_union]
    simp only [Finset.insert_union]
    change H (insert P ((X ∪ Y) ∪ C)) + (H (Z ∪ C) + (-H (insert P C) + -H ((X ∪ Y) ∪ Z ∪ C))) = 0
    linarith

end Sharing.Nine
