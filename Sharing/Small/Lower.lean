import Sharing.Small.Catalogue

/-! The four nonideal classes have a pair of shares of total normalized
entropy at least three. -/
open CsirmazAudit Finset
namespace Sharing.Small
noncomputable section

variable {h : Profile P4} {i : Fin 28}

def H (h : Profile P4) (S : Finset P4) := h (S.image some)

private theorem sub (s : Slice (pattern i) h) (A B : Finset P4) :
    H h (A ∪ B) + H h (A ∩ B) ≤ H h A + H h B := by
  unfold H
  rw [image_union,image_inter _ _ (Option.some_injective _)]
  exact cone_submod s.cone _ _

private theorem grow (s : Slice (pattern i) h) (A B : Finset P4)
    (inc : A ⊆ B) (no : ¬pattern i A) (yes : pattern i B) : H h A + 1 ≤ H h B := by
  have u := cone_mono s.cone (insert_subset_insert none (image_mono some inc))
  have x := s.forbidden A no
  have y := s.qualified B yes
  unfold H
  unfold cond at x y
  linarith

private theorem strong (s : Slice (pattern i) h) (A B : Finset P4)
    (a : pattern i A) (b : pattern i B) (no : ¬pattern i (A ∩ B)) :
    H h (A ∪ B) + H h (A ∩ B) + 1 ≤ H h A + H h B := by
  have u := cone_submod s.cone (insert none (A.image some)) (insert none (B.image some))
  have eq₁ : insert none (A.image some) ∪ insert none (B.image some) =
      insert none ((A ∪ B).image some) := by ext j; cases j <;> simp
  have eq₂ : insert none (A.image some) ∩ insert none (B.image some) =
      insert none ((A ∩ B).image some) := by ext j; cases j <;> simp
  rw [eq₁,eq₂] at u
  have ma := cone_mono s.cone (subset_insert none ((A ∪ B).image some))
  have x := s.qualified A a
  have y := s.qualified B b
  have z := s.forbidden (A ∩ B) no
  unfold cond at x y z
  unfold H
  linarith

private theorem pair_bound (_s : Slice (pattern i) h)
    (bound : 3 ≤ H h {0} + H h {1}) : 3/2 ≤ cost h := by
  simp only [H,image_singleton] at bound
  linarith [le_cost h 0,le_cost h 1]

private theorem case12 (s : Slice (pattern 12) h) : 3 / 2 ≤ cost h := by
  apply pair_bound s
  have h0 := sub s {0} {1}
  rw [show ({0} : Finset P4) ∪ {1} = {0, 1} by decide, show ({0} : Finset P4) ∩ {1} = ∅ by decide] at h0
  have h1 := sub s {0} {3}
  rw [show ({0} : Finset P4) ∪ {3} = {0, 3} by decide, show ({0} : Finset P4) ∩ {3} = ∅ by decide] at h1
  have h2 := strong s {0, 1} {0, 3} (by decide) (by decide) (by decide)
  rw [show ({0, 1} : Finset P4) ∪ {0, 3} = {0, 1, 3} by decide, show ({0, 1} : Finset P4) ∩ {0, 3} = {0} by decide] at h2
  have h3 := grow s {1, 3} {0, 1, 3} (by decide) (by decide) (by decide)
  have h4 := sub s {1, 3} {2, 3}
  rw [show ({1, 3} : Finset P4) ∪ {2, 3} = {1, 2, 3} by decide, show ({1, 3} : Finset P4) ∩ {2, 3} = {3} by decide] at h4
  have h5 := grow s {2, 3} {1, 2, 3} (by decide) (by decide) (by decide)
  have emp : H h ∅ = 0 := by simp [H,cone_empty s.cone]
  linarith

private theorem case16 (s : Slice (pattern 16) h) : 3 / 2 ≤ cost h := by
  apply pair_bound s
  have h0 := sub s {0} {1}
  rw [show ({0} : Finset P4) ∪ {1} = {0, 1} by decide, show ({0} : Finset P4) ∩ {1} = ∅ by decide] at h0
  have h1 := sub s {0} {3}
  rw [show ({0} : Finset P4) ∪ {3} = {0, 3} by decide, show ({0} : Finset P4) ∩ {3} = ∅ by decide] at h1
  have h2 := strong s {0, 1} {0, 3} (by decide) (by decide) (by decide)
  rw [show ({0, 1} : Finset P4) ∪ {0, 3} = {0, 1, 3} by decide, show ({0, 1} : Finset P4) ∩ {0, 3} = {0} by decide] at h2
  have h3 := sub s {1, 3} {2, 3}
  rw [show ({1, 3} : Finset P4) ∪ {2, 3} = {1, 2, 3} by decide, show ({1, 3} : Finset P4) ∩ {2, 3} = {3} by decide] at h3
  have h4 := strong s {0, 1, 3} {1, 2, 3} (by decide) (by decide) (by decide)
  rw [show ({0, 1, 3} : Finset P4) ∪ {1, 2, 3} = {0, 1, 2, 3} by decide, show ({0, 1, 3} : Finset P4) ∩ {1, 2, 3} = {1, 3} by decide] at h4
  have h5 := grow s {2, 3} {0, 1, 2, 3} (by decide) (by decide) (by decide)
  have emp : H h ∅ = 0 := by simp [H,cone_empty s.cone]
  linarith

private theorem case17 (s : Slice (pattern 17) h) : 3 / 2 ≤ cost h := by
  apply pair_bound s
  have h0 := sub s {0} {1}
  rw [show ({0} : Finset P4) ∪ {1} = {0, 1} by decide, show ({0} : Finset P4) ∩ {1} = ∅ by decide] at h0
  have h1 := sub s {1} {3}
  rw [show ({1} : Finset P4) ∪ {3} = {1, 3} by decide, show ({1} : Finset P4) ∩ {3} = ∅ by decide] at h1
  have h2 := strong s {0, 1} {1, 3} (by decide) (by decide) (by decide)
  rw [show ({0, 1} : Finset P4) ∪ {1, 3} = {0, 1, 3} by decide, show ({0, 1} : Finset P4) ∩ {1, 3} = {1} by decide] at h2
  have h3 := grow s {0, 3} {0, 1, 3} (by decide) (by decide) (by decide)
  have h4 := sub s {0, 3} {2, 3}
  rw [show ({0, 3} : Finset P4) ∪ {2, 3} = {0, 2, 3} by decide, show ({0, 3} : Finset P4) ∩ {2, 3} = {3} by decide] at h4
  have h5 := grow s {2, 3} {0, 2, 3} (by decide) (by decide) (by decide)
  have emp : H h ∅ = 0 := by simp [H,cone_empty s.cone]
  linarith

private theorem case19 (s : Slice (pattern 19) h) : 3 / 2 ≤ cost h := by
  apply pair_bound s
  have h0 := sub s {0} {1}
  rw [show ({0} : Finset P4) ∪ {1} = {0, 1} by decide, show ({0} : Finset P4) ∩ {1} = ∅ by decide] at h0
  have h1 := sub s {0} {2}
  rw [show ({0} : Finset P4) ∪ {2} = {0, 2} by decide, show ({0} : Finset P4) ∩ {2} = ∅ by decide] at h1
  have h2 := strong s {0, 1} {0, 2} (by decide) (by decide) (by decide)
  rw [show ({0, 1} : Finset P4) ∪ {0, 2} = {0, 1, 2} by decide, show ({0, 1} : Finset P4) ∩ {0, 2} = {0} by decide] at h2
  have h3 := grow s {1, 2} {0, 1, 2} (by decide) (by decide) (by decide)
  have h4 := sub s {1, 2} {2, 3}
  rw [show ({1, 2} : Finset P4) ∪ {2, 3} = {1, 2, 3} by decide, show ({1, 2} : Finset P4) ∩ {2, 3} = {2} by decide] at h4
  have h5 := grow s {2, 3} {1, 2, 3} (by decide) (by decide) (by decide)
  have emp : H h ∅ = 0 := by simp [H,cone_empty s.cone]
  linarith

theorem price_lower (ha : Access (pattern i)) (s : Slice (pattern i) h) : price i ≤ cost h := by
  unfold price
  split
  next hi =>
    simp [hard] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact case12 s
    · exact case16 s
    · exact case17 s
    · exact case19 s
  exact pivot ha s
end
end Sharing.Small
