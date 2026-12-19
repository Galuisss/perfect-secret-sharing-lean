import Sharing.Small.Catalogue
import Sharing.GapFormula

/-! Enumerate antichains and relabel their generators. -/
namespace Sharing.Small
open Finset

def enumerate : List (Finset P4) → List Family
  | [] => [∅]
  | a :: rest =>
    let xs := enumerate rest
    xs ++ (xs.filter (fun M ↦ decide (∀ b ∈ M, ¬ a ⊆ b))).map (insert a)

theorem enumerate_complete (M : Family) (l : List (Finset P4))
    (all : ∀ a ∈ M, a ∈ l) (anti : ∀ a ∈ M, ∀ b ∈ M, a ⊆ b → a = b) :
    M ∈ enumerate l := by
  induction l generalizing M with
  | nil =>
    have he : M = ∅ := by ext a; simp; exact fun ma ↦ by simpa using all a ma
    simp [enumerate,he]
  | cons a l ih =>
    rw [enumerate,List.mem_append]
    by_cases ha : a ∈ M
    · right
      have sub := erase_subset a M
      have h := ih (M.erase a)
        (fun b hb ↦ (List.mem_cons.mp (all b (sub hb))).resolve_left (mem_erase.mp hb).1)
        (fun b hb c hc ↦ anti b (sub hb) c (sub hc))
      refine List.mem_map.mpr ⟨M.erase a,List.mem_filter.mpr ⟨h,?_⟩,insert_erase ha⟩
      exact decide_eq_true fun b hb le ↦ (mem_erase.mp hb).1 (anti a ha b (sub hb) le).symm
    · left
      exact ih M (fun b hb ↦ (List.mem_cons.mp (all b hb)).resolve_left
        (fun e ↦ ha (e ▸ hb))) anti

def pool : List (Finset P4) :=
  [{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},
    {0,2,3},{1,2,3},{0,1,2,3}]

def Candidate (M : Family) (ip : Fin 28 × (P4 → P4)) : Prop :=
  (∀ a b, ip.2 a = ip.2 b → a = b) ∧ M.image (fun S ↦ S.image ip.2) = basis ip.1

instance (M : Family) (ip : Fin 28 × (P4 → P4)) : Decidable (Candidate M ip) := by
  unfold Candidate; infer_instance

def covers : List Family → List (Fin 28 × (P4 → P4)) → Bool
  | [], [] => true
  | M::ms, ip::ps => decide (Candidate M ip) && covers ms ps
  | _, _ => false

theorem covers_sound (l : List Family) (p : List (Fin 28 × (P4 → P4))) (hc : covers l p = true)
    (M : Family) (hm : M ∈ l) : ∃ ip, Candidate M ip := by
  induction l generalizing p with
  | nil => simp at hm
  | cons S l ih =>
    cases p with
    | nil => simp [covers] at hc
    | cons ip p =>
      simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at hc
      rcases List.mem_cons.mp hm with rfl | h
      · exact ⟨ip,hc.1⟩
      · exact ih _ hc.2 h

def catalogue := (enumerate pool).filter fun M ↦ decide M.Nonempty

theorem classify_of_cover (l : List (Fin 28 × (P4 → P4))) (hc : covers catalogue l = true)
    {auth : Finset P4 → Prop} (ha : Access auth) :
    ∃ (i : Fin 28) (p : P4 ≃ P4), ∀ S, auth S ↔ pattern i (S.image p) := by
  classical
  let M := univ.filter (fun A : Finset P4 ↦ auth A ∧ ∀ B, B ⊆ A → auth B → B = A)
  have mem (A : Finset P4) : A ∈ M ↔ auth A ∧ ∀ B, B ⊆ A → auth B → B = A := by simp [M]
  have hpool : ∀ A : Finset P4, A ≠ ∅ → A ∈ pool := by decide
  have he := enumerate_complete M pool
    (fun A hA ↦ hpool A fun e ↦ ha.empty (e ▸ (mem A |>.mp hA).1))
    (fun A hA B hB h ↦ ((mem B).mp hB).2 A h ((mem A).mp hA).1)
  obtain ⟨A,_⟩ := minQ_inside _ ha.full
  have hn : M.Nonempty := ⟨A.val,(mem A.val).mpr A.property⟩
  obtain ⟨⟨i,p⟩,inj,eq⟩ := covers_sound _ _ hc M
    (List.mem_filter.mpr ⟨he, by simpa using hn⟩)
  have hi : Function.Injective p := fun _ _ ↦ inj _ _
  let e := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi)
  refine ⟨i,e,fun S ↦ ?_⟩
  change auth S ↔ ∃ B ∈ basis i, B ⊆ S.image p
  change M.image (fun S ↦ S.image p) = basis i at eq
  rw [← eq]
  constructor
  · intro h
    obtain ⟨B,hB⟩ := minQ_inside _ h
    exact ⟨_,mem_image_of_mem _ ((mem B.val).mpr B.property),image_mono p hB⟩
  · rintro ⟨_,hb,sub⟩
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hb
    exact ha.mono ((image_subset_image_iff hi).mp sub) ((mem B).mp hB).1

end Sharing.Small
