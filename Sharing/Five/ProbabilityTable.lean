import Sharing.Five.Intervals
import Sharing.Five.LinearWitness

open CsirmazAudit Real Finset
open scoped BigOperators

namespace Sharing.Five
noncomputable section

theorem entropy_by_rows {T U : Type} [Fintype T] [Fintype U] [DecidableEq U]
    (f : T → U) (mass : T → ℝ) :
    entropy (margin f mass) = ∑ r, mass r * (-log (margin f mass (f r))) := by
  classical
  have row (v : U) :
      negMulLog (margin f mass v) = ∑ r, if f r = v then mass r * (-log (margin f mass v)) else 0 := by
    calc
      _ = (∑ r, if f r = v then mass r else 0) * (-log (margin f mass v)) := by
        unfold negMulLog
        change -margin f mass v * log (margin f mass v) = margin f mass v * (-log (margin f mass v))
        ring
      _ = _ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ ↦ by split <;> simp_all
  unfold entropy
  rw [Finset.sum_congr rfl (fun v _ ↦ row v), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_eq_single (f r)]
  · simp
  · intro v _ hv
    simp [hv.symm]
  · simp

def index : Option Players → Fin 6
  | none => 0
  | some i => i.succ

structure ProbabilityTable (n : ℕ) where
  counts : Fin n → ℕ
  cell : Fin n → Fin 6 → Fin 5

namespace ProbabilityTable

variable {n : ℕ} (T : ProbabilityTable n)

def total : ℕ := ∑ r, T.counts r

def same (C : Finset (Option Players)) (r s : Fin n) : Prop :=
  ∀ i ∈ C, T.cell r (index i) = T.cell s (index i)

instance (C : Finset (Option Players)) (r s : Fin n) : Decidable (T.same C r s) :=
  Finset.decidableDforallFinset

def fiber (C : Finset (Option Players)) (r : Fin n) : ℕ :=
  ∑ s, if T.same C s r then T.counts s else 0

def prob (r : Fin n) : ℚ := (T.counts r : ℚ) / T.total

theorem total_pos (hn : 0 < n) (h : ∀ r, 0 < T.counts r) : 0 < T.total :=
  (h ⟨0,hn⟩).trans_le (Finset.single_le_sum (f := T.counts)
    (fun i _ ↦ Nat.zero_le (T.counts i)) (Finset.mem_univ (⟨0,hn⟩ : Fin n)))

theorem fiber_pos (h : ∀ r, 0 < T.counts r) (C : Finset (Option Players)) (r : Fin n) :
    0 < T.fiber C r := by
  unfold fiber
  have eq : T.same C r r := fun _ _ ↦ rfl
  have le := Finset.single_le_sum (f := fun s ↦ if T.same C s r then T.counts s else 0)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
  rw [ite_eq_left eq] at le
  exact (h r).trans_le le

abbrev law (ht : 0 < T.total) : FiniteLaw (Fin n) where
  prob r := (T.counts r : ℝ) / T.total
  nonneg r := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  total := by
    rw [← Finset.sum_div, ← Nat.cast_sum]
    change (T.total : ℝ) / T.total = 1
    exact div_self (Nat.cast_ne_zero.mpr ht.ne')

abbrev observations (ht : 0 < T.total) : ObservationLaw (Option Players) where
  Row := Fin n
  finiteRow := inferInstance
  law := T.law ht
  Alphabet _ := Fin 5
  finiteAlphabet _ := inferInstance
  eqAlphabet _ := inferInstance
  coordinate i r := T.cell r (index i)

theorem margin_fiber (ht : 0 < T.total) (C : Finset (Option Players)) (r : Fin n) :
    margin ((T.observations ht).restrict C) (T.law ht).prob ((T.observations ht).restrict C r) =
      (T.fiber C r : ℝ) / T.total := by
  unfold margin fiber
  rw [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  have eq : (T.observations ht).restrict C s = (T.observations ht).restrict C r ↔ T.same C s r :=
    ⟨fun h i hi ↦ congrFun h ⟨i,hi⟩, fun h ↦ funext fun i ↦ h i.val i.property⟩
  by_cases h : T.same C s r
  · simp [h, eq.mpr h]
  · rw [ite_eq_right (fun z ↦ h (eq.mp z)), ite_eq_right h, Nat.cast_zero, zero_div]

theorem profile_formula (ht : 0 < T.total) (pos : ∀ r, 0 < T.counts r) (C : Finset (Option Players)) :
    (T.observations ht).profile C = Real.log T.total -
      ∑ r, (T.prob r : ℝ) * Real.log (T.fiber C r) := by
  unfold ObservationLaw.profile
  rw [entropy_by_rows]
  have e (r : Fin n) :
      (T.prob r : ℝ) * -Real.log (margin ((T.observations ht).restrict C)
        (T.law ht).prob ((T.observations ht).restrict C r)) =
        (T.prob r : ℝ) * Real.log T.total - (T.prob r : ℝ) * Real.log (T.fiber C r) := by
    rw [T.margin_fiber, Real.log_div (Nat.cast_ne_zero.mpr (T.fiber_pos pos C r).ne')
      (Nat.cast_ne_zero.mpr ht.ne')]
    ring
  have p (r : Fin n) : (T.law ht).prob r = (T.prob r : ℝ) := by simp [prob]
  have total : ∑ r, (T.prob r : ℝ) = 1 := by simpa only [← p] using (T.law ht).total
  calc
    (∑ r, (T.law ht).prob r * -log (margin ((T.observations ht).restrict C)
        (T.law ht).prob ((T.observations ht).restrict C r))) = _ :=
      Finset.sum_congr rfl fun r _ ↦ (congrArg (fun z ↦ z * _) (p r)).trans (e r)
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, total, one_mul]

def low (C : Finset (Option Players)) : ℚ :=
  logLow T.total - ∑ r, T.prob r * logHigh (T.fiber C r)

def high (C : Finset (Option Players)) : ℚ :=
  logHigh T.total - ∑ r, T.prob r * logLow (T.fiber C r)

theorem profile_interval (ht : 0 < T.total) (pos : ∀ r, 0 < T.counts r) (C : Finset (Option Players)) :
    (T.low C : ℝ) ≤ (T.observations ht).profile C ∧
      (T.observations ht).profile C ≤ (T.high C : ℝ) := by
  rw [T.profile_formula ht pos]
  have ppos (r) : 0 ≤ (T.prob r : ℝ) := by unfold prob; positivity
  constructor
  · push_cast [low]
    exact sub_le_sub (log_interval T.total).1 <| Finset.sum_le_sum fun r _ ↦
      mul_le_mul_of_nonneg_left (log_interval _).2 (ppos r)
  · push_cast [high]
    exact sub_le_sub (log_interval T.total).2 <| Finset.sum_le_sum fun r _ ↦
      mul_le_mul_of_nonneg_left (log_interval _).1 (ppos r)

end ProbabilityTable
end
end Sharing.Five
