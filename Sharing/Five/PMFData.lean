import Sharing.Five.ProbabilityTable
import Sharing.Five.PartialWitness

open Sharing CsirmazAudit
namespace Sharing.Five

namespace D1

def table : ProbabilityTable 8 := ⟨![2, 2, 1, 1, 2, 2, 1, 1], ![![0, 1, 0, 1, 1, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 1, 0, 1], ![1, 0, 0, 1, 1, 1], ![1, 1, 0, 0, 0, 1], ![1, 1, 0, 1, 0, 0], ![1, 1, 0, 0, 1, 0]]⟩

def summary : Summary := rawSummaryWith table.low table.high (logLow 2) (logHigh 2)

theorem certified : summary.Certified := by
  have hp : ∀ r, 0 < table.counts r := by decide
  have ht := table.total_pos (by decide) hp
  exact rawSummaryWith_certified table.low table.high _ _ (Real.log 2) (table.observations ht).profile
    (entropyApproximable_profile _) (by decide +kernel) (log_interval 2).1 (log_interval 2).2 (table.profile_interval ht hp)

end D1

namespace D2

def table : ProbabilityTable 5 := ⟨![75, 25, 80, 12, 8], ![![0, 1, 1, 1, 1, 0], ![0, 1, 1, 0, 1, 1], ![1, 1, 0, 0, 1, 1], ![1, 1, 2, 0, 1, 1], ![1, 1, 1, 0, 0, 0]]⟩

def summary : Summary := rawSummaryWith table.low table.high (logLow 2) (logHigh 2)

theorem certified : summary.Certified := by
  have hp : ∀ r, 0 < table.counts r := by decide
  have ht := table.total_pos (by decide) hp
  exact rawSummaryWith_certified table.low table.high _ _ (Real.log 2) (table.observations ht).profile
    (entropyApproximable_profile _) (by decide +kernel) (log_interval 2).1 (log_interval 2).2 (table.profile_interval ht hp)

end D2

namespace D3

def table : ProbabilityTable 7 := ⟨![295, 1344, 279, 1164, 1296, 2830, 2792], ![![0, 0, 0, 0, 0, 0], ![1, 0, 0, 1, 1, 0], ![2, 0, 1, 1, 0, 0], ![1, 0, 1, 0, 0, 0], ![1, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 0, 1], ![2, 0, 1, 1, 1, 0]]⟩

def summary : Summary := rawSummaryWith table.low table.high (logLow 2) (logHigh 2)

theorem certified : summary.Certified := by
  have hp : ∀ r, 0 < table.counts r := by decide
  have ht := table.total_pos (by decide) hp
  exact rawSummaryWith_certified table.low table.high _ _ (Real.log 2) (table.observations ht).profile
    (entropyApproximable_profile _) (by decide +kernel) (log_interval 2).1 (log_interval 2).2 (table.profile_interval ht hp)

end D3

namespace D4

def table : ProbabilityTable 6 := ⟨![4154, 559, 560, 1901, 1890, 936], ![![0, 0, 0, 0, 0, 0], ![1, 1, 0, 1, 1, 1], ![2, 2, 0, 1, 1, 1], ![1, 2, 0, 0, 0, 1], ![2, 1, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 1]]⟩

def summary : Summary := rawSummaryWith table.low table.high (logLow 2) (logHigh 2)

theorem certified : summary.Certified := by
  have hp : ∀ r, 0 < table.counts r := by decide
  have ht := table.total_pos (by decide) hp
  exact rawSummaryWith_certified table.low table.high _ _ (Real.log 2) (table.observations ht).profile
    (entropyApproximable_profile _) (by decide +kernel) (log_interval 2).1 (log_interval 2).2 (table.profile_interval ht hp)

end D4

namespace D5

def table : ProbabilityTable 13 := ⟨![76, 224, 73, 83, 26, 105, 54, 11, 14, 16, 8, 307, 3], ![![1, 0, 3, 2, 2, 4], ![2, 0, 3, 4, 0, 2], ![0, 2, 3, 1, 1, 3], ![0, 4, 3, 1, 0, 2], ![2, 4, 3, 4, 2, 4], ![3, 2, 3, 3, 2, 4], ![4, 0, 3, 0, 1, 3], ![2, 4, 3, 3, 2, 3], ![4, 4, 3, 1, 1, 2], ![0, 4, 3, 0, 1, 2], ![3, 4, 3, 2, 2, 3], ![4, 2, 3, 1, 0, 2], ![4, 0, 3, 4, 2, 3]]⟩

def summary : Summary := rawSummaryWith table.low table.high (logLow 2) (logHigh 2)

theorem certified : summary.Certified := by
  have hp : ∀ r, 0 < table.counts r := by decide
  have ht := table.total_pos (by decide) hp
  exact rawSummaryWith_certified table.low table.high _ _ (Real.log 2) (table.observations ht).profile
    (entropyApproximable_profile _) (by decide +kernel) (log_interval 2).1 (log_interval 2).2 (table.profile_interval ht hp)

end D5

namespace D6

def table : ProbabilityTable 8 := ⟨![100, 100, 218, 218, 145, 37, 37, 145], ![![0, 1, 0, 1, 1, 0], ![1, 1, 0, 1, 0, 1], ![0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 1, 1], ![0, 0, 0, 1, 0, 1], ![1, 1, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 1], ![1, 0, 0, 1, 1, 0]]⟩

def summary : Summary := rawSummaryWith table.low table.high (logLow 2) (logHigh 2)

theorem certified : summary.Certified := by
  have hp : ∀ r, 0 < table.counts r := by decide
  have ht := table.total_pos (by decide) hp
  exact rawSummaryWith_certified table.low table.high _ _ (Real.log 2) (table.observations ht).profile
    (entropyApproximable_profile _) (by decide +kernel) (log_interval 2).1 (log_interval 2).2 (table.profile_interval ht hp)

end D6

namespace D7

def table : ProbabilityTable 4 := ⟨![56, 37, 6, 1], ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![1, 1, 0, 0, 1, 1], ![1, 0, 0, 1, 1, 0]]⟩

def summary : Summary := rawSummaryWith table.low table.high (logLow 2) (logHigh 2)

theorem certified : summary.Certified := by
  have hp : ∀ r, 0 < table.counts r := by decide
  have ht := table.total_pos (by decide) hp
  exact rawSummaryWith_certified table.low table.high _ _ (Real.log 2) (table.observations ht).profile
    (entropyApproximable_profile _) (by decide +kernel) (log_interval 2).1 (log_interval 2).2 (table.profile_interval ht hp)

end D7

namespace D8

def table : ProbabilityTable 5 := ⟨![84, 12, 2, 1, 1], ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 1], ![0, 1, 0, 0, 0, 1], ![1, 1, 0, 1, 0, 1], ![1, 1, 0, 0, 1, 0]]⟩

def summary : Summary := rawSummaryWith table.low table.high (logLow 2) (logHigh 2)

theorem certified : summary.Certified := by
  have hp : ∀ r, 0 < table.counts r := by decide
  have ht := table.total_pos (by decide) hp
  exact rawSummaryWith_certified table.low table.high _ _ (Real.log 2) (table.observations ht).profile
    (entropyApproximable_profile _) (by decide +kernel) (log_interval 2).1 (log_interval 2).2 (table.profile_interval ht hp)

end D8

namespace D9

def table : ProbabilityTable 11 := ⟨![295, 2003, 1458, 238, 1859, 254, 1535, 19, 164, 838, 1337], ![![1, 3, 0, 1, 3, 2], ![2, 3, 0, 2, 3, 2], ![3, 3, 0, 4, 1, 1], ![1, 3, 0, 1, 0, 1], ![3, 3, 0, 4, 3, 2], ![3, 3, 3, 1, 0, 1], ![2, 3, 3, 4, 1, 1], ![1, 3, 0, 1, 3, 1], ![3, 3, 0, 1, 3, 1], ![2, 3, 0, 4, 3, 1], ![0, 3, 3, 2, 3, 1]]⟩

def summary : Summary := rawSummaryWith table.low table.high (logLow 2) (logHigh 2)

theorem certified : summary.Certified := by
  have hp : ∀ r, 0 < table.counts r := by decide
  have ht := table.total_pos (by decide) hp
  exact rawSummaryWith_certified table.low table.high _ _ (Real.log 2) (table.observations ht).profile
    (entropyApproximable_profile _) (by decide +kernel) (log_interval 2).1 (log_interval 2).2 (table.profile_interval ht hp)

end D9

namespace D10

def table : ProbabilityTable 11 := ⟨![295, 2003, 1458, 238, 1859, 254, 1535, 19, 164, 838, 1337], ![![1, 3, 1, 0, 2, 3], ![2, 3, 2, 0, 2, 3], ![3, 3, 4, 0, 1, 1], ![1, 3, 1, 0, 1, 0], ![3, 3, 4, 0, 2, 3], ![3, 3, 1, 3, 1, 0], ![2, 3, 4, 3, 1, 1], ![1, 3, 1, 0, 1, 3], ![3, 3, 1, 0, 1, 3], ![2, 3, 4, 0, 1, 3], ![0, 3, 2, 3, 1, 3]]⟩

def summary : Summary := rawSummaryWith table.low table.high (logLow 2) (logHigh 2)

theorem certified : summary.Certified := by
  have hp : ∀ r, 0 < table.counts r := by decide
  have ht := table.total_pos (by decide) hp
  exact rawSummaryWith_certified table.low table.high _ _ (Real.log 2) (table.observations ht).profile
    (entropyApproximable_profile _) (by decide +kernel) (log_interval 2).1 (log_interval 2).2 (table.profile_interval ht hp)

end D10

end Sharing.Five
