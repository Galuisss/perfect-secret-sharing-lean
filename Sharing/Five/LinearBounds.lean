import Sharing.Five.Linear30
import Sharing.Five.LinearExtra
import Sharing.Five.PartialWitness

open Sharing
namespace Sharing.Five

namespace L1

def summary : Summary := linearSummary sets ![1, 0, 0, 0, 0]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L1

namespace L2

def summary : Summary := linearSummary sets ![1, 0, 1, 1, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L2

namespace L3

def summary : Summary := linearSummary sets ![0, 1, 0, 0, 0]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L3

namespace L4

def summary : Summary := linearSummary sets ![0, 0, 1, 0, 0]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L4

namespace L5

def summary : Summary := linearSummary sets ![0, 0, 0, 1, 0]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L5

namespace L6

def summary : Summary := linearSummary sets ![1, 0, 0, 0, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L6

namespace L7

def summary : Summary := linearSummary sets ![0, 1, 1, 0, 0]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L7

namespace L8

def summary : Summary := linearSummary sets ![0, 1, 0, 1, 0]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L8

namespace L9

def summary : Summary := linearSummary sets ![0, 0, 1, 1, 0]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L9

namespace L10

def summary : Summary := linearSummary sets ![1, 1, 0, 0, 0]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L10

namespace L11

def summary : Summary := linearSummary sets ![1, 1, 1, 1, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L11

namespace L12

def summary : Summary := linearSummary sets ![0, 1, 0, 0, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L12

namespace L13

def summary : Summary := linearSummary sets ![1, 1, 1, 1, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L13

namespace L14

def summary : Summary := linearSummary sets ![0, 0, 1, 1, 0]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L14

namespace L15

def summary : Summary := linearSummary sets ![1, 1, 1, 1, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L15

namespace L16

def summary : Summary := linearSummary sets ![1, 1, 0, 1, 0]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L16

namespace L17

def summary : Summary := linearSummary sets ![0, 1, 1, 1, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L17

namespace L18

def summary : Summary := linearSummary sets ![1, 0, 1, 0, 0]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L18

namespace L19

def summary : Summary := linearSummary sets ![0, 1, 1, 0, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L19

namespace L20

def summary : Summary := linearSummary sets ![1, 0, 1, 0, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L20

namespace L21

def summary : Summary := linearSummary sets ![1, 0, 1, 1, 0]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L21

namespace L22

def summary : Summary := linearSummary sets ![1, 0, 0, 1, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L22

namespace L23

def summary : Summary := linearSummary sets ![0, 1, 1, 1, 0]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L23

namespace L24

def summary : Summary := linearSummary sets ![1, 1, 1, 1, 0]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L24

namespace L25

def summary : Summary := linearSummary sets ![0, 1, 1, 0, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L25

namespace L26

def summary : Summary := linearSummary sets ![0, 1, 0, 1, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L26

namespace L27

def summary : Summary := linearSummary sets ![0, 0, 1, 1, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L27

namespace L28

def summary : Summary := linearSummary sets ![0, 1, 1, 1, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L28

namespace L29

def summary : Summary := linearSummary sets ![1, 1, 1, 1, 0]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L29

namespace L30

def summary : Summary := linearSummary sets ![1, 0, 0, 1, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L30

namespace L31

def summary : Summary := linearSummary sets ![1, 1, 1, 1, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L31

namespace L32

def summary : Summary := linearSummary sets ![1, 1, 1, 1, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L32

namespace L33

def summary : Summary := linearSummary sets ![1, 1, 1, 1, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L33

namespace L34

def summary : Summary := linearSummary sets ![1, 1, 1, 1, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L34

namespace L35

def summary : Summary := linearSummary sets ![1, 1, 1, 1, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L35

namespace L36

def summary : Summary := linearSummary sets ![1, 1, 1, 1, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L36

namespace L37

def summary : Summary := linearSummary sets ![1, 2, 1, 1, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L37

namespace L38

def summary : Summary := linearSummary sets ![1, 1, 0, 2, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L38

namespace L39

def summary : Summary := linearSummary sets ![1, 2, 0, 1, 2]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L39

namespace L40

def summary : Summary := linearSummary sets ![1, 2, 3, 1, 2]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L40

namespace L41

def summary : Summary := linearSummary sets ![1, 1, 1, 2, 2]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L41

namespace L42

def summary : Summary := linearSummary sets ![1, 2, 2, 2, 2]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L42

namespace L43

def summary : Summary := linearSummary sets ![2, 1, 1, 1, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L43

namespace L44

def summary : Summary := linearSummary sets ![1, 2, 2, 2, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L44

namespace L45

def summary : Summary := linearSummary sets ![1, 2, 1, 2, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L45

namespace L46

def summary : Summary := linearSummary sets ![2, 1, 2, 1, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L46

namespace L47

def summary : Summary := linearSummary sets ![1, 1, 2, 2, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L47

namespace L48

def summary : Summary := linearSummary sets ![1, 2, 2, 2, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L48

namespace L49

def summary : Summary := linearSummary sets ![2, 1, 1, 1, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L49

namespace L50

def summary : Summary := linearSummary sets ![1, 2, 2, 2, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L50

namespace L51

def summary : Summary := linearSummary sets ![2, 1, 2, 1, 2]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L51

namespace L52

def summary : Summary := linearSummary sets ![1, 2, 1, 1, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L52

namespace L53

def summary : Summary := linearSummary sets ![1, 2, 2, 1, 1]

theorem certified : summary.Certified := by
  apply linearSummary_certified
  obtain ⟨h,hg,hs,hc,hu⟩ := witness
  refine ⟨h,hg,hs,hc,fun p ↦ ?_⟩
  fin_cases p <;> first | exact hu 0 | exact hu 1 | exact hu 2 | exact hu 3 | exact hu 4

end L53

end Sharing.Five
