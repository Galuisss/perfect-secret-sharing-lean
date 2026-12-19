import Sharing.Nine.PrimalClosure
import Sharing.Nine.PrimalSample

namespace Sharing.Nine

/-- The algebraic evaluation data for the primal nine-participant rank. -/
theorem primal_data : PrimalData :=
  ⟨primalClosure, primal_rankClosure, primal_samples primalClosure (fun _ _ => mem_primalClosure)⟩

end Sharing.Nine
