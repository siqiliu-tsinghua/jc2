module

public import J2.Cluster.Choices

/-! # The surviving cubic split at order twenty-one -/

@[expose] public section
noncomputable section
namespace J2.TwentyOne
open Cluster

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem choices : live 2 3 18 2 21 0 1 21 = [⟨2,3,12,4,0,[5,2]⟩] := by
  decide +kernel

end J2.TwentyOne
