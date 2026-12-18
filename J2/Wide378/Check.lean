module

public import J2.Cluster.Choices

/-! # The forced cubic and quadratic splittings above the degree-36 column -/

@[expose] public section
noncomputable section
namespace J2.Wide378
open Polynomial
open scoped Classical

open Cluster

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 4096 in
theorem choices24 : live 2 3 18 2 24 0 1 24 = [⟨2,3,6,4,0,[8]⟩] := by
  decide +kernel

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 4096 in
theorem choices30 : live 2 3 18 2 30 0 1 30 = [⟨1,2,6,3,0,[11,1,1,1,1]⟩] := by
  decide +kernel

end J2.Wide378
