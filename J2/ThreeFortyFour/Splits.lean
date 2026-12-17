module

public import J2.Cluster.Forced
public import J2.Residue.Descend

/-! # The true splits at the two larger centers in degree 342 -/

@[expose] public section
namespace J2.ThreeFortyFour
open Cluster

set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

theorem choices26 : live 2 3 6 2 26 0 1 26 = [⟨1,12,46,23,14,[1]⟩] := by
  decide +kernel

theorem choices24 : live 2 3 6 2 24 0 1 24 = [⟨1,5,6,9,9,[3]⟩] := by
  decide +kernel

end J2.ThreeFortyFour
