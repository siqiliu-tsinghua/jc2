module

public import J2.Degree170
public import J2.Eightfold.Branch
import J2.Sieve.CornerCheck
import J2.Sieve.Endpoints

/-! # The Jacobian conjecture through degree 174 -/

@[expose] public section
namespace J2
open Sieve

set_option Elab.async false in
set_option maxHeartbeats 1800000 in
private theorem corners174 : cornerCases 171 174 = [
    ⟨57,⟨2,3,⟨24,9,3,1,3,2,8⟩⟩⟩,
    ⟨57,⟨2,3,⟨33,12,3,1,3,2,8⟩⟩⟩,
    ⟨57,⟨2,3,⟨42,15,3,1,3,2,8⟩⟩⟩] := by
  verify_corners

theorem Sieve.to174 : closedTracks 171 174 =
    [track 2 3 42 15 42 15 3 1 3 2 8 ⟨42,3,[]⟩ [42]] := by
  rw [Endpoints.closedTracks_eq,corners174]
  decide +kernel

theorem MinBad.one_hundred_seventy_five_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 175 ≤ Q.totalDegree := by
  apply h.skip (lo := 171) (hi := 174) h.one_hundred_seventy_one_le
  intro t ht
  rw [to174,List.mem_singleton] at ht
  subst t
  intro P Q H z g
  exact Eightfold.exclude171 g.toBranch

theorem jc2_le_174 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 174 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 175 ≤ 174 by decide) (h.one_hundred_seventy_five_le.trans hd)

end J2
