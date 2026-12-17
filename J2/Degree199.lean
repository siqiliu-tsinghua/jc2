module

public import J2.Degree195
public import J2.OneNinetySix.Layers
public import J2.Path.Later
import J2.Sieve.CornerCheck
import J2.Sieve.Endpoints

/-! # The Jacobian conjecture through degree 199 -/

@[expose] public section
namespace J2
open Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem OneNinetySix.exclude (h : Branch P Q H z 28 4 7 21 7 7 2 7 5 3) : False := by
  obtain ⟨U,V,a,t,b,c,d,J,g⟩ := input h
  obtain ⟨_,_,_,_,_,_,_,_,ha⟩ := g.actual
  obtain ⟨A,_,_,_,_,_,_,_,_,hA,hE,hp⟩ := ha.point
  obtain ⟨_,_,_,_,_,_,_,red⟩ := hp.normalize hE
  exact red.contradiction

set_option Elab.async false in
set_option maxHeartbeats 1800000 in
private theorem corners199 : cornerCases 196 199 = [
    ⟨28,⟨4,7,⟨21,7,7,2,7,5,2⟩⟩⟩,
    ⟨28,⟨4,7,⟨21,7,7,2,7,5,3⟩⟩⟩,
    ⟨66,⟨2,3,⟨24,9,3,1,3,2,8⟩⟩⟩,
    ⟨66,⟨2,3,⟨33,12,3,1,3,2,8⟩⟩⟩] := by
  verify_corners

theorem Sieve.to199 : remaining 196 199 = [
    track 4 7 21 7 21 7 7 2 7 5 3 ⟨21,7,[]⟩ [21]] := by
  unfold remaining
  rw [Endpoints.closedTracks_eq,corners199]
  decide +kernel

theorem MinBad.two_hundred_le (h : MinBad P Q) : 200 ≤ Q.totalDegree := by
  apply h.skip (lo := 196) (hi := 199) h.one_hundred_ninety_six_le
  apply remaining_complete
  intro t ht
  rw [to199,List.mem_singleton] at ht
  subst t
  intro P Q H z g
  exact OneNinetySix.exclude g.toBranch

theorem jc2_le_199 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 199 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 200 ≤ 199 by decide) (h.two_hundred_le.trans hd)

end J2
