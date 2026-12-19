module

public import J2.ThreeEightyFour.FiveTwelve
public import J2.ThreeEightyFour.TwelveResolve
import J2.ThreeEightyFour.TwelveConstant31
import J2.ThreeEightyFour.TwelveLinear31
import J2.Path.SingleOrbit

/-! # Both common indices at the twelvefold point of the sixteenth column -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z J : K} {f : K[X]}

namespace Twelve

theorem Column.exclude (h : Column P Q f J) (ha : Attached P Q) : False := by
  obtain ⟨O,hO,A,L,M,B,R,c,v,g,r⟩ := h.reduce31 ha
  have hs : System31 A L := ⟨⟨M,c,g⟩,⟨B,R,v,r⟩⟩
  obtain ⟨a,b,d,w,he|he|he⟩ := hs.trichotomy
  · exact Constant31.exclude he
  · exact Linear31.exclude he
  · exact Project.exclude he

end Twelve

theorem track30 (g : Routed P Q H z 2 3 112 16 112 16 8 1 16 7 12 ⟨112,16,[]⟩) : False := by
  have h := g.toBranch
  obtain ⟨hz,_⟩ := h.single_orbit (l := 4) (by decide) (by decide +kernel)
  obtain ⟨i,hi,U,V,J,hv,hp,hq,h₀⟩ := Sixteenths.reduce_choices h hz (by decide +kernel)
  rw [show candidates 2 2 3 16 7 [2,12] = [56,72] by decide +kernel] at hi
  rw [List.mem_cons,List.mem_singleton] at hi
  rcases hi with rfl|rfl
  · obtain ⟨_,_,_,_,hc,ha⟩ := Twelve.integral hv hp hq hz h₀
    exact hc.exclude ha
  · exact Twelve.five hv hp hq hz h₀

end J2.ThreeEightyFour
