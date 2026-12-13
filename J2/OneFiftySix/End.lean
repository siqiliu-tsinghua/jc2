module

public import J2.OneFiftySix.Proof
public import J2.Path.Apply

/-! # The quartic-source track is impossible -/

@[expose] public section
namespace J2
open Sieve

theorem Sieve.to159 : closedTracks 156 159 = [
    track 2 3 39 13 39 13 13 4 13 9 3 ⟨39,13,[]⟩ [39]] := by decide +kernel

namespace OneFiftySix

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H : Plane K} {z : K}

omit [IsAlgClosed K] in
theorem Fixed.impossible (h : Fixed P Q) : False := by
  obtain ⟨_,hs,hn⟩ := h.solution
  exact Proof.impossible K hs hn

theorem exclude_pair (h : Branch P Q H z 52 2 3 39 13 13 4 13 9 3) : False := by
  obtain ⟨_,_,hf,ha,hb⟩ := frame h
  obtain ⟨_,_,hm,hh⟩ := hf.monic ha hb
  obtain ⟨_,_,hx⟩ := hm.fixed hh
  exact hx.impossible

theorem exclude (t : Track) (ht : t ∈ closedTracks 156 159) : t.excluded K := by
  rw [to159,List.mem_singleton] at ht
  subst t
  intro P Q H z h
  exact exclude_pair h.toBranch

end OneFiftySix
end J2
