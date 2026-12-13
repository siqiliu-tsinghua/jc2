module

public import J2.Path.Sieve

/-! # Passing from the closed list back to the equations on a prescribed route -/

@[expose] public section
namespace J2
open Sieve

variable {K : Type*} [Field K] {P Q : Plane K} {r s g : ℕ} {w x y : Vertex}
  {m : List ℕ} {l : List (Vertex × List ℕ)}

theorem RouteProof.head (h : RouteProof P Q r s g w y ((x,m)::l)) :
    Transition P Q r s g w x m := by
  cases h with
  | cons side _ => exact side

theorem Transition.realize (h : Transition P Q r s g w x m) :
    ∃ (F : Plane K) (len : ℕ), PositiveSide P Q F r s g x.M x.B w.M w.B x.u x.v len
      (x.u*x.B - x.v*x.M) (x.u-x.v) := by
  cases h with
  | @step _ _ _ _ _ M B u v _ D c _ _ _ side =>
    have he : u*B-v*M = D := by
      have := side.weight
      rw [← Nat.cast_mul,← Nat.cast_mul] at this
      omega
    dsimp
    rw [he,← side.source]
    exact ⟨_,_,side⟩

/-- Excluding a track can use its intermediate sides, the reverse edge and its
horizontal normalization. The list of horizontal orders is only a filter. -/
def Sieve.Track.excluded (t : Track) (K : Type*) [Field K] : Prop :=
  let w := t.candidate.shape
  let a := w.edge
  ∀ {P Q H : Plane K} {z : K}, Routed P Q H z w.r w.s (t.candidate.g-t.height) t.height
    a.M a.B a.u a.v a.D a.c a.k t.route → False

theorem MinBad.skip [CharZero K] [IsAlgClosed K] {lo hi : ℕ} (h : MinBad P Q)
    (hl : lo ≤ Q.totalDegree) (he : ∀ t ∈ closedTracks lo hi, t.excluded K) :
    hi+1 ≤ Q.totalDegree := by
  by_contra! hn
  obtain ⟨_,_,_,_,_,_,A,b,_,_,_,_,_,_,_,_,_,hr,hm,_⟩ := h.routed hl (Nat.le_of_lt_succ hn)
  apply he _ hm
  simpa only [track,Nat.add_sub_cancel] using hr

end J2
