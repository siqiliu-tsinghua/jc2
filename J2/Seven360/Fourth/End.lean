module

public import J2.Seven360.Fourth.Joining

/-! # The twentyfold branch below the fourfold side -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

theorem track90 (g : Fourth.Route P Q H z) : False := by
  obtain ⟨P,Q,U,V,A,f,M,J,α,β,v,w,t,s,r,hvw,h⟩ := Fourth.paired g
  obtain ⟨B,hB,hd,hp⟩ := t.depress ((v+w)/2)
  obtain ⟨F,N,hn⟩ := Double.move_sites h B
  have hh : w-B.eval 0 = -(v-B.eval 0) := by rw [hB];ring
  have hz : v-B.eval 0 ≠ -(v-B.eval 0) := by rw [← hh];exact fun e => hvw (sub_left_inj.mp e)
  rw [hh] at hn
  have hx : (X*B).eval 0 = 0 := by simp
  exact Fourth.conclusion (t.move hx hd) hp (s.move (X*B) hx) (r.move B) hz hn

end J2.Seven360
