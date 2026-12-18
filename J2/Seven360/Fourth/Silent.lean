module

public import J2.Seven360.Fourth.Weight

/-! # Upper bounds on the selected global moments -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Fourth

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}

variable {α β u v c e : K}


theorem Tangent.silent (h : Tangent P z u) (hs : Source P Q 48 360 (-2))
    (ht : x K^(2*k) ∣ zoom 2 1 (subst (x K) (shiftY 1 u) (center z W)))
    (hv : Value (center z P) (center z (W*Q)) 24 700 i a) (hi : i < 314+2*k)
    (hk : k ≤ 8) : a = 0 := by
  have hv' := hv.shift (by decide) (by decide : 0 < 1) u
  rw [map_mul,map_mul] at hv'
  by_contra hn
  have hh := hv'.terminal_weight hn (by decide) ((hs.centered z).shear 1 u)
    (by decide) (by omega) (by decide : 0 < 2) (by decide) h ht
  omega

theorem Turn.silent (t : Turn P Q z u v) (r : K) (hi : i ≤ 3) (hj : j ≤ i)
    (hl : 2*k+j+i ≤ 16) :
    AtIndex P (test r (u+v) (z*(u-v)) (z^2) j k*Q) 48 400 (25+(2*k+j)+i) 0 := by
  let W := test r (u+v) (z*(u-v)) (z^2) j k
  let G := backQuad r (u+v) (z*(u-v)) (z^2)
  obtain ⟨T,h⟩ := t.table
  have hw : Bound (dir 1 (↑(2:ℕ))) W (↑(j+2*k:ℕ)*↑(2:ℕ)) := test_bound r (u+v) (z*(u-v)) (z^2) j k
  obtain ⟨R,g⟩ := Residue.table h.monic (by decide) (by decide : 0 < 2) h.first
    (n := j+2*k+216) (by rw [Nat.cast_add,add_mul]; exact hw.mul h.second)
  refine ⟨_,R,g.forward 400,?_⟩
  let d := 313+j+2*k-i
  have he : 25+(2*k+j)+i+d+(48-1)*2 = (j+2*k+216)*2 := by unfold d;omega
  rw [← g.reverse_entry he]
  have hg := g.reverse 700
  have hh : invert 2 (j+2*k+216) (W*Q) = y K^j*G^k*invert 2 216 Q := by
    rw [show y K^j*G^k = invert 2 (j+2*k) W from (back_test ..).symm]
    unfold invert
    rw [Nat.cast_add,add_mul,hw.reindex_mul h.second]
  rw [hh] at hg
  have hv : AtIndex (invert 2 48 P) (y K^j*G^k*invert 2 216 Q) 48 700 d
      (entry (invert 2 (j+2*k+216) R) d (48-1)) := ⟨_,_,hg,rfl⟩
  obtain ⟨a,b,ha,hb,hs⟩ := hv.split (by decide : 0 < 24) (by decide : 0 < 24)
    (by unfold d;omega) one_ne_zero t.sep (by rw [map_one,one_mul,t.pair])
  have h₁ : x K^2 ∣ zoom 2 1 (subst (x K) (shiftY 1 u) (center z G)) :=
    tangent_quad r z u v
  have h₂ : x K^2 ∣ zoom 2 1 (subst (x K) (shiftY 1 v) (center (-z) G)) := by
    have hh' := tangent_quad r (-z) v u
    rwa [add_comm v u,show -z*(v-u) = z*(u-v) by ring,neg_sq] at hh'
  have hd : d < 314+2*k := by unfold d;omega
  rw [hs,t.left.silent t.src (tangent_test h₁ j k) ha hd (by omega),
    t.right.silent t.src (tangent_test h₂ j k) hb hd (by omega),add_zero]

omit [IsAlgClosed K] in
theorem Exterior.silent (t : Exterior P Q) (h : Bound (dir 1 1) P 48)
    (hi : 1 ≤ i) (j : ℕ) : AtIndex P (y K^j*Q) 48 400 (25+j+i) 0 := by
  obtain ⟨f,J,hf⟩ := t.pair
  have hq : Level (dir 1 1) Q 72 :=
    hf.source.partner_level h (by decide) (MvPolynomial.mem_support_iff.mpr
      (by rw [← border_coeff,t.monic.border_top];exact one_ne_zero)) (by decide)
  refine above_level (γ := 1) h (n := j+72) ?_ t.monic.border_ne t.monic.border_degree
    (by decide) (by decide) (by omega)
  rw [Level,Nat.cast_add,add_mul]
  exact ((bound_y _ _).pow _).mul hq

end Fourth

end J2.Seven360
