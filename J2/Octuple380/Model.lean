module

public import J2.Octuple380.Leading

/-! # Three rows with a common source and a central cubic -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Residue Poles
open scoped Classical

open IntegralAxis TwoRoots IntegralThree MvPolynomial
variable {K : Type*} [Field K] {P Q H U V F G T W S : Plane K}
    {f g A B R : Polynomial K} {z a b c d u v w J e : K} {i j m n k l : ℕ}

structure Model (F G : Plane K) (a b J : K) : Prop where
  high : High F
  jn : J ≠ 0
  source : ∃ S, localJac 3 5 F G = C J*line a b^2 + x K^3*S
  f0 : entry F 0 0 = 0
  g0 : entry G 0 0 = 0
  g1 : entry G 0 1 = 0

theorem skip (h : Bound side P n) (a b : K) (hj : 3*j < n) :
    entry (layer a b n P) 0 j = 0 := by
  rw [entry,← border_coeff,layer,border_subst,turn,h.border_reindex]
  simp [line]
  by_contra he
  obtain ⟨w,hw,hj'⟩ := profile_hit he
  have hh := (mem_face_iff.mp hw).2
  rw [side,wt_dir] at hh
  omega

theorem model [CharZero K] [IsAlgClosed K] (h : Input P Q H z) :
    ∃ (F G : Plane K) (u v J : K), Model F G u v J := by
  obtain ⟨U,V,a,b,c,J,p,q,r,hp,hq,hr,hs⟩ := ready h
  have ha := edge hs.point (n := 57) hs.first hs.gridP (m := 168) (k := 3)
    (b := b) (c := c) (by decide) (by simpa using hs.last.first)
  have hb := edge hs.point (n := 95) hs.second hs.gridQ (m := 280) (k := 5)
    (b := b) (c := c) (by decide) (by simpa using hs.last.second)
  obtain ⟨u,v,hh⟩ := head hp hq hr hs.first hs.gridP hs.position ha
  refine ⟨_,_,_,_,_,hh,?_,source ha hb (chartJac hs _ _) u v,?_,?_,?_⟩
  · exact neg_ne_zero.mpr (mul_ne_zero (div_ne_zero hs.jn (by norm_num))
      (inv_ne_zero (pow_ne_zero _ hs.point)))
  · exact skip ha _ _ (by decide)
  · exact skip hb _ _ (by decide)
  exact skip hb _ _ (by decide)

end J2.Octuple380
