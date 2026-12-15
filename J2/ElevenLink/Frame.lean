module

public import J2.ElevenLink.Link
public import J2.Moment.Tilt

/-! # A common trapezoid from sharpness at the horizontal edge -/

@[expose] public section
noncomputable section
namespace J2.ElevenLink
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T R L : Plane K} {f g : Polynomial K} {z J w : K}
    {M B v u c i j l m n : ℕ}

open Moment

structure Frame (B v : ℕ) (P Q : Plane K) (f : Polynomial K) (J : K) : Prop extends
    Face 3 4 3 2 B P Q f J where
  mark : Mark B f 0
  p : Trapezoid P v 9 (3*B)
  q : Trapezoid Q v 12 (4*B)

omit [CharZero K] [IsAlgClosed K] in
private theorem diagonal (a : K) (p : Polynomial K)
    (hw : Bound (mixed ↑(3:ℕ) ↑(1:ℕ)) P (↑(n*3:ℕ)))
    (hs : Bound (mixed u v) P (↑(n*18:ℕ)))
    (hu : u = v*3+1) (he : 18 = v*3+B)
    (hp : Bound (axis 0) (translateY p (MvPolynomial.C a*
      reindex (mixed ↑(3:ℕ) ↑(1:ℕ)) (↑(n*3:ℕ)) 1 P)) (↑(n*3:ℕ))) :
    Trapezoid (center z (translateY p (MvPolynomial.C a*
      reindex (mixed ↑(3:ℕ) ↑(1:ℕ)) (↑(n*3:ℕ)) 1 P))) v (n*3) (n*B) := by
  have hb : Bound (dir (-(v:ℤ)) 1)
      (reindex (mixed ↑(3:ℕ) ↑(1:ℕ)) (↑(n*3:ℕ)) 1 P) (↑(n*B:ℕ)) := by
    intro t ht
    obtain ⟨k,hk,rfl⟩ := reindex_hit ht
    have hh := hs k hk
    rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hw k hk)),wt_mixed]
    rw [wt_mixed,hu,he] at hh
    push_cast at hh ⊢
    linear_combination hh
  have hy : Bound (dir (-(v:ℤ)) 1) (y K+along p) 1 := by
    apply (bound_y K _).add
    intro t ht
    have := along_bound p t ht
    rw [wt_axis] at this
    rw [wt_dir,dir_one]
    have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg (t 0)) (neg_nonpos.mpr (Int.natCast_nonneg v))
    omega
  exact ⟨hp.subst (bound_x _ _) (bound_center (by decide) z),
    ((hb.C_mul a).subst (bound_x _ _) hy).subst (bound_x _ _) (bound_center (by simp) z)⟩

theorem frame (h : Branch P Q H z 72 3 4 M B 3 1 3 2 11)
    (s : PositiveSide P Q L 3 4 72 54 18 M B u v 3 18 c)
    (t : Centered P Q 3 4 54 18 54)
    (hu : u = v*3+1) (he : 18 = v*3+B) (hc : c*3 ≤ 18)
    (hm : Mark B (GD.unitLeading (col H)) (z^3)) :
    ∃ (U V : Plane K) (f : Polynomial K) (J : K), Frame B v U V f J := by
  obtain ⟨T,hT⟩ := t.toNormal.horizontal_data
  have hp := hT.minimal.horizontal hT.left
  have hq := hT.minimal.horizontal_right hT.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by decide) hq.bound
  have hd := hT.top_orders.1
  have ha := pow_ne_zero n hd
  obtain ⟨hn,hord⟩ := link h s hu he hc hm hp hr (mul_ne_zero ha hd)
  obtain ⟨p,ht,h₁,h₂⟩ := hT.crossing_shift (hT.only_center t (by decide)) (by decide : 0 < 3)
    rfl hr ha hn hord h.leading_left.bound h.leading_right.bound
  obtain ⟨a,b,J,_,_,hf⟩ := Cover.face_coordinates h
  refine ⟨_,_,_,_,((hf.move ht).translate (z^3)),⟨hm.size,?_,?_⟩,
    diagonal a p h.leading_left.bound s.first.bound hu he ?_,
    diagonal b p h.leading_right.bound s.second.bound hu he ?_⟩
  · rw [order_comp hf.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),eval_add,eval_X,eval_C,zero_add,hm.root]
  · intro x hx
    rw [order_comp hf.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),eval_add,eval_X,eval_C]
    exact hm.simple _ (by simpa)
  · rw [translateY,map_mul,subst_C]
    exact h₁.C_mul a
  · rw [translateY,map_mul,subst_C]
    exact h₂.C_mul b

end J2.ElevenLink
