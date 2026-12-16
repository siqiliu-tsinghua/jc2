module

public import J2.ElevenLink.Link
public import J2.Moment.Tilt
public import J2.Residue.AtFace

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
private theorem diagonal {b : ℕ} (a : K) (p : Polynomial K)
    (hw : Bound (mixed ↑(3:ℕ) ↑(1:ℕ)) P (↑(n*3:ℕ)))
    (hs : Bound (mixed u v) P (↑(n*b:ℕ)))
    (hu : u = v*3+1) (he : b = v*3+B)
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

omit [IsAlgClosed K] in
private theorem frame_of_shift {b g : ℕ} {p : Polynomial K}
    (h : Branch P Q H z g 3 4 M B 3 1 3 2 11)
    (hP : Bound (mixed u v) P (↑(3*b:ℕ))) (hQ : Bound (mixed u v) Q (↑(4*b:ℕ)))
    (hu : u = v*3+1) (he : b = v*3+B) (hm : Mark B (GD.unitLeading (col H)) (z^3))
    (ht : p.eval 0 = 0)
    (h₁ : Bound (axis 0) (translateY p (reindex (mixed 3 1) 9 1 P)) 9)
    (h₂ : Bound (axis 0) (translateY p (reindex (mixed 3 1) 12 1 Q)) 12) :
    ∃ (U V : Plane K) (f : Polynomial K) (J : K), Frame B v U V f J := by
  obtain ⟨a,a',J,_,_,hf⟩ := Cover.face_coordinates h
  refine ⟨_,_,_,_,((hf.move ht).translate (z^3)),⟨hm.size,?_,?_⟩,
    diagonal (b := b) a p h.leading_left.bound hP hu he ?_,
    diagonal (b := b) a' p h.leading_right.bound hQ hu he ?_⟩
  · rw [order_comp hf.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),eval_add,eval_X,eval_C,zero_add,hm.root]
  · intro x hx
    rw [order_comp hf.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),eval_add,eval_X,eval_C]
    exact hm.simple _ (by simpa)
  · rw [translateY,map_mul,subst_C]
    exact h₁.C_mul a
  · rw [translateY,map_mul,subst_C]
    exact h₂.C_mul a'

theorem frame_of_side {b : ℕ} (h : Branch P Q H z (3*b+b) 3 4 M B 3 1 3 2 11)
    (s : PositiveSide P Q L 3 4 (3*b+b) (3*b) b M B u v 3 b c)
    (t : Centered P Q 3 4 (3*b) b (3*b))
    (hu : u = v*3+1) (he : b = v*3+B) (hc : c*3 ≤ b) (hb : 3 < b)
    (hm : Mark B (GD.unitLeading (col H)) (z^3)) :
    ∃ (U V : Plane K) (f : Polynomial K) (J : K), Frame B v U V f J := by
  obtain ⟨T,hT⟩ := t.toNormal.horizontal_data
  have hp := hT.minimal.horizontal hT.left
  have hq := hT.minimal.horizontal_right hT.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by omega) hq.bound
  have hd := hT.top_orders.1
  have ha := pow_ne_zero n hd
  obtain ⟨hn,hord⟩ := link_bounded h s (d := 1) (by decide) hu
    (by omega) (l' := 3) (SideVanish.light hc) (by omega) (by have := hm.size; omega)
    (by have := s.vp'; omega) hm hp hr (mul_ne_zero ha hd) (fun _ => s.col_order_le)
  obtain ⟨p,ht,h₁,h₂⟩ := hT.crossing_shift (hT.only_center t (by omega)) (by decide : 0 < 3)
    rfl hr ha hn hord h.leading_left.bound h.leading_right.bound
  exact frame_of_shift h s.first.bound s.second.bound hu he hm ht h₁ h₂

theorem frame_direct {q : ℕ} (h : Branch P Q H z (3*B+B) 3 4 M B 3 1 3 2 11)
    (t : Centered P Q 3 4 (3*B) B q) (hq : 3*B ≤ q+B)
    (hm : Mark B (GD.unitLeading (col H)) (z^3)) :
    ∃ (U V : Plane K) (f : Polynomial K) (J : K), Frame B 0 U V f J := by
  obtain ⟨T,hT⟩ := t.toNormal.horizontal_data
  have hp := hT.minimal.horizontal hT.left
  have hq' := hT.minimal.horizontal_right hT.right
  have hb : 0 < 3*B := by have := hm.size; omega
  obtain ⟨n,R,hr⟩ := fraction hp.bound hb hq'.bound
  have hd := hT.top_orders.1
  have ha := pow_ne_zero n hd
  obtain ⟨U,V,D,W,J,hf,hw,_,hx⟩ := h.face_piece hp hb (e := 6) rfl (N := 40) (by decide) hr
  have hl : X^3 ∣ slice W (3*B-1) := X_pow_dvd_iff.mpr fun i hi => by
    rw [slice_coeff]
    exact early hf hm hw hi
  have hu : (slice W (3*B-1)).coeff 3 ≠ 0 := by
    rw [slice_coeff]
    exact third hf hm hw
  obtain ⟨hn,hord⟩ := hx.ramified_order (by decide) (mul_ne_zero ha hd)
    (by decide : 3 < 40) hl hu
  obtain ⟨p,ht,h₁,h₂⟩ := hT.crossing_shift (hT.only_center t hq) (by decide : 0 < 3)
    rfl hr ha hn (by omega) h.leading_left.bound h.leading_right.bound
  have he : mixed ↑(1:ℕ) ↑(0:ℕ) = axis 1 := by
    funext i; fin_cases i <;> simp [mixed,blend,axis]
  exact frame_of_shift (u := 1) (b := B) h (by rw [he]; exact hp.bound)
    (by rw [he]; exact hq'.bound) rfl (by simp) hm ht h₁ h₂

theorem frame (h : Branch P Q H z 72 3 4 M B 3 1 3 2 11)
    (s : PositiveSide P Q L 3 4 72 54 18 M B u v 3 18 c)
    (t : Centered P Q 3 4 54 18 54)
    (hu : u = v*3+1) (he : 18 = v*3+B) (hc : c*3 ≤ 18)
    (hm : Mark B (GD.unitLeading (col H)) (z^3)) :
    ∃ (U V : Plane K) (f : Polynomial K) (J : K), Frame B v U V f J :=
  frame_of_side (b := 18) h s t hu he hc (by decide) hm

end J2.ElevenLink
