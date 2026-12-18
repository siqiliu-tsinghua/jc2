module

public import J2.Split360.Nine.Parts

/-! # The normalized coordinate at a pole of the horizontal row -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}

structure Anchor (F U V : Plane K) (a t J : K) (r s : K[X]) : Prop where
  monic : MonicY F 36
  localFace : Face 3 5 6 2 12 U V (X^2*(X-C a)^10) J
  shape : Bound (inward 3 1) U (-(18:ℤ))
  scale : r.eval 0=t
  unit : s.eval 0 ≠ 0
  first : a ≠ 0
  second : t ≠ 0
  same : scaleY r F=along s*U

theorem shift_monic (h : MonicY F n) (z : K) : MonicY (translateX z F) n := by
  refine ⟨h.bound.translateX_y _,?_⟩
  rw [slice_translateX,h.top,one_comp]

theorem move_monic (h : MonicY F n) (p : K[X]) : MonicY (translateY p F) n :=
  ⟨h.bound.translateY p,(h.bound.translateY_top p).trans h.top⟩

theorem translate_scale (z : K) (r : K[X]) (P : Plane K) :
    translateX z (scaleY r P)=scaleY (r.comp (X+C z)) (translateX z P) := by
  rw [translateX,scaleY,scaleY,subst_subst,subst_subst,subst_x,map_mul,subst_y,map_add,
    subst_x,subst_y,subst_C,← translateX_along]
  rfl

theorem translate_move (z : K) (r : K[X]) (P : Plane K) :
    translateX z (translateY r P)=translateY (r.comp (X+C z)) (translateX z P) := by
  rw [translateX,translateY,translateY,subst_subst,subst_subst,subst_x,map_add,subst_y,map_add,
    subst_x,subst_y,subst_C,← translateX_along]
  rfl

theorem local_change (h : Normalized P b u F) (hz : z=0 ∨ z=b) (ha : a ≠ 0)
    (he : zoom 3 1 U=x K^18*(MvPolynomial.C a*translateX z P)) :
    scaleY ((X+C (2*z-b))^3) (translateX z F)=
      along (C (u/a)*(X+C (2*z-b))^18)*U := by
  let D := X+C (2*z-b)
  have hd : (pair b).comp (X+C z)=X*D := by
    rw [pair,mul_comp,sub_comp,X_comp,C_comp]
    rcases hz with rfl|rfl <;> simp [D,map_ofNat] <;> ring
  have hh := congrArg (translateX z) h.same
  rw [translate_scale,map_mul,map_mul,translateX_along,pow_comp,pow_comp,hd,
    show translateX z (MvPolynomial.C u)=MvPolynomial.C u from subst_C ..] at hh
  have hi : Function.Injective (zoom (K:=K) 3 1) := by
    rw [show zoom (K:=K) 3 1=scaleY (X^3) by simp [zoom,scaleY]]
    exact scaleY_injective (pow_ne_zero _ X_ne_zero)
  apply hi
  have hx : zoom 3 1 (scaleY (D^3) (translateX z F))=scaleY ((X*D)^3) (translateX z F) := by
    rw [zoom,pow_one,scaleY,scaleY,subst_subst,subst_x,map_mul,subst_y,subst_along,
      mul_pow,map_mul,map_pow _ X,along_X]
    ring_nf
  have hu : zoom 3 1 (along (C (u/a)*D^18))=along (C (u/a)*D^18) := by
    rw [zoom,pow_one,subst_along]
  rw [hx,hh,map_mul (zoom _ _),he,hu,mul_pow,map_mul,map_mul,map_pow,along_X,along_C]
  have hn : MvPolynomial.C (u/a)*MvPolynomial.C a=(MvPolynomial.C u : Plane K) :=
    by rw [← map_mul,div_mul_cancel₀ _ ha]
  linear_combination -(x K^18 * along (D^18) * translateX z P)*hn

theorem Board.anchor [CharZero K] [IsAlgClosed K] (h : Board P Q T b u v J)
    (hn : Normalized P b u F) (hz : z=0 ∨ z=b) :
    ∃ U V a t J r s, Anchor (translateX z F) U V a t J r s := by
  have hδ : 2*z-b ≠ 0 := by
    rcases hz with rfl|rfl
    · simpa using h.left
    rw [show 2*z-z=z by ring]
    exact h.left
  obtain ⟨H,c,g⟩ := site12 h.horizontal h.centered (t:=z)
    (by rcases hz with rfl|rfl; exact h.horizontal.order_zero h.centered;exact h.second)
  obtain ⟨p,q,L,hp,_,hl⟩ := Cover.face_coordinates g.toBranch
  have hu := shape g.toBranch hl
  have he := undo_face g.toBranch.leading_left.bound p
  refine ⟨_,_,_,(2*z-b)^3,_,_,_,shift_monic hn.monic z,hu,Moment.order_bound ⟨_,he⟩,
    ?_,?_,pow_ne_zero _ g.toBranch.root_ne,pow_ne_zero _ hδ,local_change hn hz hp he⟩
  · simp
  · simp [div_ne_zero h.firstUnit hp,hδ]

end J2.Split360.Nine
