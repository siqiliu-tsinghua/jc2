module

public import J2.SeventeenPair.Cubic

/-! # Simultaneous approximation at conjugate exterior roots -/

@[expose] public section
noncomputable section
namespace J2.SeventeenPair
open Polynomial Residue Poles SeventeenLink

variable {K : Type*} [Field K] {P Q H L T R U V W A B : Plane K} {z a b c d e w u v r s p q t J : K}
    {f g S G F M N D Z Y : K[X]} {m n i j k l : ℕ}

def reflect (p : K[X]) := -(p.comp (-X))

theorem mirror (U : Plane K) (f : K[X]) :
    translateY (reflect f) (subst (-x K) (-y K) U) =
    subst (-x K) (-y K) (translateY f U) := by
  have he : subst (-x K) (-y K) (along f) = along (f.comp (-X)) := by
    induction f using Polynomial.induction_on' with
    | add p q hp hq => rw [add_comp,map_add,map_add,hp,hq,map_add]
    | monomial i c => simp [← C_mul_X_pow_eq_monomial]
  simp [translateY,subst_subst,reflect,he,add_comm]

theorem Frame.even (h : Frame U V P Q) : subst (-x K) (-y K) U = U := by
  have hv : zoom 1 1 (subst (-x K) (-y K) U) = subst (-x K) (y K) (zoom 1 1 U) := by
    simp [zoom,subst_subst]
  have he : subst (-x K) (y K) (ramify 2 P) = ramify 2 P := by
    simp [ramify,zoom,subst_subst]
  have h₀ : zoom 1 1 U = x K^42*ramify 2 P := h.link.first
  rw [h₀,map_mul,map_pow,subst_x,he,show (-x K)^42 = x K^42 by ring,← h₀] at hv
  apply MvPolynomial.ext
  intro t
  rw [← idx_eta t,← entry,← entry]
  rw [← entry_zoom 1 (by decide : 0 < 1),← entry_zoom 1 (by decide : 0 < 1) U,hv]

theorem cubic_odd (a b c d : K) : subst (-x K) (-y K) (cubic a b c d) = -cubic a b c d := by
  simp only [cubic,map_pow,map_sub,map_add,map_mul,subst_C,subst_x,subst_y]
  ring

theorem mirror_bound {w : Weight} {m : ℤ} (h : Bound w (translateY f U) m) :
    Bound w (translateY (reflect f) (subst (-x K) (-y K) U)) m := by
  rw [mirror]
  exact h.subst (by simpa using (bound_x K w).C_mul (-1))
    (by simpa using (bound_y K w).C_mul (-1))

variable [CharZero K] [IsAlgClosed K]

set_option maxHeartbeats 850000 in
theorem Frame.arc (h : Frame U V P Q) :
    ∃ f : K[X], f.eval 0 = 1 ∧ Bound (inward 16 3) (translateY f U) (-192) := by
  obtain ⟨J,hn,hj⟩ := h.link.equation
  have hs := row_center_starts h.link.nonzero h.pos
  have hh : localJac 66 99 (center 1 U) (center 1 V) =
      x K^(66+99-5)*MvPolynomial.C J := by
    rw [center,localJac_subst_y]
    change localJac 66 99 U V = MvPolynomial.C J*x K^(66+99-5) at hj
    rw [hj]; simp [y,mul_comm]
  obtain ⟨A,path,_,ha⟩ := GD.unit_until (E := 66) (F := 99) (c := 5)
    (L := 64) hs (by decide) (by decide) hh (by simpa using hn) (by decide) (by decide +kernel)
  obtain ⟨f,hf,rfl⟩ := Light.arc path
  refine ⟨f,hf,?_⟩
  intro d hd
  have := ha d hd
  rw [wt_inward] at this ⊢
  norm_num at this ⊢
  omega

structure Arcs (U : Plane K) (f g : K[X]) (a b c d : K) : Prop where
  left : f.eval 0 = 1
  right : g.eval 0 = -1
  first : Bound (inward 16 3) (translateY f U) (-192)
  second : Bound (inward 16 3) (translateY g U) (-192)
  near : Bound (inward 16 3) (translateY f (cubic a b c d)) (-12)
  far : Bound (inward 16 3) (translateY g (cubic a b c d)) (-12)

theorem Frame.arcs (h : Frame U V P Q) : ∃ f g b c d, Arcs U f g 1 b c d := by
  obtain ⟨f,hf,ht⟩ := h.arc
  obtain ⟨b,c,d,hc⟩ := cubic_deep hf
  have hp := mirror_bound ht
  have hq := mirror_bound hc
  rw [h.even] at hp
  rw [cubic_odd,map_neg] at hq
  exact ⟨f,reflect f,b,c,d,hf,by simp [reflect,eval_comp,hf],ht,hp,hc,
    by simpa using hq.C_mul (-1)⟩

end J2.SeventeenPair
