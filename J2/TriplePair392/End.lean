module

public import J2.TriplePair392.Invariant

/-! # Excluding the pair of triple roots at degree 392 -/

@[expose] public section
noncomputable section
namespace J2.TriplePair392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α γ : K} {e i j k l m n r : ℕ}

open Twisted

variable [CharZero K]

private theorem source_ne (ha : a ≠ 0) (hb : b ≠ 0) :
    mirror (source f a b c) ≠ source f a b c := by
  have hc : ∀ u : K, mirror (C u) = C u := fun u => subst_C _ _ _
  intro h
  unfold source at h
  rw [map_mul,map_pow,mirror_quad,map_add,map_mul,map_pow,map_sub (mirror (K := K)),hc,
    show mirror (x K) = -x K from subst_x _ _,map_mul,map_pow,mirror_quad,map_add,map_mul,hc,
    hc,show mirror (y K) = -y K from subst_y _ _] at h
  have he := mul_left_cancel₀ (pow_ne_zero _ (quad_ne K)) h
  have h₂ : (2:Plane K) ≠ 0 := by norm_num
  have hn : C a ≠ (0:Plane K) := C_ne_zero.mpr ha
  have h₁ : mirror (vertical f) = -vertical f := by
    have hd := congrArg (pderiv 0) he
    simp only [map_add,map_sub,map_neg,pderiv_mul,pderiv_pow,pderiv_C,mirror_dx,vertical_dx,
      x,y,pderiv_X_self] at hd
    apply mul_left_cancel₀ (mul_ne_zero h₂ hn)
    norm_num at hd
    linear_combination hd
  rw [h₁,show -x K - -vertical f = -(x K - vertical f) by ring,neg_sq] at he
  have h₃ := mul_left_cancel₀ (pow_ne_zero _ (quad_ne K)) (add_left_cancel he)
  have hv : C b * y K = (0:Plane K) := by
    apply mul_left_cancel₀ h₂
    linear_combination -h₃
  exact mul_ne_zero (C_ne_zero.mpr hb) (X_ne_zero _) hv

theorem System.impossible (h : System P Q f a b c) : False := by
  obtain ⟨p,hp,rfl⟩ := h.left.expand
  obtain ⟨q,hq,rfl⟩ := h.right.expand
  have he := h.eqn
  rw [sites5,sites7] at he
  obtain ⟨ha,hb⟩ := symmetric hp hq he h.an h.deg
  apply source_ne h.an h.bn (f := f) (c := c)
  rw [← he]
  exact op_mirror (ha.invariant sites5 (by decide +kernel))
    (hb.invariant sites7 (by decide +kernel))

theorem _root_.J2.ThreeNinetyFive.track6 [IsAlgClosed K]
    (g : Routed P Q H z 5 7 42 14 42 14 7 2 14 5 6 ⟨42,14,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,_,h⟩ := Sixfold392.input5 g.toBranch
  obtain ⟨_,_,_,_,_,_,hh⟩ := system h
  exact hh.impossible

end J2.TriplePair392
