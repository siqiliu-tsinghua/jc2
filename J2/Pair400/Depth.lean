module

public import J2.Pair400.Regular

/-! # 物理多项式性给出的三层整除 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R S T H : Plane K}
    {a b c d e t z w J : K} {f g p q : K[X]} {i j m n l r s k : ℕ}

open TwoRoots
variable {D E : K[X]} {u : RatPlane K}

theorem emb_ne (ht : border T ≠ 0) : embed K T ≠ 0 :=
  (map_ne_zero_iff _ (inj K)).mpr (by intro he; simp [he] at ht)

theorem from_regular (h : Clears U u) (hu : border U ≠ 0)
    (he : embed K P = embed K (place T)^n*u) : x K^n ∣ P := by
  obtain ⟨m,A,ha⟩ := h
  apply x_pow_cancel (show border (U^m) ≠ 0 by rw [map_pow]; exact pow_ne_zero _ hu)
  refine ⟨(T^2)^n*A,inj K ?_⟩
  rw [map_mul,map_pow,he,mul_left_comm,ha,place,map_mul,mul_pow]
  simp only [map_mul,map_pow,mul_assoc]

theorem Bridge.tube_order (h : Bridge P R 3 d p)
    (hd : d ≠ 0) (hp : p.eval 0 ≠ 0)
    (he : GD.Agree 5 E (X*D^2*(E-C d)))
    (hh : GD.Agree 5 D (aim d p (X*D^2) E)) :
    x K^15 ∣ subst (place (tube D)) (tube D) (faceSide d 3 R) := by
  have ht : border (tube D) ≠ 0 := by
    rw [tube_border,approach_zero he hh]
    exact C_ne_zero.mpr (div_ne_zero hp hd)
  have hn : border (den d (tube D)) ≠ 0 := by
    rw [den_border]
    exact neg_ne_zero.mpr (C_ne_zero.mpr (inv_ne_zero hd))
  have hu : border (sieve d (tube D)) ≠ 0 := by
    rw [sieve,map_mul,map_pow]
    exact mul_ne_zero hn (pow_ne_zero _ ht)
  have hz := regular_second hd (emb_ne hn) (emb_ne ht) he hh
  have hx := regular_div (emb_ne hn) (show den d (tube D) ∣ sieve d (tube D)
    from dvd_mul_right ..) (Clears.of_poly _ (place (tube D)))
  apply from_regular (T := tube D) (hx.subst hz P) hu
  rw [map_subst]
  apply h.value (ι K) _ _ _ (emb_ne hn)
  · rw [place,map_mul,map_pow]
    exact mul_ne_zero (sx_ne K) (pow_ne_zero _ (emb_ne ht))
  rw [den,map_mul,map_sub,map_one]
  rfl
theorem Band.tube (h : Band 3 P) (D : K[X]) :
    subst (place (Pair400.tube D)) (Pair400.tube D) P =
      (Pair400.tube D)^27*scaleY (X^5) (translateY D (bend 3 P)) := by
  have hh := congrArg (subst (x K) (Pair400.tube D)) h.warp_eq
  rw [warp,subst_subst,map_mul,subst_x,map_pow,subst_y,map_mul,map_pow,subst_y] at hh
  rw [translateY,scaleY,subst_subst,subst_x,map_add,subst_y,subst_along,map_pow,along_X]
  exact hh

structure Depth (a : K) (D : K[X]) (P : Plane K) : Prop where
  initial : D.eval 0 = -a
  bottom : X^15 ∣ slice (translateY D P) 0
  first : X^10 ∣ slice (translateY D P) 1
  second : X^5 ∣ slice (translateY D P) 2

theorem Bridge.depth [CharZero K] (h : Bridge P R 3 d p)
    (hd : d ≠ 0) (hp : p.eval 0 ≠ 0) :
    ∃ D : K[X], Depth (-p.eval 0/d) D (bend 3 (faceSide d 3 R)) := by
  obtain ⟨D,E,he,hh⟩ := approach d p 5
  have ht := h.tube_order hd hp he hh
  rw [(h.band hd).tube] at ht
  have hn : border (tube D^27) ≠ 0 := by
    rw [map_pow,tube_border,approach_zero he hh]
    exact pow_ne_zero _ (C_ne_zero.mpr (div_ne_zero hp hd))
  obtain ⟨V,hV⟩ := x_pow_cancel hn ht
  have hs (j m : ℕ) (hm : 5*j+m = 15) :
      X^m ∣ slice (translateY D (bend 3 (faceSide d 3 R))) j := by
    have hv := congrArg (fun T => slice T j) hV
    change slice _ j = slice _ j at hv
    rw [slice_scaleY,← pow_mul,slice_x_pow_mul,← hm,pow_add,mul_assoc] at hv
    exact ⟨slice V j,mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) hv⟩
  exact ⟨D,by rw [approach_zero he hh,neg_div,neg_neg],hs 0 15 rfl,hs 1 10 rfl,hs 2 5 rfl⟩

end J2.Pair400
