module

public import J2.ThreeSixes.Peak

/-! # Two directions must coincide and the common linear tilt vanishes -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixes
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] {P Q R U V W A B H S T G D E L : Plane K}
    {f g p q : K[X]} {z w t d a b c j J r s v γ : K} {i k m n l : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

omit [CharZero K] in
theorem Frame.first_layer (h : Frame P Q f J z a d) :
    ∃ (U : Plane K) (p : K), p ≠ 0 ∧ zoom 1 1 P = x K^4*U ∧ border U = C p*(X+C a)^4 := by
  have hs : Starts (tilt (-a) P) 4 := Double.Column.starts
    ((border_tilt _ _).trans h.face.first) h.face.monic.ne_zero h.roots.origin
  have hv := weaken (a := 2) (b := 1) (u := 1) (v := 1) (k := 4)
    h.low (by decide) (by decide)
  obtain ⟨hb,he⟩ := shiftY_front hv a
  have hh : subst (x K) (shiftY 1 a) (tilt (-a) P) = P := by
    change tilt a (tilt (-a) P) = _
    rw [tilt_add];simp
  rw [hh] at hb he
  obtain ⟨p,hp,ht⟩ := hs.mono_before (a := 2) (b := 1) (u := 1) (v := 1)
    h.low (by decide) (by decide)
  have hc : col (front P 4 1 1) = C p*(X+C a)^4 := by rw [he,ht];simp [shiftY]
  exact ⟨_,p,hp,zoom_eq (m := 4) hb,(hb.border_reindex 1).trans hc⟩

omit [CharZero K] in
theorem double_root (hr : r ≠ 0)
    (he : g^3 = C r*(X+C a)^4*X*(X-C d)) : a = 0 ∧ d = 0 := by
  classical
  have hp := mul_ne_zero (C_ne_zero.mpr hr) (pow_ne_zero 4 (X_add_C_ne_zero a))
  have hq := mul_ne_zero hp X_ne_zero
  have ht := mul_ne_zero hq (X_sub_C_ne_zero d)
  have hg : g ≠ 0 := fun h => ht (by rw [← he,h];simp)
  have hs := congrArg (rootMultiplicity (-a)) he
  rw [order_pow hg,rootMultiplicity_mul ht,rootMultiplicity_mul hq,
    rootMultiplicity_mul hp,rootMultiplicity_C,order_pow (X_add_C_ne_zero a),
    show X+C a = X-C (-a) by simp,rootMultiplicity_X_sub_C,ite_eq_left rfl,
    rootMultiplicity_X_sub_C,show rootMultiplicity (-a) (X : K[X]) =
      if -a = 0 then 1 else 0 by
        simpa using (show rootMultiplicity (-a) (X-C (0:K)) = if -a = 0 then 1 else 0 from
          rootMultiplicity_X_sub_C)] at hs
  by_cases ha : -a = 0
  · have : a = 0 := neg_eq_zero.mp ha
    subst a
    rw [neg_zero,ite_eq_left (rfl : (0:K) = 0)] at hs
    split at hs <;> first |omega |exact ⟨rfl,by symm;assumption⟩
  rw [ite_eq_right ha] at hs
  split at hs <;> omega

theorem Reduction.centers (h : Reduction P E R D L d) (hf : Frame P Q f J z a d)
    (he : border E ≠ 0) (ho : (border E).rootMultiplicity 0 = 3) :
    a = 0 ∧ d = 0 ∧ ∃ b : K, b ≠ 0 ∧ D = MvPolynomial.C b*y K^2 := by
  obtain ⟨b,c,hb,rfl⟩ := h.peak hf
  obtain ⟨U,p,hp,hu,hu'⟩ := hf.first_layer
  have hz : border (zoom 1 1 E) = 0 := by
    rw [zoom_border (by decide) (by decide),
      show (border E).eval 0 = 0 from (rootMultiplicity_pos he).mp (by omega),map_zero]
  have he' : zoom 1 1 E = x K^0*zoom 1 1 E := by simp
  let V := MvPolynomial.C b*quadWeight d
  let B := MvPolynomial.C b*y K*(y K-MvPolynomial.C d)
  have ht : zoom 1 1 V = x K^2*B := by
    simp [V,quadWeight,zoom,B];ring
  have hc : c = 0 := by
    have hv : zoom 1 1 (V+x K*MvPolynomial.C c) =
        x K^1*(x K*B+MvPolynomial.C c) := by
      rw [map_add,ht,map_mul]
      simp only [zoom,subst_x,subst_C,pow_one];ring
    obtain ⟨g,hg⟩ := h.cube (by decide : 4+1 ≤ 6+0) (by decide) hu hv he'
    simp only [hu',hz,map_add,map_mul,border_x,border_C,zero_mul,zero_add,mul_zero,add_zero] at hg
    by_contra hn
    apply FourSix.small_row (a := -16*p) (b := a) (f := g) (g := C c)
      (mul_ne_zero (by norm_num) hp) (C_ne_zero.mpr hn) (by simp)
    rw [hg,map_mul,map_neg,map_ofNat];ring
  subst c
  simp only [map_zero,mul_zero,add_zero] at h
  obtain ⟨g,hg⟩ := h.cube (by decide : 4+2 ≤ 6+0) (by decide) hu ht he'
  have hh : a = 0 ∧ d = 0 := by
    apply double_root (g := g) (r := -16*p*b) (mul_ne_zero (mul_ne_zero (by norm_num) hp) hb)
    rw [hg,hu',hz]
    simp [B,map_ofNat];ring
  obtain ⟨rfl,rfl⟩ := hh
  exact ⟨rfl,rfl,b,hb,by simp [quadWeight,pow_two]⟩

end J2.ThreeSixes
