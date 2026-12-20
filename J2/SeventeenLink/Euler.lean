module

public import J2.SeventeenLink.Width
public import J2.Twin.Rows
public import J2.Approx.FoldLog

/-! # Loss of weight under the Euler operator in the two charts -/

@[expose] public section
noncomputable section
namespace J2.SeventeenLink
open Polynomial Residue Poles

variable {K : Type*} [Field K]
    {P Q H L T R U V W A B : Plane K} {z a b c d e w u v r s p q t J : K}
    {f g S G F M N D : K[X]} {m n i j k l : ℕ}

theorem window (hf : f.eval 0 = 1) (h : Bound (dir 1 1) W (n:ℤ))
    (ht : Bound (inward 4 1) (translateY f W) (-(m:ℤ)))
    (hz : zoom 1 1 W = x K^l*P) (hp : x K^i ∣ P)
    (hk : 4*n+k ≤ m+4*(l+i)) (hj : l+i = k+j) :
    (coeffX P i).natDegree ≤ j := by
  have hl : x K^(l+i) ∣ zoom 1 1 W := by
    rw [hz,pow_add]; exact mul_dvd_mul_left _ hp
  obtain ⟨S,hs⟩ := width hf h (deep_of_zoom hl) ht hk
  rw [← coeffX_pad P l i,← hz,hs,map_mul,map_pow,
    show zoom 1 1 (x K) = x K by simp [zoom],hj,coeffX_pad]
  exact zoom_degree _ _

def cut (n : ℕ) (P : Plane K) := (n:Plane K)*P-Approx.total P

theorem cut_bound (h : Bound (dir 1 1) W n) :
    Bound (dir 1 1) (cut n W) (n-1:ℤ) := by
  intro d hd
  have hn := MvPolynomial.mem_support_iff.mp hd
  rw [← idx_eta d,← entry,cut,entry_sub,
    ← map_natCast (MvPolynomial.C : K →+* Plane K),entry_scale,Approx.total_coeff] at hn
  have hw : entry W (d 0) (d 1) ≠ 0 := fun hh => hn (by rw [hh,mul_zero,mul_zero,sub_zero])
  rw [entry,idx_eta] at hw
  have hh := h d (MvPolynomial.mem_support_iff.mpr hw)
  have he : n ≠ d 0+d 1 := fun he => hn (by rw [he,Nat.cast_add,sub_self])
  rw [wt_dir] at hh ⊢
  omega

open MvPolynomial in
theorem cut_zoom (h : zoom 1 1 W = x K^m*P) (n : ℕ) :
    zoom 1 1 (cut n W) = x K^m*radial ((n:ℤ)-m) P := by
  have h₁ : zoom 1 1 (cut n W) = radial n (zoom 1 1 W) := by
    simp only [cut,Approx.total,radial,zoom,pow_one,map_sub,map_add,map_mul,
      map_natCast,subst_x,subst_y,pderiv_subst,pderiv_mul,x,y,
      pderiv_X_self,pderiv_X_of_ne (by decide : (1:Fin 2) ≠ 0),Int.cast_natCast]
    ring
  rw [h₁,h,radial,pderiv_mul,radial,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  have hh := scaled_diff_pow (x K) 0 m
  rw [pderiv_X_self,mul_one] at hh
  linear_combination -P*hh

open MvPolynomial in
theorem cut_at {d : ℤ} {a b : ℕ} (hab : b ≤ a) (h : Bound (inward a b) (translateY f W) d) (n : ℕ) :
    Bound (inward a b) (translateY f (cut n W)) (d+(a:ℤ)) := by
  have hy : translateY f (pderiv 1 W) = pderiv 1 (translateY f W) := by
    simp [translateY,pderiv_subst,along_dy,x,y]
  have hx := translateY_dx f W
  rw [hy] at hx
  rw [cut,Approx.total,map_sub,map_mul,map_natCast,map_add,map_mul,map_mul,hy,
    eq_sub_of_add_eq hx.symm,← map_natCast (C : K →+* Plane K)]
  refine ((h.C_mul _).mono (by omega)).sub (Bound.add ?_ ?_)
  · refine ((nonpos _ a b).mul (Bound.sub ((h.partial 0).mono (b := d+(a:ℤ)) ?_)
      (((h.partial 1).mul (nonpos _ a b)).mono ?_))).mono (by omega)
    all_goals simp [inward,dir,hab]
  · exact ((nonpos _ a b).mul (h.partial 1)).mono (by simp [inward,dir])

theorem cut_deep {d : ℤ} (h : Bound (inward 4 1) (translateY f W) d) (n : ℕ) :
    Bound (inward 4 1) (translateY f (cut n W)) (d+4) :=
  cut_at (a := 4) (b := 1) (by decide) h n

end J2.SeventeenLink
