module

public import J2.SeventeenPair.Width
public import J2.Residue.Ramify
public import J2.SeventeenLink.Variance

/-! # The even rows after a quadratic change of parameter -/

@[expose] public section
noncomputable section
namespace J2.SeventeenPair
open Polynomial Residue Poles SeventeenLink

variable {K : Type*} [Field K] {P Q H L T R U V W A B : Plane K} {z a b c d e w u v r s p q t J : K}
    {f g S G F M N D Z Y : K[X]} {m n i j k l : ℕ}

theorem coeff_double (P : Plane K) (i : ℕ) :
    coeffX (ramify 2 P) (2*i) = coeffX P i := by
  ext j
  rw [coeffX_coeff,coeffX_coeff]
  simpa only [ramify,zero_mul,add_zero] using entry_zoom 0 (by decide : 0 < 2) P i j

open MvPolynomial in
theorem radial_double (P : Plane K) (n : ℕ) :
    radial (2*(n:ℤ)) (ramify 2 P) = ramify 2 (2*radial n P) := by
  simp only [radial,ramify,zoom,pow_zero,one_mul,map_mul,map_sub,map_ofNat,map_intCast,
    pderiv_subst,pderiv_pow,pderiv_X_self,pderiv_X_of_ne (by decide : (1:Fin 2) ≠ 0),
    subst_x,x,y,Nat.cast_ofNat,Int.cast_mul,Int.cast_ofNat]
  norm_num
  ring

theorem cut_double (hz : zoom 1 1 W = x K^l*ramify 2 P) (he : m = l+2*n) :
    zoom 1 1 (cut m W) = x K^l*ramify 2 (2*radial n P) := by
  rw [cut_zoom hz,show (m:ℤ)-l = 2*(n:ℤ) by omega,radial_double]

theorem cut_level (h : Bound (dir 1 1) W m)
    (hz : zoom 1 1 W = x K^l*ramify 2 P) (he : m = l+2*(n+1)) :
    Bound (dir 1 1) (cut m W) (↑(l+2*n:ℕ)) := by
  have hp := cut_bound h
  have hv := cut_double hz he
  intro d hd
  have hs := hp d hd
  rw [wt_dir] at hs ⊢
  by_contra! hu
  have hh : 1*d 0+1*d 1 = (2*n+1)+l := by omega
  have ht := entry_zoom 1 (by decide : 0 < 1) (cut m W) (d 0) (d 1)
  rw [hh,hv,entry_pad,← slice_coeff,slice_ramify,coeff_expand (by decide : 0 < 2),
    ite_eq_right (by omega : ¬2 ∣ 2*n+1),entry,idx_eta] at ht
  exact MvPolynomial.mem_support_iff.mp hd ht.symm

theorem strip (hw : w ≠ 0) (hv : v ≠ 0) (hd : w ≠ v)
    (hf : f.eval 0 = w) (hg : g.eval 0 = v) (h : Bound (dir 1 1) W (n:ℤ))
    (ht : Bound (inward 16 3) (translateY f W) (-(m:ℤ)))
    (hu : Bound (inward 16 3) (translateY g W) (-(m:ℤ)))
    (hz : zoom 1 1 W = x K^l*ramify 2 P) (hp : x K^i ∣ P)
    (hk : 16*n+6*k < 2*m+16*(l+2*i)+6) (hj : l+2*i = k+j) :
    (coeffX P i).natDegree ≤ j := by
  have h' : x K^(2*i) ∣ ramify 2 P := by
    rw [pow_mul,← ramify_x,← map_pow]
    exact map_dvd _ hp
  rw [← coeff_double]
  exact window hw hv hd hf hg h ht hu hz h' hk hj

def halfCut (m : ℕ) (W : Plane K) := MvPolynomial.C ((2:K)⁻¹) * cut m W

theorem half_level (h : Bound (dir 1 1) W m)
    (hz : zoom 1 1 W = x K^l*ramify 2 P) (he : m = l+2*(n+1)) :
    Bound (dir 1 1) (halfCut m W) (↑(l+2*n:ℕ)) :=
  (cut_level h hz he).C_mul _

theorem half_deep {d : ℤ} (h : Bound (inward 16 3) (translateY f W) d) (n : ℕ) :
    Bound (inward 16 3) (translateY f (halfCut n W)) (d+16) := by
  rw [halfCut,translateY,map_mul,subst_C]
  exact (cut_at (a := 16) (b := 3) (by decide) h n).C_mul _

theorem half_double [CharZero K] (hz : zoom 1 1 W = x K^l*ramify 2 P) (he : m = l+2*n) :
    zoom 1 1 (halfCut m W) = x K^l*ramify 2 (radial n P) := by
  have h : MvPolynomial.C ((2:K)⁻¹) * (2:Plane K) = 1 := by
    rw [← map_ofNat (MvPolynomial.C : K →+* Plane K),← map_mul,inv_mul_cancel₀ (by norm_num),map_one]
  rw [halfCut,map_mul,show zoom 1 1 (MvPolynomial.C ((2:K)⁻¹)) =
    MvPolynomial.C ((2:K)⁻¹) by simp [zoom],cut_double hz he,map_mul,map_ofNat,
    mul_left_comm,← mul_assoc (MvPolynomial.C _),h,one_mul]

end J2.SeventeenPair
