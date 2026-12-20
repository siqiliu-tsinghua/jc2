module

public import J2.SeventeenPair.Degree
public import J2.SeventeenLink.Conic

/-! # A cubic through the two conjugate branches -/

@[expose] public section
noncomputable section
namespace J2.SeventeenPair
open Polynomial Residue Poles SeventeenLink

variable {K : Type*} [Field K] {P Q H L T R U V W A B : Plane K} {z a b c d e w u v r s p q t J : K}
    {f g S G F M N D Z Y : K[X]} {m n i j k l : ℕ}

def cubic (a b c d : K) : Plane K :=
  MvPolynomial.C a*y K^3+MvPolynomial.C b*(x K*y K^2)+MvPolynomial.C c*(x K^2*y K)+
    MvPolynomial.C d*x K^3-y K

theorem cubic_bound (a b c d : K) : Bound (dir 1 1) (cubic a b c d) 3 :=
  ((((((bound_y K _).pow 3).C_mul a).add
    (((bound_x K _).mul ((bound_y K _).pow 2)).C_mul b)).add
    ((((bound_x K _).pow 2).mul (bound_y K _)).C_mul c)).add
    (((bound_x K _).pow 3).C_mul d)).sub ((bound_y K _).mono (by decide))

theorem cubic_zoom (a b c d : K) :
    zoom 1 1 (cubic a b c d) = x K*ramify 2 (x K*vertical (symbol a b c d)-y K) := by
  simp only [zoom,cubic,symbol,map_pow,map_add,map_sub,map_mul,subst_x,subst_y,subst_C,
    pow_one,vertical_C,vertical_X,ramify_x,ramify_y,ramify_C]
  ring

set_option maxHeartbeats 750000 in
theorem cubic_deep (hf : f.eval 0 = 1) :
    ∃ b c d : K, Bound (inward 16 3) (translateY f (cubic 1 b c d)) (-12) := by
  let b := -2*f.coeff 1
  let c := (f.coeff 1)^2-2*f.coeff 2
  let d := -2*f.coeff 3
  refine ⟨b,c,d,?_⟩
  let g := f^3+C b*(X*f^2)+C c*(X^2*f)+C d*X^3-f
  have hg : X^4 ∣ g := by
    rw [← coeff_zero_eq_eval_zero] at hf
    apply X_pow_dvd_iff.mpr
    intro i hi
    interval_cases i <;>
      norm_num [g,b,c,d,pow_succ,Seventeen.convolution,coeff_C,
        Finset.sum_range_succ,hf,coeff_X] <;> ring
  obtain ⟨q,hq⟩ := hg
  have he : translateY f (cubic 1 b c d) =
      x K^4*along q+y K*(y K^2+3*along f*y K+3*along f^2+
        MvPolynomial.C b*(x K*(y K+2*along f))+MvPolynomial.C c*x K^2-1) := by
    rw [← along_X,← map_pow,← map_mul,← hq]
    simp only [g,cubic,translateY,map_sub,map_mul,map_pow,map_add,map_one,along_C,along_X,
      subst_C,subst_x,subst_y]
    ring
  rw [he]
  exact (((bound_x K _).pow 4).mul (nonpos _ 16 3)).add
    (((bound_y K _).mul (nonpos _ 16 3)).mono (by decide))

variable [CharZero K]

theorem Frame.cubic_degree (h : Frame U V P Q)
    (hf : f.eval 0 = 1) (hg : g.eval 0 = -1)
    (ht : Bound (inward 16 3) (translateY f U) (-192))
    (hu : Bound (inward 16 3) (translateY g U) (-192))
    (hs : Bound (inward 16 3) (translateY f (cubic a b c d)) (-12))
    (hv : Bound (inward 16 3) (translateY g (cubic a b c d)) (-12)) :
    (X*coeffX P 1+12*symbol a b c d*border P).natDegree ≤ 41 := by
  let W := (12:Plane K)*(y K*U)+cubic a b c d*halfCut 66 U
  have ha : Bound (dir 1 1) U (↑(66:ℕ)) := h.link.left
  have h₀ : zoom 1 1 U = x K^42*ramify 2 P := h.link.first
  have h₁ := half_double h₀ (m := 66) (n := 12) rfl
  have hb := half_level ha h₀ (n := 11) rfl
  have hw : Bound (dir 1 1) W (↑(67:ℕ)) :=
    (nat_bound ((bound_y K _).mul ha) 12).add ((cubic_bound a b c d).mul hb)
  have deep (p : K[X]) (hp : Bound (inward 16 3) (translateY p U) (-192))
      (hc : Bound (inward 16 3) (translateY p (cubic a b c d)) (-12)) :
      Bound (inward 16 3) (translateY p W) (-188) := by
    unfold W
    simp only [map_add,map_mul,map_ofNat]
    exact ((nat_bound ((nonpos _ 16 3).mul hp) 12).mono (by decide)).add
      (hc.mul (half_deep hp 66))
  have hz : zoom 1 1 W = x K^43*ramify 2 ((12:Plane K)*(y K*P)+
      (x K*vertical (symbol a b c d)-y K)*radial 12 P) := by
    unfold W
    simp only [map_add,map_mul,map_ofNat,h₀,h₁,cubic_zoom,ramify_y,
      show zoom 1 1 (y K) = x K*y K by simp [zoom]]
    ring
  obtain ⟨hT,hc⟩ := linear_row P (symbol a b c d)
  rw [← hc]
  exact strip one_ne_zero (by simp) (by norm_num) hf hg hw (m := 188)
    (deep f ht hs) (deep g hu hv) hz hT (k := 4) (by decide) rfl

end J2.SeventeenPair
