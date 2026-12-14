module

public import J2.TwoForty.Triple.Grid
public import J2.TwoForty.Triple.Contact

/-! # Removing the constant multiple of the smaller output -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q R S E F G L H U V : Plane K}
    {a c d e r z α β t : K}

/-- The term of degree twelve in the remainder is removed by subtracting
a constant multiple of the first output from the second. -/
structure Relations (E F L U V : Plane K) (c d e : K) : Prop where
  first : Bound (slope 7) (L*F-E*(L^2*U+C c)) 51
  second : Bound (slope 7) (L^2*F^2-E^2*(L^2*V+C d*x K*L+C e)) 126

theorem Relations.shift (h : Relations E F L U V c d e) (t : K) :
    Relations (shear t E) (shear t F) (shear t L) (shear t U) (shear t V) c d e := by
  constructor
  · simpa only [map_sub,map_add,map_pow,map_mul,shear,subst_C,subst_x] using
      shear_bound h.first (by decide) t
  simpa only [map_sub,map_add,map_pow,map_mul,shear,subst_C,subst_x] using
    shear_bound h.second (by decide) t

theorem Scaled.adjust (h : Scaled E F L R S c d e) (hl : Bound (slope 7) L 7)
    (he : Bound (slope 7) E 69) (hr : R = L*U+C r*x K) :
    ∃ V, border V = border S ∧ Relations E (F-C r*x K*E) L U V c (d-2*r*c) e := by
  let V := S-2*C r*x K*L*U-(C r*x K)^2
  refine ⟨V,by simp [V],?_,?_⟩
  · rw [show L*(F-C r*x K*E)-E*(L^2*U+C c) = L*F-E*(L*R+C c) by rw [hr];ring]
    exact h.linear
  let D := L*F-E*(L*R+C c)
  have hd : Bound (slope 7) (C (2*r)*x K*L*E*D) 126 :=
    (((((bound_x K (slope 7)).C_mul _).mul hl).mul he).mul h.linear).mono (by decide)
  rw [show L^2*(F-C r*x K*E)^2-E^2*(L^2*V+C (d-2*r*c)*x K*L+C e) =
      L*(L*F^2)-E^2*(L*(L*S+C d*x K)+C e)-C (2*r)*x K*L*E*D by
        unfold V D
        rw [hr]
        simp only [map_sub,map_mul,map_ofNat]
        ring]
  exact h.square.sub hd

theorem divide_view (he : R = G*H+C r*x K^12)
    (hr : view z α β R = x K^23*U) (hg : view z α β G = x K^7*L) (hl : border L ≠ 0) :
    ∃ T, U = L*T+C r*x K := by
  have hh : x K^16 ∣ L*view z α β H := by
    rw [he,map_add,map_mul,map_mul,map_pow,view_C,view_x,hg] at hr
    refine ⟨U-C r*x K,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 7 (X_ne_zero 0 : x K ≠ 0))
    linear_combination hr
  obtain ⟨T,hT⟩ := x_pow_cancel hl hh
  rw [he,map_add,map_mul,map_mul,map_pow,view_C,view_x,hg,hT] at hr
  refine ⟨T,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 23 (X_ne_zero 0 : x K ≠ 0))
  linear_combination -hr

end J2.TwoForty.First
