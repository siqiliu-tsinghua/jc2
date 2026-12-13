module

public import J2.Trace.Residue

/-! # Differentiation on the finite monic algebra

To differentiate a fraction we change the denominator from P to P².
Modulo P², differentiating the polynomial part of a fraction makes no
contribution. The Y derivative has zero residue.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Trace.Base

variable {K : Type*} [Field K] (d : Base K) {U V R : Plane K}

def square : Base K := ⟨d.P*d.P,d.m+d.m,Nat.add_pos_left d.pos _,d.monic.mul d.monic⟩

def delta (i : Fin 2) (U : Plane K) := pderiv i U*d.P-U*pderiv i d.P

theorem res_square (U : Plane K) : d.square.res (U*d.P) = d.res U := by
  have hm := d.pos
  have hl : Low (d.rem U*d.P) d.square.m :=
    ((d.low U).mul d.monic.bound).mono (by simp only [square,Nat.cast_add]; omega)
  have hd : d.square.P ∣ U*d.P-d.rem U*d.P := by
    rw [← sub_mul]
    exact mul_dvd_mul (d.dvd U) (dvd_refl _)
  have hb : Bound (axis 1) (d.rem U) (↑(d.m-1:ℕ)) := (d.low U).mono (by omega)
  rw [d.square.res_of hl hd,show d.square.m-1 = d.m-1+d.m by unfold square; dsimp; omega,
    hb.slice_mul d.monic.bound,d.monic.top,mul_one]
  rfl

theorem delta_rem (i : Fin 2) (U : Plane K) :
    d.square.res (d.delta i U) = d.square.res (d.delta i (d.rem U)) := by
  apply d.square.res_dvd
  refine ⟨pderiv i (d.quot U),?_⟩
  simp only [delta,rem,square,map_sub,pderiv_mul]
  ring

theorem dx_low : Low (pderiv 0 d.P) d.m := by
  apply Bound.drop_slice
  · simpa only [show axis 1 0 = 0 from rfl,sub_zero] using d.monic.bound.partial 0
  · rw [slice_dx,d.monic.top,Polynomial.derivative_one]

theorem delta_x (U : Plane K) :
    d.square.res (d.delta 0 U) = Polynomial.derivative (d.res U) := by
  have hm := d.pos
  have hr : Low (pderiv 0 (d.rem U)) d.m := by
    simpa only [show axis 1 0 = 0 from rfl,sub_zero] using (d.low U).partial 0
  have hl := (d.low U).mul d.dx_low
  have ht : Low (d.rem U*pderiv 0 d.P) d.square.m :=
    hl.mono (by simp only [square,Nat.cast_add]; omega)
  rw [d.delta_rem,delta,d.square.res_sub,d.res_square,d.res_low hr,
    d.square.res_low ht,hl.slice_zero (by simp only [square]; omega),
    sub_zero,slice_dx]
  rfl

theorem delta_y (U : Plane K) : d.square.res (d.delta 1 U) = 0 := by
  have hm := d.pos
  have hr : Bound (axis 1) (pderiv 1 (d.rem U)) (d.m-1-1:ℤ) := (d.low U).partial 1
  have hl : Bound (axis 1) (d.delta 1 (d.rem U)) (↑(d.m+d.m:ℕ)-2:ℤ) := by
    apply Bound.sub
    · exact (hr.mul d.monic.bound).mono (by omega)
    · exact ((d.low U).mul (d.monic.bound.partial 1)).mono (by rw [axis_self]; omega)
  rw [d.delta_rem,d.square.res_low (hl.mono (by change _ ≤ (↑(d.m+d.m:ℕ)-1:ℤ); omega))]
  exact hl.slice_zero (by change _ < (↑(d.m+d.m-1:ℕ):ℤ); omega)

theorem cross (U : Plane K) :
    d.delta 0 (U*pderiv 1 d.P) - d.delta 1 (U*pderiv 0 d.P) =
      -jac d.P U*d.P := by
  simp only [delta,pderiv_mul,jac]
  rw [pderiv_comm 0 1]
  ring

theorem derivative (U : Plane K) :
    Polynomial.derivative (d.tr U) = -d.res (jac d.P U) := by
  have he := congrArg d.square.res (d.cross U)
  rw [d.square.res_sub,d.delta_x,d.delta_y,sub_zero,d.res_square,
    ← zero_sub,d.res_sub,d.res_zero (dvd_zero _),zero_sub] at he
  exact he

end J2.Trace.Base
