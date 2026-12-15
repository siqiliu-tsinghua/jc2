module

public import J2.OuterFour.Mother

/-! # The value and derivative of the weighted cubic remainder at a simple orbit -/

@[expose] public section
noncomputable section
namespace J2.OuterFour
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K]
    {P Q R T U V W : Plane K} {J a b z c d s l t w : K}
    {p q e g N A B F L D M f u v h : K[X]} {m n k i j : ℕ}

open Good Variation

open GD Opposite SevenPairs
variable {H E S : K[X]} {α : K}

open Physical

theorem weighted_zero [CharZero K] [IsAlgClosed K] {G : Plane K}
    (h : Chart (center z P) (center z Q) 3 4 2 5 1)
    (hg : (border G).eval z ≠ 0) (he : G*P-T^3 = x K^3*W) :
    (border W).eval z = 0 := by
  obtain ⟨U,V,path,h',t⟩ := TwoHundred.single h
  obtain ⟨φ,hp',_,hx,hb'⟩ := path.transport
  let D := φ (center z G)
  have hD : (border D).eval 0 = (border G).eval z := by
    rw [show D = _ from rfl,hb',border_center,eval_comp,eval_add,eval_X,eval_C,zero_add]
  have hn := hD.trans_ne hg
  have hu : Starts D 0 := ⟨fun h => hn (by rw [h,eval_zero]),xt_zero hn⟩
  have hv : Bound (inward ↑(3:ℕ) ↑(2:ℕ)) D (-((↑(3:ℕ):ℤ)*↑(0:ℕ))) := by
    simpa using nonpos D 3 2
  have he' : D*U-φ (center z T)^3 = x K^3*φ (center z W) := by
    have h := congrArg φ (congrArg (center z) he)
    rw [map_sub,map_mul,map_pow,map_mul,map_pow,show center z (x K) = x K by simp [center],
      map_sub,map_mul,hp',map_pow,map_mul,map_pow,hx] at h
    exact h
  by_contra hm
  have hn' : (border (φ (center z W))).eval 0 ≠ 0 := by
    rw [hb',border_center,eval_comp,eval_add,eval_X,eval_C,zero_add]; exact hm
  have hr : PowerRow 3 (D*U) 3 (border (φ (center z W))) :=
    ⟨by decide,fun h => hn' (by rw [h,eval_zero]),_,_,he',rfl⟩
  have hh := hr.weight (m := 1) (by decide) (by decide) (hu.mul h'.first)
    (hv.inward_mul t.first) (by decide)
  rw [xt_zero hn'] at hh
  exact (by decide : ¬ 3*(3*1) ≤ 2*3+3*0) hh

theorem cube_rows (p : Four T f g h 0) :
    Four (T^3) (f^3) (3*f^2*g) (3*f*(g^2+f*h)) (g^3+6*f*g*h) := by
  convert (p.mul p).mul p using 1 <;> ring

theorem weighted_rows (p : Four P (F^3) (3*F^2*B) (3*F*(B^2+v)) (B^3+6*B*v+3*h))
    (hv : F ∣ v*D) :
    ∃ T W : Plane K, vertical (D^3)*P-T^3 = x K^3*W ∧ border W = 3*D^3*h := by
  obtain ⟨R,hr⟩ := hv
  let T := vertical (D*F)+x K*vertical (D*B)+x K*(x K*vertical R)
  have ht : Four T (D*F) (D*B) R 0 := by
    simpa [T] using ((Four.vert (D*F)).add (Four.xrow.mul (Four.vert (D*B)))).add
      (Four.xrow.mul (Four.xrow.mul (Four.vert R)))
  have he : Four (vertical (D^3)*P-T^3) 0 0 0 (3*D^3*h) := by
    convert ((Four.vert (D^3)).mul p).sub (cube_rows ht) using 1
    · ring
    · ring
    · linear_combination -3*D^2*F*hr
    linear_combination -6*D^2*B*hr
  obtain ⟨U,hU⟩ := divide_two he.zero he.one
  have hu := he.two
  rw [hU,coeffX_pad U 2 0,coeffX_zero] at hu
  obtain ⟨W,hw⟩ := x_dvd hu
  rw [hw,← mul_assoc,← pow_succ] at hU
  have hh := he.three
  rw [hU,coeffX_pad W 3 0,coeffX_zero] at hh
  exact ⟨T,W,hU,hh⟩

/-- The derivative is taken in the square coordinate, so both choices of
the unsquared position give the same equation. -/
structure Simple (f h : K[X]) (z J : K) : Prop where
  zero : h.eval z = 0
  source : 24*z^2*((derivative h).eval z)^3 = -J*((derivative f).eval z)^2

theorem simple [CharZero K] [IsAlgClosed K]
    (e : Chart (center z U) (center z V) 3 4 2 5 1)
    (hr : Root U f u v h) (hq : border V = (expand K 2 f)^4)
    (hj : localJac 6 8 U V = MvPolynomial.C J*x K^9)
    (hd : expand K 2 f ∣ expand K 2 v*D) (hn : D.eval z ≠ 0)
    (hz : (expand K 2 f).rootMultiplicity z = 1) (hz' : z ≠ 0) :
    Simple f h (z^2) J := by
  obtain ⟨T,W,he,hw⟩ := weighted_rows (h := X*expand K 2 h)
    ⟨hr.zero,hr.one,hr.two,by rw [hr.three,mul_assoc 3 X]⟩ hd
  have hm : (border (vertical (D^3))).eval z ≠ 0 := by simp [hn]
  have hv := weighted_zero e hm he
  rw [hw,eval_mul,eval_mul,eval_ofNat,eval_pow,eval_mul,eval_X,expand_eval] at hv
  have h₀ : h.eval (z^2) = 0 := (mul_eq_zero.mp (mul_eq_zero.mp hv |>.resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)))).resolve_left hz'
  refine ⟨h₀,?_⟩
  have ha := weighted_simple e hr.zero hq hj hz hm he
  rw [hw,derivative_mul,derivative_mul (f := X),derivative_X,derivative_expand,derivative_expand] at ha
  simp [expand_eval,h₀] at ha
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 9 hn) (pow_ne_zero 2 hz'))
  linear_combination ha/9

theorem eval_scale (f : K[X]) (s d z : K) : (scale s d f).eval z = s*f.eval (d^2*z) := by
  rw [scale,eval_mul,eval_C]
  change s*(f.comp (C (d^2)*X)).eval z = _
  rw [eval_comp,eval_mul,eval_C,eval_X]

theorem derivative_scale (f : K[X]) (s d z : K) :
    (derivative (scale s d f)).eval z = s*(d^2*(derivative f).eval (d^2*z)) := by
  rw [scale,derivative_C_mul,derivative_dilate,eval_mul,eval_C,eval_mul,eval_C]
  change s*(d^2*((derivative f).comp (C (d^2)*X)).eval z) = _
  rw [eval_comp,eval_mul,eval_C,eval_X]

theorem Simple.rescale (e : Simple f h (d^2*z) J) (s l : K) :
    Simple (scale s d f) (scale (s^3*l^3*d^10) d h) z ((s*d^4)^7*l^9*J) := by
  constructor
  · rw [eval_scale,e.zero,mul_zero]
  rw [derivative_scale,derivative_scale]
  linear_combination s^9*l^9*d^32*e.source

end J2.OuterFour
