module

public import J2.Light.Turn
public import J2.Trace.Mean
public import J2.Moment.Free

/-! # The logarithmic trace kills a common linear translation at a nonzero horizontal root -/

@[expose] public section
noncomputable section
namespace J2.Moment
open Polynomial Residue Light

variable {K : Type*} [Field K] {P Q : Plane K} {p : Polynomial K} {z J : K}
    {m n M N a e j : ℕ}

theorem drop_linear (h : Deep 2 a (translateY p P))
    (hz : p.eval 0 = z) (hp : p.coeff 1 = 0) : Deep 2 a (center z P) := by
  have hd : X^2 ∣ C z-p := X_pow_dvd_iff.mpr fun i hi => by
    interval_cases i <;> simp [hp,coeff_zero_eq_eval_zero,hz]
  have hw : Deep 2 2 (along (C z-p)) := by
    have hh := map_dvd along hd
    rw [map_pow,along_X] at hh
    exact ((x_deep (K := K) 2).pow 2).dvd hh
  have ht : Bound (inward 2 1) (y K+along (C z-p)) (inward 2 1 1) :=
    (bound_y _ _).add hw
  have hu := Bound.subst h (bound_x _ _) ht
  rw [translateY,subst_subst,subst_x,map_add,subst_y,subst_along,
    add_assoc,← map_add,sub_add_cancel,along_C] at hu
  exact hu

variable [CharZero K]

private theorem linear_of_power (hp : p.eval 0 ≠ 0)
    (he : (p^(j+1)).coeff 1 = 0) : p.coeff 1 = 0 := by
  have ht := coeff_derivative (p^(j+1)) 0
  rw [derivative_pow,Nat.add_sub_cancel,coeff_zero_eq_eval_zero,eval_mul,eval_mul,
    eval_C,eval_pow,← coeff_zero_eq_eval_zero (derivative p),coeff_derivative,he] at ht
  simp only [Nat.cast_zero,zero_add,mul_one] at ht
  exact (mul_eq_zero.mp ht).resolve_left (mul_ne_zero
    (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hp))

theorem Box.no_linear (hp : Box P m M) (hq : Box Q n N)
    (hj : localJac m n P Q = MvPolynomial.C J*x K^e) (hn : J ≠ 0)
    (hc : (m:ℤ)+n-e = j+1) (ht : (slice P M).eval 0 = 1)
    (hm : 0 < m) (hM : 0 < M) (hz : p.eval 0 ≠ 0)
    (hd : Deep 2 (m*2) (translateY p (turn m M P))) : p.coeff 1 = 0 := by
  have ha : (↑(j+1:ℕ):K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb := turn_bound m M P
  apply linear_of_power (j := j) hz
  apply Trace.mean_resonance (n := M+N-1) (J := -J/↑(j+1:ℕ)) _ hb.left
    (turn_bound n N Q).left hb.right (hp.turn_top ht) hd hm (by omega)
    (div_ne_zero (neg_ne_zero.mpr hn) ha) (by omega) (by decide)
  rw [hp.turn_eqn hq hj hc,← Nat.cast_add (R := ℤ),← Nat.cast_one (R := ℤ),
    ← Nat.cast_sub (by omega : 1 ≤ M+N),Int.toNat_natCast]
  have hu : MvPolynomial.C (σ := Fin 2) (-J/↑(j+1:ℕ)) * (↑(j+1:ℕ):Plane K) = MvPolynomial.C (-J) := by
    rw [← map_natCast MvPolynomial.C (j+1),← map_mul,div_mul_cancel₀ _ ha]
  rw [MvPolynomial.pderiv_mul,MvPolynomial.pderiv_C_mul,MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_pow,Nat.add_sub_cancel,x,y,MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1),← hu]
  ring

/-- The first two orders at a full light root, in the actual coordinates. -/
theorem Box.depth_two [IsAlgClosed K] (hp : Box P m M) (hq : Box Q n N)
    (hj : localJac m n P Q = MvPolynomial.C J*x K^e) (hn : J ≠ 0)
    (hc : (m:ℤ)+n-e = j+1) (ht : (slice P M).eval 0 = 1)
    (hm : 0 < m) (hM : m*2 ≤ M) (hz : z ≠ 0)
    (hr : (border (turn m M P)).rootMultiplicity z = m)
    (hL : GD.lightTestBefore M 1 m (m*2) = false) :
    Deep 2 (m*2) (center z (turn m M P)) := by
  have hv := row_center_starts (show border (turn m M P) ≠ 0 by
    intro hh; rw [hh,rootMultiplicity_zero] at hr; omega) hr
  have ht' : localJac M N (center z (turn m M P)) (center z (turn n N Q)) =
      x K^(M+N-1)*(MvPolynomial.C (-J)*(y K+MvPolynomial.C z)^j) := by
    rw [center,localJac_subst_y,hp.turn_eqn hq hj hc,← Nat.cast_add (R := ℤ),
      ← Nat.cast_one (R := ℤ),← Nat.cast_sub (by omega : 1 ≤ M+N),Int.toNat_natCast]
    simp [y,mul_left_comm,mul_comm]
  obtain ⟨U,path,_,hb⟩ := GD.unit_until (c := 1) hv hm (by omega) ht'
    (by simp [hn,hz]) hM hL
  have hd : Deep 2 (m*2) U := by
    have hh := weaken (u := 2) (v := 1) hb hm (by omega)
    rw [Nat.cast_one,← Nat.cast_mul,mul_comm 2 m] at hh
    exact hh
  obtain ⟨q,hq0,rfl⟩ := arc path
  exact drop_linear hd hq0 (hp.no_linear hq hj hn hc ht hm (by omega) (hq0.trans_ne hz) hd)

end J2.Moment
