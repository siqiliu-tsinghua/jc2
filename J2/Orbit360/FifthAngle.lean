module

public import J2.TwoHundred.Contribution
public import J2.Orbit360.Weights

/-! # The fivefold orbit and the fixed simple point -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


variable [CharZero K]

omit [CharZero K] in
theorem derivatives (hf : f.Monic) (hd : f.natDegree = 6) (hc : GD.Supported 5 6 f)
    (hz : z ≠ 0) (hr : f.IsRoot z) :
    eval z (derivative f) = -5*eval 0 (derivative f) := by
  let u := f.coeff 1
  have he : f = X^6+C u*X^1 := by
    ext i
    simp only [coeff_add,coeff_X_pow,coeff_C_mul_X_pow]
    by_cases h₆ : i = 6
    · have h₀ : f.coeff 6 = 1 := by simpa only [hd] using hf.coeff_natDegree
      simp [h₆,h₀]
    by_cases h₁ : i = 1
    · simp [h₁,u]
    have hh : f.coeff i = 0 := by
      by_contra h
      have := hc i h
      have := le_natDegree_of_ne_zero h
      unfold Nat.ModEq at *
      omega
    simp [hh,h₁,h₆]
  rw [he,IsRoot,eval_add,eval_pow,eval_mul,eval_C,eval_pow,eval_X,pow_one] at hr
  have hh : z^5 + u = 0 := (mul_eq_zero.mp (show (z^5+u)*z = 0 by
    linear_combination hr)).resolve_right hz
  rw [he,pow_one,derivative_add,derivative_X_pow,derivative_C_mul,derivative_X]
  norm_num
  linear_combination 6*hh

variable [IsAlgClosed K] {α β : K}

theorem contribution (h : Chart (center z P) (center z Q) 3 4 6 21 1)
    (hp : border P = C α*f^3) (hq : border Q = C β*f^4)
    (hj : localJac (↑(3*6:ℕ)) (↑(4*6:ℕ)) P Q = MvPolynomial.C J*x K^((3+4)*6-21))
    (hz : f.rootMultiplicity z = 1) (hv : Value (center z P) (center z Q) 3 256 7 v) :
    24*α^4*v^3*(eval z (derivative f))^4 = -(2*J/5)*β^2 := by
  obtain ⟨U,V,path,h',t⟩ := h.forced (a := 7) (b := 2) (by decide +kernel) (by decide) (by decide)
  have hj' : localJac (↑(3*6:ℕ)) (↑(4*6:ℕ)) (center z P) (center z Q) =
      MvPolynomial.C J*x K^((3+4)*6-21) := by
    rw [center,localJac_subst_y,hj]
    simp [y]
  have he := t.end_eqn (D := 6) (d := 5) (path.keep hj') (by decide) (by decide) (by decide)
  have ha := h'.first.column_degree t.ap t.bp t.first
  have hb := h'.second.column_degree t.ap t.bp t.second
  obtain ⟨R,hd,hr,hdv⟩ := (hv.shifts (by decide) path).leading (n := 4*1)
    (by decide) t.ap t.bp t.first t.second (by decide) (by decide) ha
  have h₀ := TwoHundred.simple_angle (A := initialCol U 7 2 (3*1)) (B := initialCol V 7 2 (4*1)) ha hb
    (t.first.initial_gap t.coprime (by decide) (by decide))
    (t.first.initial_gap t.coprime (by decide) (by decide))
    (t.second.initial_gap t.coprime (by decide) (by decide))
    (t.second.initial_gap t.coprime (by decide) (by decide))
    (L := 2*J/5) (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using he) hd hr hdv
  obtain ⟨ha',hn⟩ := TwoHundred.simple_top hp hz
  have hb' := (TwoHundred.simple_top hq hz).1
  change (border (center z P)).coeff (3*1) = _ at ha'
  change (border (center z Q)).coeff (4*1) = _ at hb'
  change 24*v^3*(initialCol U 7 2 (3*1)).coeff (3*1)^4 =
    -(2*J/5)*(initialCol V 7 2 (4*1)).coeff (4*1)^2 at h₀
  rw [t.first.initial_top t.bp,t.second.initial_top t.bp,path.border_eq.1,path.border_eq.2,
    ha',hb'] at h₀
  apply mul_left_cancel₀ (pow_ne_zero 8 hn)
  linear_combination h₀

end J2.Orbit360
