module

public import J2.TwoHundred.Contribution

/-! # The cubic residue of a simple (3,4) centre with slope denominator three -/

@[expose] public section
noncomputable section
namespace J2.SixSplit
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K]
    {a b c e J L t u v α β z : K} {A B R f : K[X]} {P Q : Plane K}

omit [CharZero K] in
/-- Only the rows of degrees 9, 6 and 3 in the division by the
quartic are needed to determine the cubic residue. -/
theorem scalar (hc : c ≠ 0)
    (h₃ : 4*b*c-3*a*e = 0) (h₀ : 3*b*e = L)
    (q₉ : a^3 = c*t) (q₆ : 3*a^2*b = c*u+e*t) (q₃ : 3*a*b^2-v*c = e*u) :
    36*v*c^2 = 7*L*a^2 := by
  apply mul_left_cancel₀ hc
  linear_combination -36*(c^2*q₃-e*c*q₆+e^2*q₉)+a*(27*b*c-12*a*e)*h₃+7*a^2*c*h₀

set_option maxHeartbeats 1000000 in
theorem cubic (ha : A.natDegree = 3) (hb : B.natDegree = 4)
    (ha₁ : A.coeff 1 = 0) (ha₂ : A.coeff 2 = 0)
    (hb₀ : B.coeff 0 = 0) (hb₂ : B.coeff 2 = 0) (hb₃ : B.coeff 3 = 0)
    (he : 3*A*derivative B-4*derivative A*B = C L)
    (hd : R.degree < 4) (hr : R.coeff 3 = v*B.coeff 4) (hdv : B ∣ A^3-R) :
    36*v*B.coeff 4^2 = 7*L*A.coeff 3^2 := by
  obtain ⟨T,hT⟩ := hdv
  have hn : B ≠ 0 := by rintro rfl; rw [natDegree_zero] at hb; contradiction
  have hc : B.coeff 4 ≠ 0 := by
    rw [← hb,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hn
  have hR : R.natDegree < 4 := by
    by_cases hz : R = 0
    · simp [hz]
    exact (natDegree_lt_iff_degree_lt hz).mpr hd
  have ht : T.natDegree ≤ 5 := by
    by_cases hz : T = 0
    · simp [hz]
    have hu := natDegree_sub_le (A^3) R
    rw [hT,natDegree_mul hn hz,natDegree_pow,ha,hb] at hu
    omega
  have tt (i : ℕ) (hi : 5 < i) : T.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have aa (i : ℕ) (hi : 3 < i) : A.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have bb (i : ℕ) (hi : 4 < i) : B.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have rr (i : ℕ) (hi : 3 < i) : R.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [pow_succ,sq] at hT
  have e₃ := congrArg (fun p : Polynomial K => p.coeff 3) he
  have e₀ := congrArg (fun p : Polynomial K => p.coeff 0) he
  have q₉ := congrArg (fun p : Polynomial K => p.coeff 9) hT
  have q₆ := congrArg (fun p : Polynomial K => p.coeff 6) hT
  have q₃ := congrArg (fun p : Polynomial K => p.coeff 3) hT
  simp only [coeff_sub,coeff_ofNat_mul,coeff_C,coeff_product,coeff_derivative,Finset.sum_range_succ]
    at e₃ e₀ q₉ q₆ q₃
  norm_num at e₃ e₀ q₉ q₆ q₃
  simp (disch := decide) only [ha₁,ha₂,hb₀,hb₂,hb₃,hr,tt,aa,bb,rr,mul_zero,zero_mul,add_zero,
    zero_add,sub_zero] at e₃ e₀ q₉ q₆ q₃
  apply scalar (b := A.coeff 0) (e := B.coeff 1) (t := T.coeff 5) (u := T.coeff 2) hc
  · linear_combination e₃/3
  · linear_combination e₀
  · linear_combination q₉
  · linear_combination q₆
  · linear_combination q₃

theorem simple [IsAlgClosed K] {N : ℕ}
    (h : Chart (center z P) (center z Q) 3 4 3 7 1)
    (hp : border P = C α*f^3) (hq : border Q = C β*f^4)
    (hj : localJac (↑(3*3:ℕ)) (↑(4*3:ℕ)) P Q = MvPolynomial.C J*x K^((3+4)*3-7))
    (hz : f.rootMultiplicity z = 1) (hn : 31 ≤ N)
    (hv : Value (center z Q) ((center z P)^3) 4 N 14 v) :
    36*v*β^2*(eval z (derivative f))^2 = 7*(3*J/2)*α^2 := by
  obtain ⟨U,V,path,h',t⟩ := h.forced (a := 7) (b := 3) (by decide +kernel) (by decide) (by decide)
  have hj' : localJac (↑(3*3:ℕ)) (↑(4*3:ℕ)) (center z P) (center z Q) =
      MvPolynomial.C J*x K^((3+4)*3-7) := by
    rw [center,localJac_subst_y,hj]
    simp [y]
  have he := t.end_eqn (D := 3) (d := 2) (path.keep hj') (by decide) (by decide) (by decide)
  have ha := h'.first.column_degree t.ap t.bp t.first
  have hb := h'.second.column_degree t.ap t.bp t.second
  obtain ⟨R,hd,hr,hdv⟩ := (hv.power_path (by decide) path).power_leading
    (by decide) t.ap t.bp t.second t.first (by decide) (by omega) hb
  have h₀ := cubic (A := initialCol U 7 3 (3*1)) (B := initialCol V 7 3 (4*1)) ha hb
    (t.first.initial_gap t.coprime (by decide) (by decide))
    (t.first.initial_gap t.coprime (by decide) (by decide))
    (t.second.initial_gap t.coprime (by decide) (by decide))
    (t.second.initial_gap t.coprime (by decide) (by decide))
    (t.second.initial_gap t.coprime (by decide) (by decide))
    (L := 3*J/2) (by simpa using he) hd hr hdv
  obtain ⟨ha',hn'⟩ := TwoHundred.simple_top hp hz
  have hb' := (TwoHundred.simple_top hq hz).1
  change (border (center z P)).coeff (3*1) = _ at ha'
  change (border (center z Q)).coeff (4*1) = _ at hb'
  change 36*v*(initialCol V 7 3 (4*1)).coeff (4*1)^2 =
    7*(3*J/2)*(initialCol U 7 3 (3*1)).coeff (3*1)^2 at h₀
  rw [t.first.initial_top t.bp,t.second.initial_top t.bp,path.border_eq.1,path.border_eq.2,
    ha',hb'] at h₀
  apply mul_left_cancel₀ (pow_ne_zero 6 hn')
  linear_combination h₀

end J2.SixSplit
