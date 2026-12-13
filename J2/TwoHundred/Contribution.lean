module

public import J2.TwoHundred.Central

/-! # The residue of the simple (3,4) terminal block -/

@[expose] public section
noncomputable section
namespace J2.TwoHundred
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] {a b c l m t v L : K}
  {A B R f : Polynomial K} {P Q : Plane K} {z J α β : K}

theorem simple_scalar (hl : l ≠ 0)
    (h₄ : 8*a*m-6*l*b = 0) (h₂ : 2*a*b-12*l*c = 0) (h₀ : -4*a*c = L)
    (q₄ : m = l*t) (q₂ : b-v*l = a*t) : 24*v^3*l^4 = -L*m^2 := by
  have he : 3*l^2*v = a*m := by linear_combination -3*l*q₂-h₄/2+3*a*q₄
  have hf : 9*l^2*L = -8*a^3*m := by linear_combination -9*l^2*h₀+3*a*l*h₂+a^2*h₄
  apply mul_left_cancel₀ (pow_ne_zero 2 hl)
  have hh := congrArg (fun x : K => x^3) he
  linear_combination 8/9*hh+m^2/9*hf

theorem simple_angle (ha : A.natDegree = 3) (hb : B.natDegree = 4)
    (ha₀ : A.coeff 0 = 0) (ha₂ : A.coeff 2 = 0)
    (hb₁ : B.coeff 1 = 0) (hb₃ : B.coeff 3 = 0)
    (he : 3*A*derivative B-4*derivative A*B = C L)
    (hd : R.degree < 3) (hr : R.coeff 2 = v*A.coeff 3) (hdv : A ∣ B-R) :
    24*v^3*A.coeff 3^4 = -L*B.coeff 4^2 := by
  obtain ⟨T,hT⟩ := hdv
  have hn : A ≠ 0 := by rintro rfl; rw [natDegree_zero] at ha; contradiction
  have h₃ : A.coeff 3 ≠ 0 := by
    rw [← ha,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hn
  have hR : R.natDegree < 3 := by
    by_cases hz : R = 0
    · simp [hz]
    exact (natDegree_lt_iff_degree_lt hz).mpr hd
  have ht : T.natDegree ≤ 1 := by
    by_cases hz : T = 0
    · simp [hz]
    have hu := natDegree_sub_le B R
    rw [hT,natDegree_mul hn hz,ha,hb] at hu
    omega
  have ht' (i : ℕ) (hi : 1 < i) : T.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (ht.trans_lt hi)
  have a₄ : A.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have a₅ : A.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have b₅ : B.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have r₄ : R.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have e₄ := congrArg (fun p : Polynomial K => p.coeff 4) he
  have e₂ := congrArg (fun p : Polynomial K => p.coeff 2) he
  have e₀ := congrArg (fun p : Polynomial K => p.coeff 0) he
  have q₄ := congrArg (fun p : Polynomial K => p.coeff 4) hT
  have q₂ := congrArg (fun p : Polynomial K => p.coeff 2) hT
  simp only [coeff_sub,coeff_ofNat_mul,coeff_C,coeff_product,coeff_derivative,Finset.sum_range_succ]
    at e₄ e₂ e₀ q₄ q₂
  norm_num [ha₀,ha₂,hb₁,hb₃,hr,a₄,a₅,b₅,r₄,ht'] at e₄ e₂ e₀ q₄ q₂
  apply simple_scalar (a := A.coeff 1) (b := B.coeff 2) (c := B.coeff 0) (t := T.coeff 1) h₃
  · linear_combination e₄
  · linear_combination e₂
  · linear_combination e₀
  · linear_combination q₄
  · linear_combination q₂

omit [CharZero K] in
theorem simple_top {r : ℕ} (hp : border P = C α*f^r) (hz : f.rootMultiplicity z = 1) :
    (border (center z P)).coeff r = α*(eval z (derivative f))^r ∧
    eval z (derivative f) ≠ 0 := by
  have hn : f ≠ 0 := by rintro rfl; simp at hz
  obtain ⟨g,hg,hn'⟩ := order_factor hn z
  rw [hz,pow_one] at hg
  have he : eval z (derivative f) = g.eval z := by
    rw [hg,derivative_mul,derivative_X_sub_C]
    simp
  rw [he]
  refine ⟨?_,hn'⟩
  have hx := coeff_X_pow_mul ((g.comp (X+C z))^r) r 0
  rw [zero_add] at hx
  rw [border_center,hp,mul_comp,C_comp,coeff_C_mul,hg,pow_comp,mul_comp,
    sub_comp,X_comp,C_comp,add_sub_cancel_right,mul_pow,hx,coeff_zero_eq_eval_zero,
    eval_pow,eval_comp,eval_add,eval_X,eval_C,zero_add]

theorem contribution [IsAlgClosed K] (h : Chart (center z P) (center z Q) 3 4 2 5 1)
    (hp : border P = C α*f^3) (hq : border Q = C β*f^4)
    (hj : localJac (↑(3*2:ℕ)) (↑(4*2:ℕ)) P Q = MvPolynomial.C J*x K^((3+4)*2-5))
    (hz : f.rootMultiplicity z = 1) (hv : Value (center z P) (center z Q) 3 160 3 v) :
    24*α^4*v^3*(eval z (derivative f))^4 = -(2*J)*β^2 := by
  obtain ⟨U,V,path,h',t⟩ := single h
  have hj' : localJac (↑(3*2:ℕ)) (↑(4*2:ℕ)) (center z P) (center z Q) =
      MvPolynomial.C J*x K^((3+4)*2-5) := by
    rw [center,localJac_subst_y,hj]
    simp [y]
  have he := t.end_eqn (D := 2) (d := 1) (path.keep hj') (by decide) (by decide) (by decide)
  have ha := h'.first.column_degree t.ap t.bp t.first
  have hb := h'.second.column_degree t.ap t.bp t.second
  obtain ⟨R,hd,hr,hdv⟩ := (hv.shifts (by decide) path).leading (n := 4*1)
    (by decide) t.ap t.bp t.first t.second (by decide) (by decide) ha
  have h₀ := simple_angle (A := initialCol U 3 2 (3*1)) (B := initialCol V 3 2 (4*1)) ha hb
    (t.first.initial_gap t.coprime (by decide) (by decide))
    (t.first.initial_gap t.coprime (by decide) (by decide))
    (t.second.initial_gap t.coprime (by decide) (by decide))
    (t.second.initial_gap t.coprime (by decide) (by decide))
    (L := 2*J) (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using he) hd hr hdv
  obtain ⟨ha',hn⟩ := simple_top hp hz
  have hb' := (simple_top hq hz).1
  change (border (center z P)).coeff (3*1) = _ at ha'
  change (border (center z Q)).coeff (4*1) = _ at hb'
  change 24*v^3*(initialCol U 3 2 (3*1)).coeff (3*1)^4 =
    -(2*J)*(initialCol V 3 2 (4*1)).coeff (4*1)^2 at h₀
  rw [t.first.initial_top t.bp,t.second.initial_top t.bp,path.border_eq.1,path.border_eq.2,
    ha',hb'] at h₀
  apply mul_left_cancel₀ (pow_ne_zero 8 hn)
  linear_combination h₀

end J2.TwoHundred
