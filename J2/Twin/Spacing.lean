module

public import J2.Twin.Match

/-! # Recovering the ninth coefficient from a scaled clock -/

@[expose] public section
noncomputable section
namespace J2.Twin
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {f A S : Polynomial K} {J c z w p l : K}

theorem Row.ninth (h : Row f A J) (hf : f.Monic) (hd : f.natDegree = 5)
    (hz : f.rootMultiplicity z = 3) (hs : 4*derivative f*S-5*f*derivative S = C c*f)
    (ht : S.natDegree ≤ 4) : c*A.coeff 9 = -J*S.coeff 4 := by
  have hr : RowRel 5 9 f (C c*A- C (-J)*(f*S)) := by
    unfold RowRel
    rw [map_sub,derivative_mul,derivative_C,derivative_mul,derivative_C,derivative_mul,
      map_neg]
    norm_num
    unfold Row at h
    linear_combination C c*h - C J*f*hs
  have he : C c*A = C (-J)*(f*S) := by
    by_contra hn
    have := hr.orders (by decide) hf.ne_zero (sub_ne_zero.mpr hn) (by omega) z
    rw [hz] at this
    omega
  have hh := congrArg (fun F : Polynomial K => F.coeff 9) he
  rw [coeff_C_mul,coeff_C_mul,show 9 = 5+4 from rfl,coeff_mul_add_eq_of_natDegree_le hd.le ht,
    ← hd,hf.coeff_natDegree,one_mul,hd] at hh
  exact hh

omit [CharZero K] in
theorem left_clock (h : 3*l^2-7*l*z+7*z^2 = 0) (he : f = X^1*(X-C l)^1*(X-C z)^3) :
    ∃ S, 4*derivative f*S-5*f*derivative S = C (3*l^4)*f ∧
      S.natDegree ≤ 4 ∧ S.coeff 4 = 7*l-14*z := by
  let H := X*(X-C l)*(X-C z)
  let a := 7*l-14*z
  let b := 7*l*(z-l)
  refine ⟨H*(C a*X+C b),?_,?_⟩
  · have hh := congrArg C h
    rw [he]
    simp only [H,a,b,map_sub,map_mul,map_pow,map_ofNat,map_add,derivative_mul,
      derivative_X,derivative_C,derivative_pow]
    simp only [map_sub,map_mul,map_pow,map_ofNat,map_add,map_zero] at hh
    norm_num [map_ofNat]
    linear_combination -X*(X-C l)*(X-C z)^3*((C l)^2-14*C l*X+14*X^2)*hh
  have hm : H.Monic := (monic_X.mul (monic_X_sub_C l)).mul (monic_X_sub_C z)
  have hd : H.natDegree = 3 := by
    unfold H
    rw [(monic_X.mul (monic_X_sub_C l)).natDegree_mul (monic_X_sub_C z),
      monic_X.natDegree_mul (monic_X_sub_C l),natDegree_X,natDegree_X_sub_C,natDegree_X_sub_C]
  have hc : (C a*X+C b).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans natDegree_X.le) (by simp)
  refine ⟨natDegree_mul_le.trans (by omega),?_⟩
  rw [show 4 = 3+1 from rfl,coeff_mul_add_eq_of_natDegree_le hd.le hc,← hd,
    hm.coeff_natDegree]
  simp [a]

omit [CharZero K] in
theorem right_clock (he : f = (X-C p)^2*(X-C w)^3) :
    ∃ S, 4*derivative f*S-5*f*derivative S = C (21*(w-p)^3)*f ∧
      S.natDegree ≤ 4 ∧ S.coeff 4 = -25 := by
  let Y := X-C p
  let D := w-p
  let H := C (7*D^3)*Y-C (42*D^2)*Y^2+C (60*D)*Y^3
  refine ⟨H-C 25*Y^4,?_,?_⟩
  · have hh : f = Y^2*(Y-C D)^3 := by rw [he]; simp [D,Y]
    rw [hh,show w-p = D from rfl]
    simp only [H,map_mul,map_pow,map_ofNat,derivative_add,derivative_sub,derivative_mul,
      derivative_pow,derivative_C,show derivative Y = 1 by simp [Y]]
    norm_num [map_ofNat]; ring
  have hd : Y.natDegree = 1 := natDegree_X_sub_C p
  have hh : H.natDegree ≤ 3 := by
    apply natDegree_add_le_of_degree_le
    · apply (natDegree_sub_le _ _).trans; apply max_le
      · exact (natDegree_C_mul_le _ _).trans (by omega)
      · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_pow,hd]; decide)
    · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_pow,hd])
  refine ⟨(natDegree_sub_le _ _).trans (max_le (by omega) ((natDegree_C_mul_le _ _).trans (by rw [natDegree_pow,hd]))),?_⟩
  have hx := ((monic_X_sub_C p).pow 4).coeff_natDegree
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at hx
  rw [coeff_sub,coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by omega : H.natDegree < 4),hx]
  ring

end J2.Twin
