module

public import J2.ThreeEightyFour.HalfOrdinary

/-! # The remaining square factors and the reduced contradiction -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Half
open Polynomial Good

variable {K : Type*} [Field K] [CharP K 19]
    {f g l A B U V T : K[X]} {a b c d u v : K}

theorem product_slope (a c : K) :
    slope (linear c*linear a^2) = 3*linear a*linear (13*a+7*c) := by
  simp only [slope,linear,derivative_mul,derivative_pow,derivative_X,
    derivative_one,derivative_C,C_eq_natCast,map_add,map_mul,map_ofNat]
  norm_num
  linear_combination -((1+C a*X)*X*(2*C a+C c))*(char_poly (K := K))

omit [CharP K 19] in
theorem pair_lin (b c : K) : linear b*linear c = quad (b+c) (b*c) := by
  simp only [quad,linear,map_mul,map_add]
  ring

variable [IsAlgClosed K]

theorem Cubics.split (q : Cubics f g l A B) (hf : f = A^7*T) (ht : T.coeff 0 = 1)
    (hd : 2*A.natDegree+3*T.natDegree ≤ 12) (h₁ : B = linear c*linear a^2)
    (h₂ : T = linear c*linear b^2) (bad : Bad (A^13*T^10)) : False := by
  have he := short_seventh (J := linear (13*a+7*c)) q hf ht h₁ h₂
    (by rw [h₁,product_slope]) (unit_origin_mul (linear_zero _) (linear_zero _))
  rw [pair_lin] at he
  obtain ⟨d,ha⟩ := q.shift
  rw [h₁] at ha
  by_cases hb : b = 0
  · subst b
    rw [zero_add,zero_mul] at he
    have hh : T = linear c := by rw [h₂]; simp [linear]
    rw [mul_comm (linear c)] at ha
    obtain ⟨u,v,w⟩ := test1 ha hh he bad
    apply q.live
    rw [hf,ha,hh,u,v,w]
    simp [linear]
  by_cases hc : c = 0
  · subst c
    rw [mul_zero,add_zero,show b*(13*a) = 13*(a*b) by ring] at he
    have hh : T = linear b^2 := by rw [h₂]; simp [linear]
    have ha' : A = linear a^2+C d*X^3 := by rw [ha]; simp [linear]
    obtain ⟨u,v,w⟩ := test2 ha' hh he bad
    exact hb v
  rw [h₂,natDegree_mul (linear_ne _) (pow_ne_zero _ (linear_ne _)),
    natDegree_pow,degree_linear hb,degree_linear hc] at hd
  have hlin := as_linear q.a0 (by omega)
  have hn : (A^11*T^7).natDegree < 38 := by
    apply lt_of_le_of_lt (natDegree_mul_le ..)
    rw [natDegree_pow,natDegree_pow]
    have ht₃ : T.natDegree = 3 := by
      rw [h₂,natDegree_mul (linear_ne _) (pow_ne_zero _ (linear_ne _)),
        natDegree_pow,degree_linear hb,degree_linear hc]
    omega
  have hj := (read he).2
  rw [coeff_eq_zero_of_natDegree_lt hn] at hj
  have hk := (mul_eq_zero.mp (eq_zero_of_pow_eq_zero hj.symm)).resolve_left hb
  have hA : A.coeff 1 = 2*a+c := by
    have hx : A = top (2*a+c) (a^2+2*a*c) (a^2*c+d) := by
      rw [ha]
      simp only [linear,top,quad,map_pow,map_add,map_mul,map_ofNat]
      ring
    exact (congrArg (fun p : K[X] => p.coeff 1) hx).trans (coeffs _ _ _).2.1
  have hv : c = 6*A.coeff 1 := by
    rw [hA]
    have hu : (19 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 19
    linear_combination 2*hk-(2*a+c)*hu
  rw [hk,add_zero,mul_zero] at he
  rw [hv] at h₂
  exact hb (test4 hlin h₂ he bad).2

theorem Cubics.not_bad (q : Cubics f g l A B) (bad : Bad (f^10)) : False := by
  rcases q.factors with ⟨_,_,ha,hf,ht,dt⟩|⟨T,ht,hf,hd,_,hs⟩
  · exact q.cube ha hf ht dt bad
  have ha := bad.drop (T := A^13*T^10) (U := A^3) (by rw [hf]; ring)
    (unit_origin_pow q.a0 _)
  rcases hs with rfl|⟨a,b,c,h₁,h₂⟩
  · exact q.ordinary hf hd ha
  exact q.split hf ht hd h₁ h₂ ha

theorem Model.not_bad (h : Model f g l) (bad : Bad (f^10)) : False := by
  obtain ⟨_,_,q⟩ := h.cubics
  exact q.not_bad bad

end J2.ThreeEightyFour.Half
