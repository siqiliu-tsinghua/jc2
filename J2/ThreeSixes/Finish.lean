module

public import J2.ThreeSixes.Residual

/-! # Exclusion of one, two or three sixfold centers at degree 330 -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixes
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] {P Q R U V W A B H S T G D E L : Plane K}
    {f g p q : K[X]} {z w t d a b c j J r s v γ : K} {i k m n l : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

variable [IsAlgClosed K]

/-- The nonzero coefficient on the second face also excludes zero shift. -/
theorem no_cube (ha : a ≠ 0) (hc : c ≠ 0)
    (he : g^3 = C a*(X+C b)^4*X^2+C c*(X+C b)^3) : False := by
  by_cases hb : b = 0
  · subst b
    obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (-c/a) (by decide : 0 < 3)
    have hr : a*w^3 = -c := by rw [hw,mul_div_cancel₀ _ ha]
    have hn : w ≠ 0 := by intro h; simp [h,hc] at hr
    have hz : g.eval w = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 3)
      rw [← eval_pow,he]
      simp only [eval_add,eval_pow,eval_C,eval_mul,eval_X,add_zero]
      linear_combination w^3*hr
    have hh := congrArg (fun f : K[X] => (derivative f).eval w) he
    norm_num [derivative_mul,derivative_pow,hz] at hh
    apply mul_ne_zero (mul_ne_zero (show (3:K) ≠ 0 by norm_num) hc) (pow_ne_zero 2 hn)
    linear_combination hh+6*w^2*hr
  exact FourSix.shifted_cube ha hb he

theorem Frame.impossible (h : Frame P Q f J z a d) : False := by
  obtain ⟨P,Q,E,c,hf,he,hn,ho⟩ := h.normalize
  obtain ⟨R,D,L,hr⟩ := reduce hf he
  obtain ⟨rfl,rfl,b,hb,rfl⟩ := hr.centers hf hn ho
  obtain ⟨U,T,w,r,s,hu,ht,hp,hq,hp',hq'⟩ := hf.second_layer he hn ho
  have hv : zoom 2 1 (MvPolynomial.C b*y K^2) = x K^4*(MvPolynomial.C b*y K^2) := by
    simp [zoom];ring
  obtain ⟨g,hg⟩ := hr.cube (by decide : 8+4 ≤ 6+6) (by decide) hp hv hq
  apply no_cube (g := g) (a := -16*r*b) (c := 64*s) (b := w)
    (mul_ne_zero (mul_ne_zero (by norm_num) hu) hb) (mul_ne_zero (by norm_num) ht)
  rw [hg,hp',hq']
  simp [map_ofNat];ring

theorem branch (h : Branch P Q H z 110 2 3 90 20 5 1 10 4 6) : False := by
  obtain ⟨_,_,_,_,_,_,hf⟩ := enter h
  exact hf.impossible

end J2.ThreeSixes
