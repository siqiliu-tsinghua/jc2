module

public import J2.Split360.Nine.Quotient

/-! # The sixth root along the two conjugate branches -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}
open GD (Agree)


def binomial (b : K) : K[X] :=
  let Y := C (b^2)*X^2
  16-40*Y+30*Y^2-5*Y^3

theorem binomial_low (b : K) : Agree 7 (binomial b^2) (16^2*quad b^5) := by
  let Y := C (b^2)*X^2
  have hd : X^7 ∣ Y^4 := by
    rw [show Y^4=C (b^2)^4*X^(2*4) by rw [pow_mul];exact mul_pow ..]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide)) _
  unfold Agree
  convert hd.mul_right (20-44*Y+25*Y^2) using 1
  dsimp only [Y,quad,binomial]
  ring

theorem agree_square (h : Agree n (f^2) (g^2)) (he : f.eval 0+g.eval 0 ≠ 0) :
    Agree n f g := by
  rw [GD.Agree,sq_sub_sq] at h
  have hc : IsCoprime X (f+g) := by
    simpa using coprime_linear (v:=f+g) (z:=0) (by rw [eval_add];exact he)
  exact hc.pow_left.dvd_of_dvd_mul_left h

theorem binomial_six (b : K) : (binomial b).coeff 6= -5*b^6 := by
  unfold binomial
  dsimp only
  simp only [coeff_sub,coeff_add,coeff_ofNat_mul,mul_pow,← pow_mul,coeff_C_mul,
    coeff_X_pow,← map_pow]
  norm_num [show (16:K[X]).coeff 6=0 by simp]


variable [CharZero K]

theorem Angle.six (h : Angle P b) : (rowAt 6 P 0).coeff 6 ≠ 0 := by
  have hs : Agree 7 (16*rowAt 6 P 0) (binomial b) := by
    apply agree_square
    · rw [mul_pow]
      exact ((GD.Agree.refl _).mul (h.square.lower (by decide))).trans (binomial_low b).symm
    norm_num [binomial,rowAt_unit h.monic]
  have he := hs.coeff (by decide : 6<7)
  rw [coeff_ofNat_mul,binomial_six] at he
  intro hn
  rw [hn,mul_zero] at he
  exact mul_ne_zero (by norm_num : (-5:K)≠0) (pow_ne_zero _ h.nz) he.symm

omit [CharZero K] in
theorem scaled_square (h : Agree 18 (f^2) (quad b^5)) (z : K) :
    Agree 18 ((f.comp (C z*X))^2) (quad (b*z)^5) := by
  have hh : Agree 18 ((f^2).comp (C z*X)) ((quad b^5).comp (C z*X)) := by
    apply GD.Agree.of_coeff
    intro i hi
    rw [comp_C_mul_X_coeff,comp_C_mul_X_coeff,h.coeff hi]
  rw [pow_comp,pow_comp,quad,sub_comp,one_comp,mul_comp,C_comp,pow_comp,X_comp,
    mul_pow,← map_pow,← mul_assoc,← map_mul,← mul_pow] at hh
  exact hh

theorem Angle.compare (h : Angle P b) (h' : Angle Q c) (hi : 2*i < 18) :
    (rowAt 6 Q 0).coeff (2*i)=(rowAt 6 P 0).coeff (2*i)*((c/b)^2)^i := by
  have hd := scaled_square h.square (c/b)
  rw [mul_div_cancel₀ _ h.nz] at hd
  have ht := agree_power (m:=2) (by decide)
    (by simp [rowAt_unit h.monic]) (rowAt_unit h'.monic 6) (hd.trans h'.square.symm)
  rw [← ht.coeff hi,comp_C_mul_X_coeff,pow_mul]

end J2.Split360.Nine
