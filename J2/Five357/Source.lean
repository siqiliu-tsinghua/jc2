module

public import J2.Five357.Weight

/-! # The source under quadratic inversion -/

@[expose] public section
noncomputable section
namespace J2.Five357
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q A B : Plane K} {δ J : K} {E F : ℕ}

private theorem dx_disc (δ : K) : pderiv 0 (disc δ) = 0 := by
  simp [disc,y]

private theorem dx_disc_pow (δ : K) (E : ℕ) : pderiv 0 (disc δ^E) = 0 := by
  simp [dx_disc]

private theorem push_radial (h : disc δ^E*A = push δ P) :
    disc δ^E*radial E A = push δ (radial E P) := by
  have hd := congrArg (pderiv 0) h
  rw [pderiv_mul,dx_disc_pow,push,pderiv_subst,pderiv_mul,dx_disc,
    x,y,pderiv_X_self,pderiv_X_of_ne (by decide : (1:Fin 2) ≠ 0)] at hd
  rw [radial,radial,map_sub,map_mul,map_mul,map_intCast,← h,push,subst_x,x,y]
  linear_combination -MvPolynomial.X 0 * hd

private theorem push_deriv (h : disc δ^E*A = push δ P) :
    disc δ^(E+1)*pderiv 1 A =
      disc δ*push δ (pderiv 1 P)-pderiv 1 (disc δ)*push δ (radial E P) := by
  have hd := congrArg (pderiv 1) h
  rw [pderiv_mul,push,pderiv_subst,pderiv_mul,x,y,pderiv_X_self,
    pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1)] at hd
  rw [radial,map_sub,map_mul,map_mul,map_intCast,← h,Int.cast_natCast,pow_succ,
    push,subst_x,x,y]
  linear_combination disc δ*hd - A*scaled_diff_pow (disc δ) 1 E

private theorem push_bracket (h : disc δ^E*A = push δ P) (g : disc δ^F*B = push δ Q) :
    disc δ^(E+F)*localJac E F A B = push δ (localJac E F P Q) := by
  apply mul_left_cancel₀ (disc_ne δ)
  rw [localJac,localJac,map_sub,map_mul,map_mul]
  calc
    _ = disc δ^E*radial E A*(disc δ^(F+1)*pderiv 1 B) -
        disc δ^(E+1)*pderiv 1 A*(disc δ^F*radial F B) := by rw [pow_add,pow_succ,pow_succ]; ring
    _ = _ := by rw [push_radial h,push_radial g,push_deriv h,push_deriv g]; ring

theorem Pull.scaled {m n : ℕ} (h : Pull E δ P A) (g : Pull F δ Q B)
    (he : E+F = m+n+1)
    (hi : localJac E F (invert 1 (2*E) P) (invert 1 (2*F) Q) = C J*x K^(E+F+n)) :
    localJac E F A B = C J*x K^m*quad δ^n := by
  have hh := push_bracket (E := E) (F := F) h g
  change disc δ^(E+F)*localJac E F (line K A) (line K B) =
    push δ (localJac E F (invert 1 (2*E) P) (invert 1 (2*F) Q)) at hh
  rw [hi,line,localJac_subst_y,pderiv_mul,push,map_mul,map_pow,subst_x,subst_C,mul_pow,
    x,y,pderiv_X_self,pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1)] at hh
  apply line_injective
  apply mul_left_cancel₀ (pow_ne_zero (E+F) (disc_ne δ))
  apply mul_right_cancel₀ (X_ne_zero (0:Fin 2))
  rw [map_mul,map_mul,map_pow,map_pow,line_quad,line,subst_x,subst_C,x,y]
  simp only [he,pow_add] at hh
  rw [he,pow_add,pow_add,mul_pow,← pow_mul,two_mul,pow_add]
  linear_combination hh

theorem Pull.source (h : Pull 21 δ P A) (g : Pull 51 δ Q B)
    (hp : Bound (dir 1 1) P 42) (hq : Bound (dir 1 1) Q 102)
    (hj : localJac 21 51 P Q = C J*x K^70) :
    localJac 21 51 A B = C (-J)*x K^70*quad δ := by
  have hi : localJac 21 51 (invert 1 42 P) (invert 1 102 Q) = C (-J)*x K^73 := by
    have hw : dir 1 1 = inward (-1) (-1) := by funext i; simp [inward]
    rw [hw] at hp hq
    have ht := inward_source hp hq hj
    rw [← hw,Int.cast_neg,Int.cast_one,neg_one_mul J] at ht
    exact ht
  simpa only [pow_one,Nat.cast_ofNat] using h.scaled g (m:=70) (n:=1) rfl hi

end J2.Five357
