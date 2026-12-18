module

public import J2.Fourteen360.Terminal

/-! # The source under quadratic inversion with excess three -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open MvPolynomial Residue Cluster
open Five357 (disc quad line push Pull)

variable {K : Type*} [Field K] {P Q A B M N : Plane K} {J δ c : K} {n : ℕ}

open Five357 (line_injective disc_ne line_quad)
variable {E F : ℕ}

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

private theorem pull_source (h : Pull 24 δ P A) (g : Pull 40 δ Q B)
    (hp : Bound (dir 1 1) P 48) (hq : Bound (dir 1 1) Q 80)
    (hj : localJac 24 40 P Q = C J*x K^61) :
    localJac 24 40 A B = C (-J)*x K^61*quad δ^2 := by
  have hi : localJac 24 40 (invert 1 48 P) (invert 1 80 Q) = C (-J)*x K^66 := by
    have hw : dir 1 1 = inward (-1) (-1) := by funext i; simp [inward]
    rw [hw] at hp hq
    have ht := inward_source hp hq hj
    rw [← hw,Int.cast_neg,Int.cast_one,neg_one_mul J] at ht
    exact ht
  have hh := push_bracket (E := 24) (F := 40) h g
  change disc δ^(24+40)*localJac 24 40 (line K A) (line K B) =
    push δ (localJac 24 40 (invert 1 48 P) (invert 1 80 Q)) at hh
  rw [hi,Five357.line,localJac_subst_y,pderiv_mul,push,map_mul,map_pow,subst_x,subst_C,mul_pow,
    x,y,pderiv_X_self,pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1)] at hh
  apply line_injective
  apply mul_left_cancel₀ (pow_ne_zero (24+40) (disc_ne δ))
  apply mul_right_cancel₀ (X_ne_zero (0:Fin 2))
  rw [map_mul,map_mul,map_pow,map_pow,line_quad,Five357.line,subst_x,subst_C,x,y]
  linear_combination hh


private theorem output_quad (δ : K) : Bound (dir 1 1) (quad δ) 2 ∧
    reindex (dir 1 1) 2 1 (quad δ) = disc δ := by
  have hx := bound_x K (dir 1 1)
  have hy := bound_y K (dir 1 1)
  have hz := hy.sub (hx.C_mul δ)
  have hx' : reindex (dir 1 1) 1 1 (x K) = 1 := by
    simpa using reindex_xy (dir 1 1) 1 1 0 (1:K)
  have hy' : reindex (dir 1 1) 1 1 (y K) = y K := by
    simpa using reindex_xy (dir 1 1) 1 0 1 (1:K)
  refine ⟨hy.mul hz,?_⟩
  change reindex (dir 1 1) (dir 1 1 1+dir 1 1 1) 1 (y K*(y K-C δ*x K)) = _
  rw [hy.reindex_mul hz,dir_one,hy',map_sub,reindex_C_mul,hx',hy',mul_one]
  rfl

theorem Inverted.source (h : Inverted 3 P δ A) (g : Inverted 5 Q δ B)
    (hj : localJac 24 40 P Q = C J*x K^61) :
    localJac 3 5 (output 3 A) (output 5 B) = C J * x K^6 * disc δ^2 := by
  have h₁ : Bound (inward (-1) (-1)) A 27 := h.degree
  have h₂ : Bound (inward (-1) (-1)) B 45 := g.degree
  have ht := reindex_inward h₁ h₂ 24 40
  have hs := pull_source h.pull g.pull h.box.degree g.box.degree hj
  change localJac 3 5 (output 3 A) (output 5 B) =
    reindex (dir 1 1) 71 1 ((_ : Plane K)*localJac 24 40 A B) at ht
  rw [ht,hs,Int.cast_neg,Int.cast_one,map_neg,neg_one_mul,neg_mul,neg_mul,neg_neg]
  have hx : Bound (dir 1 1) (C J*x K^61) 67 :=
    (((bound_x K _).pow _).C_mul _).mono (by decide)
  obtain ⟨hb,he⟩ := output_quad δ
  rw [show (71:ℤ) = 67+↑(2:ℕ)*2 by decide,hx.reindex_mul (hb.pow 2),hb.reindex_pow,he]
  congr 1
  simpa using reindex_xy (dir 1 1) 67 61 0 J

end J2.Fourteen360
