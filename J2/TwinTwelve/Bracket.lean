module

public import J2.TwinTwelve.Return

/-! # The full quadratic Jacobian after reading back in the reciprocal coordinate -/

@[expose] public section
noncomputable section
namespace J2.TwinTwelve
open MvPolynomial Residue Cover OneForty TwoRoots Sixfold Sixfold.Last

variable {K : Type*} [Field K] {P Q H F G S U V L : Plane K} {a b c d u t r z J : K}
    {f : Polynomial K} {m n e k i j R : ℕ}

def word (t c d : K) := x K^3*y K-C t+C c*x K+C d*x K^2

def source (a t u c d : K) :=
  1+C (β a u)*x K+C (a^2)⁻¹*(x K*word t c d^2)

theorem bend_source (hp : Bound (axis 0) F 8) (hq : Bound (axis 0) G 12)
    (hj : jac F G = C J*offset a u) (t c d : K) :
    localJac 24 36 (bend t c d 8 F) (bend t c d 12 G) =
      C J*(x K^59+C (β a u)*x K^58+C (a^2)⁻¹*(x K^52*adjust₃ t c d^2)) := by
  have he := reindex_mixed (high₃ (m := 8) hp) (high₃ (m := 12) hq)
  have hm : -((-1:ℤ):Plane K)*y K*jac F G =
      monomial (idx 0 2) J + monomial (idx 0 1) (J*β a u) +
      monomial (idx 2 1) (J*(a^2)⁻¹) := by
    rw [hj,monomial_pair,monomial_pair,monomial_pair]
    simp only [offset,idx_left,idx_right,map_mul,Int.cast_neg,Int.cast_one]
    ring
  rw [hm,map_add,map_add,reindex_term,reindex_term,reindex_term] at he
  have he' : localJac 24 36 (reverse₃ 8 F) (reverse₃ 12 G) =
      C J*(x K^59+C (β a u)*x K^58+C (a^2)⁻¹*(x K^52*y K^2)) := by
    refine he.trans ?_
    simp only [wt_mixed,idx_left,idx_right]
    change C J*(x K^59*y K^0)+C (J*β a u)*(x K^58*y K^0)+
      C (J*(a^2)⁻¹)*(x K^52*y K^2) = _
    rw [map_mul,map_mul,pow_zero]
    ring
  have hv : pderiv 1 (adjust₃ t c d) = 1 := by simp [adjust₃,x,y]
  rw [bend,bend,localJac_subst_y,hv,mul_one,he']
  simp only [map_mul,map_add,map_pow,subst_x,subst_y,subst_C]

theorem reversed (m n : ℕ) (K : Type*) [Field K] :
    reindex (dir 1 0) n 1 (x K^m) = x K^(n-m) := by
  simpa only [dir_zero,dir_one,mul_one,mul_zero,add_zero,pow_zero,mul_one,map_one,one_mul,
    Int.toNat_sub,Int.toNat_natCast] using reindex_xy (dir 1 0) n m 0 (1:K)

theorem reverse_word (t c d : K) :
    reindex (dir 1 0) 3 1 (adjust₃ t c d) = word t c d := by
  have hy : reindex (dir 1 0) 3 1 (y K) = x K^3*y K := by
    simpa using reindex_xy (dir 1 0) 3 0 1 (1:K)
  rw [adjust₃,map_add,map_add,map_sub,hy,reindex_C_mul,reindex_C_mul,reindex_C_mul,
    show reindex (dir 1 0) 3 1 (x K^3) = 1 by simpa using reversed 3 3 K,
    show reindex (dir 1 0) 3 1 (x K^2) = x K by simpa using reversed 2 3 K,
    show reindex (dir 1 0) 3 1 (x K) = x K^2 by simpa using reversed 1 3 K,word,mul_one]

theorem read_source (hp : Bound (axis 0) F 8) (hq : Bound (axis 0) G 12)
    (hj : jac F G = C J*offset a u)
    (h₁ : Bound (dir 1 0) (bend t c d 8 F) 24)
    (h₂ : Bound (dir 1 0) (bend t c d 12 G) 36) :
    jac (readBack t c d 8 F) (readBack t c d 12 G) = C J*source a t u c d := by
  have hw : dir 1 0 = inward 0 (-1) := by funext i; simp [inward]
  have hA : Bound (dir 1 0) (adjust₃ t c d) 3 :=
    ((((bound_y K _).mono (by decide)).sub
      ((((bound_x K _).pow 3).C_mul _).mono (by decide))).add
      ((((bound_x K _).pow 2).C_mul _).mono (by decide))).add
      (((bound_x K _).C_mul _).mono (by decide))
  have hx : Bound (dir 1 0) (x K^52) 54 := ((bound_x K _).pow 52).mono (by decide)
  have hflip : reindex (dir 1 0) 60 1 (x K^52*adjust₃ t c d^2) =
      x K^2*word t c d^2 := by
    have hs := hx.reindex_mul (hA.pow 2) 1
    rw [hA.reindex_pow,show (↑(2:ℕ):ℤ)*3 = 6 by decide,reverse_word] at hs
    exact hs.trans (congrArg (· * word t c d^2) (reversed 52 54 K))
  rw [hw] at h₁ h₂
  have he := reindex_inward h₁ h₂ 24 36
  rw [bend_source hp hq hj,← hw] at he
  change localJac 0 0 (readBack _ _ _ 8 F) (readBack _ _ _ 12 G) =
      reindex (dir 1 0) 60 1 (((-1:ℤ):Plane K)*(C J*(_+_+_))) at he
  rw [Int.cast_neg,Int.cast_one,neg_one_mul,map_neg,reindex_C_mul,map_add,map_add,
    reindex_C_mul,reindex_C_mul,hflip,
    show reindex (dir 1 0) 60 1 (x K^59) = x K^1 from reversed 59 60 K,
    show reindex (dir 1 0) 60 1 (x K^58) = x K^2 from reversed 58 60 K] at he
  apply mul_left_cancel₀ (show x K ≠ 0 from X_ne_zero _)
  rw [jac,source]
  rw [localJac,radial,radial,Int.cast_zero] at he
  linear_combination -he

end J2.TwinTwelve
