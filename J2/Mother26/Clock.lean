module

public import J2.Mother26.Radial
public import J2.Mother26.Angle.Bivariate

/-! # The mother parameter of the 11 + 1 + 1 configuration

After translating the squared root to zero, write the remaining quadratic
as a scalar times 1+(x−1)w+(y−x+1)w². The last two coefficient
equations are quadratic in y. Their resultant gives the degree-ten clock. -/

@[expose] public section
noncomputable section
namespace J2.Mother26
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {g M T : Polynomial K}
    {x y a b c d e f m j : K}

def tail (m x y : K) (w : Polynomial K) :=
  C m * (1 + C (x-1)*w + C (y-x+1)*w^2)

structure Mother (g : Polynomial K) (m x y : K) : Prop where
  unit : m ≠ 0
  column : g = (X^2-1)^11*tail m x y (X^2-1)
  clock : Check.Horner.val x Angle.clock = 0

private theorem as_tail (hm : M.eval 1 ≠ 0) (hd : M.natDegree = 2) :
    ∃ x y, M = tail (M.eval 1) x y (X-1) := by
  obtain ⟨a,b,c,he⟩ : ∃ a b c : K, M = C a + C b*X + C c*X^2 := by
    refine ⟨M.coeff 0,M.coeff 1,M.coeff 2,?_⟩
    simpa [Finset.sum_range_succ] using M.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
  let x := 1+(b+2*c)/M.eval 1
  refine ⟨x,x-1+c/M.eval 1,?_⟩
  have ha : M.eval 1 = a+b+c := by rw [he]; simp
  have hb : M.eval 1 * (x-1) = b+2*c := by
    rw [show x-1 = (b+2*c)/M.eval 1 by unfold x; ring,mul_div_cancel₀ _ hm]
  have hc : M.eval 1 * (x-1+c/M.eval 1-x+1) = c := by
    rw [show x-1+c/M.eval 1-x+1 = c/M.eval 1 by ring,mul_div_cancel₀ _ hm]
  rw [tail,mul_add,mul_add,mul_one,← mul_assoc,← map_mul,hb,← mul_assoc (C (M.eval 1)),
    ← map_mul,hc,ha,he,map_add,map_add,map_add,map_mul,map_ofNat]
  ring

private theorem as_cubic (hd : T.natDegree ≤ 3) :
    ∃ a b c d : K, T = C a + C b*(X-1) + C c*(X-1)^2 + C d*(X-1)^3 := by
  obtain ⟨a,b,c,d,he⟩ : ∃ a b c d : K, T = C a + C b*X + C c*X^2 + C d*X^3 := by
    refine ⟨T.coeff 0,T.coeff 1,T.coeff 2,T.coeff 3,?_⟩
    simpa [Finset.sum_range_succ] using T.as_sum_range_C_mul_X_pow' (n := 4) (by omega)
  refine ⟨a+b+c+d,b+2*c+3*d,c+3*d,d,?_⟩
  simp only [he,map_add,map_mul,map_ofNat]
  ring

private def rows (x y a b c d : K) : Polynomial K :=
  C (9*a) + C (7*b+8*x*a)*X + C (5*c+6*x*b+7*y*a)*X^2 +
  C (3*d+4*x*c+5*y*b+6*(y-x+1)*a)*X^3 +
  C (2*x*d+3*y*c+4*(y-x+1)*b)*X^4 + C (y*d+2*(y-x+1)*c)*X^5

set_option maxHeartbeats 900000 in
private theorem read_rows (ht : T = C a + C b*(X-1) + C c*(X-1)^2 + C d*(X-1)^3)
    (he : radialEquation (tail m x y (X-1)) T = 1) :
    rows x y (1890*m*a) (1890*m*b) (1890*m*c) (1890*m*d) = 315 := by
  have hf := congrArg (compRingHom (X+1)) he
  simp only [radialEquation,tail,ht,derivative_mul,derivative_pow,
    derivative_C,derivative_X,derivative_one,map_add,map_sub,map_mul,map_pow,map_zero,
    map_ofNat,map_one] at hf
  norm_num [map_ofNat] at hf
  simp only [rows,map_add,map_mul,map_sub,map_one,map_ofNat]
  linear_combination 315*hf

private theorem resultant (hp : a*y^2+b*y+c = 0) (hq : d*y^2+e*y+f = 0) :
    (a*f-d*c)^2 - (a*e-d*b)*(b*f-e*c) = 0 := by
  rw [show c = -(a*y^2+b*y) by linear_combination hp,
    show f = -(d*y^2+e*y) by linear_combination hq]
  ring

variable [CharZero K]

set_option maxHeartbeats 850000 in
private theorem parameter_root (he : rows x y a b c d = 315) :
    Check.Horner.val x Angle.clock = 0 := by
  have h₀ := congrArg (fun p => coeff p 0) he
  have h₁ := congrArg (fun p => coeff p 1) he
  have h₂ := congrArg (fun p => coeff p 2) he
  have h₃ := congrArg (fun p => coeff p 3) he
  have h₄ := congrArg (fun p => coeff p 4) he
  have h₅ := congrArg (fun p => coeff p 5) he
  simp only [rows,coeff_add,coeff_C_mul,coeff_X,coeff_C] at h₀ h₁ h₂ h₃ h₄ h₅
  norm_num at h₀ h₁ h₂ h₃ h₄ h₅
  have ha : a = 35 := by
    apply mul_left_cancel₀ (show (9:K) ≠ 0 by norm_num)
    linear_combination h₀
  subst a
  have hb : b = -40*x := by
    apply mul_left_cancel₀ (show (7:K) ≠ 0 by norm_num)
    linear_combination h₁
  subst b
  have hc : c = 48*x^2-49*y := by
    apply mul_left_cancel₀ (show (5:K) ≠ 0 by norm_num)
    linear_combination h₂
  subst c
  have hd : d = -2*(32*x^3-66*x*y-35*x+35*y+35) := by
    apply mul_left_cancel₀ (show (3:K) ≠ 0 by norm_num)
    linear_combination h₃
  subst d
  have hp : 147*y^2+(300*x-408*x^2)*y+(300*x-300*x^2+128*x^4) = 0 := by
    linear_combination -h₄
  have hq : (42-33*x)*y^2+(42-42*x-24*x^2+16*x^3)*y+(24*x^3-24*x^2) = 0 := by
    apply mul_left_cancel₀ (show (4:K) ≠ 0 by norm_num)
    linear_combination -h₅
  apply mul_left_cancel₀ (show (1200:K) ≠ 0 by norm_num)
  simp only [Check.Horner.val,Angle.clock,Int.cast_neg,Int.cast_ofNat,Int.cast_zero]
  linear_combination -(resultant hp hq)

theorem Aligned.mother [IsAlgClosed K] (h : Aligned P Q g a b j) :
    ∃ m x y, Mother g m x y := by
  obtain ⟨M,T,hg,hn,dm,dt,he⟩ := h.radial
  obtain ⟨x,y,hm⟩ := as_tail hn dm
  obtain ⟨u,v,w,z,ht⟩ := as_cubic dt
  refine ⟨_,x,y,hn,?_,parameter_root (read_rows ht (hm ▸ he))⟩
  rw [hg]
  conv_lhs => arg 2; rw [hm]
  simp only [tail,map_mul,map_add,map_pow,map_one,map_sub,expand_C,expand_X]

end J2.Mother26
