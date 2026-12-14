module

public import J2.Seventeen.Shape

/-! # The square family has just four normalized coefficient patterns -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Good GD

variable {K : Type*} [Field K] [CharP K 7] {f g l A B : Polynomial K}
variable [IsAlgClosed K] {T R : K[X]} {a b : K}

def quad (a b : K) : K[X] := 1+C a*X+C b*X^2

def cubeBase (a b : K) : K[X] :=
  1+C (2*a)*X+C (a^2+2*b)*X^2+C (2*a*b)*X^3

omit [IsAlgClosed K] [CharP K 7] in
theorem quad_of_degree (h : T.coeff 0 = 1) (hd : T.natDegree ≤ 2) :
    T = quad (T.coeff 1) (T.coeff 2) := by
  ext i
  by_cases hi : i ≤ 2
  · interval_cases i <;> norm_num [quad,h,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_one]
  simp [coeff_eq_zero_of_natDegree_lt (show T.natDegree < i by omega),quad,
    coeff_C_mul,coeff_X,coeff_one,show i ≠ 0 by omega,
    show 1 ≠ i by omega,show i ≠ 2 by omega]

omit [IsAlgClosed K] [CharP K 7] in
theorem cube_degree (a b : K) : (cubeBase a b).natDegree ≤ 3 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  simp only [cubeBase,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one]
  simp [show n ≠ 0 by omega,
    show 1 ≠ n by omega,show n ≠ 2 by omega,show n ≠ 3 by omega]

omit [IsAlgClosed K] [CharP K 7] in
theorem square_truncate (a b : K) : quad a b^2 = cubeBase a b+C (b^2)*X^4 := by
  simp only [quad,cubeBase,map_add,map_mul,map_pow,map_ofNat]
  ring

omit [IsAlgClosed K] [CharP K 7] in
theorem convolution (u v : K[X]) (n : ℕ) :
    (u*v).coeff n = ∑ i ∈ Finset.range (n+1), u.coeff i * v.coeff (n-i) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => u.coeff i*v.coeff j)]

omit [IsAlgClosed K] [CharP K 7] in
theorem cube_coeff (a b : K) :
    (cubeBase a b^3).coeff 1 = 6*a ∧
    (cubeBase a b^3).coeff 7 = 3*(2*a*b)^2*(2*a)+3*(a^2+2*b)^2*(2*a*b) := by
  rw [pow_succ,sq]
  simp only [convolution]
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,Nat.reduceAdd]
  simp only [cubeBase,coeff_add,coeff_one,coeff_C_mul,coeff_X,coeff_X_pow]
  norm_num
  constructor <;> ring

theorem square_normal (q : Quartics f g l A B) (t : Split A T 0) :
    ∃ a b : K, b ≠ 0 ∧ f = cubeBase a b^3 ∧
      (a = 0 ∨ b = 2*a^2 ∨ b = 4*a^2 ∨ b = 6*a^2) := by
  obtain ⟨U,hu,hu',hb,ha,hf⟩ := square_case q t
  let a := U.coeff 1
  let b := U.coeff 2
  have hn : b ≠ 0 := by
    change U.coeff 2 ≠ 0
    rw [← hu',coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero hu)
  have he : U = quad a b := quad_of_degree hu hu'.le
  have ha' : A = cubeBase a b := by
    obtain ⟨d,hd⟩ := q.shift
    apply eq_of_low_congr ha (cube_degree ..)
    rw [hd,hb,he,square_truncate]
    exact ⟨C (b^2)+C d,by ring⟩
  rw [ha'] at hf
  refine ⟨a,b,hn,hf,?_⟩
  have hv : B.coeff 1 = 2*a := by
    rw [hb,sq,at_one,hu]
    dsimp [a]
    ring
  have hh := q.first_seven
  rw [hv,hf,(cube_coeff a b).1,(cube_coeff a b).2] at hh
  clear * - hh
  grind

end J2.Seventeen
