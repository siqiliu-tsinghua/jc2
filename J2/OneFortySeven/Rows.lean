module

public import J2.OneFortySeven.Slots

/-! # Exact rows for the clock, the two directional bounds and the Jacobian -/

@[expose] public section
namespace J2.OneFortySeven
open Check Polynomial

def sourceRow (r i j : ℕ) :=
  localRow (↑(r*3:ℕ)) 21 (grid r r) (grid r 7) i j ++
    if i = r*3+19 ∧ j = 1 then [(label 2,1,-1)] else []

def rimRow (r e l j : ℕ) : Row :=
  if j < l then
    (List.range (e*3+1)).flatMap fun i =>
      pairRow (grid r e (e*3-i) (i+l)) (label 0 ^ (i-j),1) (i.choose j)
  else []

def periodRow (r j : ℕ) : Row :=
  ((List.range (j+2)).flatMap fun i =>
    pairRow (quad i) (grid r r 0 (j+1-i)) ((↑(r*3:ℕ):ℤ)*i-↑(j+1-i:ℕ))) ++
  pairRow (grid r r 1 j) (1,1) (-(r:ℤ))

variable {K : Type*} [Field K] {P Q T : Plane K} {U f : Polynomial K} {J d g : K}
  {r e : ℕ} {σ : ℕ → K}

theorem row_append (σ : ℕ → K) (p q : Row) :
    rowValue σ (p ++ q) = rowValue σ p + rowValue σ q := by
  simp [rowValue]

theorem value_pow (σ : ℕ → K) (m n : ℕ) : value σ (m^n) = value σ m^n := by
  induction n with
  | zero => simp [value_one]
  | succ n ih => rw [pow_succ,value_mul,ih,pow_succ]

theorem BoundedFrame.source (h : BoundedFrame r P Q f J d)
    (U : Polynomial K) (g : K) (i j : ℕ) : rowValue (assignment P Q U J d g) (sourceRow r i j) = 0 := by
  rw [sourceRow,row_append,local_row (h.first_grid U g) (h.second_grid U g),h.eqn,
    show y K*(MvPolynomial.C J*x K^(r*3+19)) =
      MvPolynomial.C J*(x K^(r*3+19)*y K^1) by ring,entry_monomial]
  by_cases he : i = r*3+19 ∧ j = 1
  · obtain ⟨rfl,rfl⟩ := he
    simp [rowValue,aux_j,value_one]
  · simp [he,show ¬ (r*3+19 = i ∧ 1 = j) by omega,rowValue]

theorem moment_row (hp : Represents σ (grid r e) T) (hh : Rim (e*3) T d)
    (hd : value σ (label 0) = d) (l j : ℕ) : rowValue σ (rimRow r e l j) = 0 := by
  rw [rimRow]
  split
  · rename_i hj
    rw [row_range,← hh.moment hj]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [row_pair,hp]
    simp only [Int.cast_natCast,Int.cast_one,one_mul,value_pow,hd]
    ring
  · rfl

theorem period (hr : 0 < r) (hp : border P = f^r)
    (he : coeffX P 1 = GD.correction r 3 f U) :
    GD.theta (r*3) 1 U (border P) = (r:Polynomial K) * (X*coeffX P 1) := by
  rw [GD.theta_eq,hp,he,GD.correction,derivative_pow,map_natCast,Nat.cast_one,Nat.cast_mul,
    show f^r = f^(r-1)*f from (pow_sub_one_mul hr.ne' f).symm]
  ring

theorem period_row (hr : 0 < r) (hp : Represents (assignment P Q U J d g) (grid r r) P)
    (hb : border P = f^r) (he : coeffX P 1 = GD.correction r 3 f U) (hu : U.natDegree ≤ 2)
    (j : ℕ) : rowValue (assignment P Q U J d g) (periodRow r j) = 0 := by
  have hh := congrArg (fun p : Polynomial K => p.coeff (j+1)) (period hr hb he)
  simp only [GD.theta_sum,coeff_natCast_mul,coeff_X_mul,coeffX_coeff,Nat.cast_one,one_mul] at hh
  rw [periodRow,row_append,row_range,row_pair,hp]
  simp only [Int.cast_one,value_one,mul_one,Int.cast_neg,Int.cast_natCast,neg_mul,← sub_eq_add_neg,sub_eq_zero]
  refine Eq.trans ?_ hh
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [row_pair,aux_quad hu,hp,border_coeff,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    Int.cast_natCast,Int.cast_natCast]
  rw [entry,mul_assoc]

end J2.OneFortySeven
