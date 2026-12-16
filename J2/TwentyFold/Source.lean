module

public import J2.TwentyFold.Read
public import J2.Local.Unpad

/-! # Transporting the source through inversion and the cubic change of variable -/

@[expose] public section
noncomputable section
namespace J2.TwentyFold
open MvPolynomial Residue Poles

variable {K : Type*} [Field K] {P Q U V W : Plane K} {A B H R T : Polynomial K}
    {a b c d e j u v z w : K} {i k l m n r : ℕ}

theorem local_zero (P Q : Plane K) : localJac 0 0 P Q = -x K*jac P Q := by
  simp only [localJac,radial,Int.cast_zero,jac]
  ring

theorem turn_source (p : Band 2 P) (q : Band 3 Q)
    (h : localJac 54 81 P Q = C j*x K^132) :
    jac (turn 2 P) (turn 3 Q) = -C j*y K := by
  have hp : Bound (inward (-1) (-1)) P 54 := p.high
  have hq : Bound (inward (-1) (-1)) Q 81 := q.high
  have he := inward_source hp hq h
  rw [show inward (-1) (-1) = dir 1 1 by funext i; fin_cases i <;> simp] at he
  change localJac 0 0 (reindex (dir 1 1) 54 1 P) (reindex (dir 1 1) 81 1 Q) =
    C ((↑(-1:ℤ):K)*j)*x K^2 at he
  rw [local_zero,Int.cast_neg,Int.cast_one,neg_one_mul,map_neg,pow_two,neg_mul,neg_mul,neg_inj,
    mul_left_comm (C j)] at he
  have ht := mul_left_cancel₀ (show x K ≠ 0 from X_ne_zero _) he
  rw [turn,turn,jac_subst]
  change subst (y K) (x K) (jac (reindex (dir 1 1) 54 1 P) (reindex (dir 1 1) 81 1 Q)) *
    jac (y K) (x K) = _
  rw [ht,map_mul,subst_C,subst_x,jac_swap,jac_y]
  simp [x]

theorem stage_source (p : Band 2 P) (q : Band 3 Q)
    (h : localJac 54 81 P Q = C j*x K^132) :
    localJac 2 3 (stage 2 P) (stage 3 Q) = C j*y K := by
  have hw : inward (-3) 1 = mixed 3 1 := by funext i; fin_cases i <;> simp
  have hp : Bound (inward (-3) 1) (turn 2 P) 2 := by rw [hw]; exact p.bound
  have hq : Bound (inward (-3) 1) (turn 3 Q) 3 := by rw [hw]; exact q.bound
  have he := reindex_inward hp hq 0 0
  rw [local_zero,turn_source p q h,
    show (↑(1:ℤ):Plane K)*(-x K*(-C j*y K)) = C j*(x K^1*y K^1) by push_cast; ring,
    reindex_xy] at he
  norm_num at he
  rw [hw] at he
  exact he

theorem offset_source (c u a j : K) :
    reindex (dir 1 0) 5 1 (C j*(y K+along (offset c u a))) =
      x K*(x K^4*vertical (Polynomial.C j*Polynomial.X)+
        x K^3*vertical (Polynomial.C (j* -(a*u)))+
        x K^2*vertical (Polynomial.C (j*a))+x K*vertical (Polynomial.C (j*(c*u)))+
        vertical (Polynomial.C (j*c))) := by
  have hx (i : ℕ) (d : K) : reindex (dir 1 0) 5 1 (C d*x K^i) =
      C d*x K^((5:ℤ)-i).toNat := by simpa using reindex_xy (dir 1 0) 5 i 0 d
  have hy : reindex (dir 1 0) 5 1 (y K) = x K^5*y K := by
    simpa using reindex_xy (dir 1 0) 5 0 1 (1:K)
  rw [reindex_C_mul,offset]
  simp only [map_add,map_sub,map_pow,map_mul,along_X,along_C,hy,vertical_X,vertical_C,map_neg]
  rw [← map_mul (C : K →+* Plane K) c u,← map_mul (C : K →+* Plane K) a u,hx,hx,hx,show reindex (dir 1 0) 5 1 (C (a*u)*x K) = C (a*u)*x K^4 by simpa using hx 1 (a*u)]
  norm_num [map_mul]
  ring

theorem output_source (p : Band 2 P) (q : Band 3 Q)
    (h : localJac 54 81 P Q = C j*x K^132)
    (hp : Bound (dir 1 0) (translate (offset c u a) (stage 2 P)) 2)
    (hq : Bound (dir 1 0) (translate (offset c u a) (stage 3 Q)) 3) :
    jac (output 2 (offset c u a) P) (output 3 (offset c u a) Q) =
      x K^4*vertical (Polynomial.C j*Polynomial.X)+
        x K^3*vertical (Polynomial.C (j* -(a*u)))+
        x K^2*vertical (Polynomial.C (j*a))+x K*vertical (Polynomial.C (j*(c*u)))+
        vertical (Polynomial.C (j*c)) := by
  have hw : dir 1 0 = inward 0 (-1) := by funext i; fin_cases i <;> simp
  rw [hw] at hp hq
  have he := reindex_inward hp hq 2 3
  rw [← hw,translate,translate,localJac_subst_y,stage_source p q h,
    map_mul (subst (x K) _),subst_C,subst_y,map_add (pderiv 1),along_dy,
    show pderiv 1 (y K) = 1 by simp [y],show (1:Plane K)+0=1 by simp,mul_one,
    Int.cast_neg,Int.cast_one,neg_one_mul (C j*(y K+along (offset c u a))),map_neg] at he
  change localJac 0 0 (output 2 (offset c u a) P) (output 3 (offset c u a) Q) =
    -reindex (dir 1 0) 5 1 (C j*(y K+along (offset c u a))) at he
  rw [local_zero,neg_mul,neg_inj,offset_source] at he
  exact mul_left_cancel₀ (show x K ≠ 0 from X_ne_zero _) he

theorem exclude [CharZero K] (p : Band 2 P) (q : Band 3 Q)
    (h : localJac 54 81 P Q = C j*x K^132) (hj : j ≠ 0) (hc : c ≠ 0)
    (hp : Bound (dir 1 0) (translate (offset c u a) (stage 2 P)) 2)
    (hq : Bound (dir 1 0) (translate (offset c u a) (stage 3 Q)) 3) : False := by
  have s := p.read (by decide) hp
  have t := q.read (by decide) hq
  have hr := rows s.bound t.bound (output_source p q h hp hq)
  exact impossible hr ⟨s.full,Nat.le_of_lt_succ (s.low 1 (by decide)),
    Nat.le_of_lt_succ (s.low 0 (by decide)),t.full,
    Nat.le_of_lt_succ (t.low 2 (by decide)),Nat.le_of_lt_succ (t.low 1 (by decide))⟩
    hj (mul_ne_zero hj hc) s.zero t.zero s.first t.first

end J2.TwentyFold
