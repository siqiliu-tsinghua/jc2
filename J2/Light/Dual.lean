module

public import J2.Light.Lift
public import J2.Moment.Turn

/-! # Inverting one regular outer arc in a rectangular table -/

@[expose] public section
noncomputable section
namespace J2.Light
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q U V : Plane K} {s l n m M : ℕ} {p q : Polynomial K}
open Moment

theorem turn_arc (hb : Box P m M) (hp : Level (dir s 1) P M)
    (he : M = s*m+n) (I : Plane K) :
    I^n * subst (x K) ((x K*I)^s) (Moment.turn m M P) =
      x K^(s*m)*subst (x K*I) I (reindex (dir s 1) M 1 P) := by
  rw [P.as_sum,map_sum,map_sum,Finset.mul_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have h₁ := hb.left _ hd
  have h₂ := hb.right _ hd
  have h₃ := hp _ hd
  rw [wt_axis] at h₁ h₂
  rw [wt_dir,dir_one,mul_one,mul_one,← Nat.cast_mul] at h₃
  let j := ((M:ℤ)-wt (dir s 1) d).toNat
  have hj : j+d 0*s+d 1 = M := by
    dsimp [j]; rw [wt_dir,mul_one,← Nat.cast_mul]; omega
  rw [Moment.turn_monomial,monomial_pair,idx_left,idx_right,reindex_term]
  simp only [map_mul,map_pow,subst_C,subst_x,subst_y]
  have ht : M-d 1+s*(m-d 0) = s*m+j := by
    rw [Nat.mul_sub,mul_comm s (d 0)]
    have := Nat.mul_le_mul_left s (Int.ofNat_le.mp h₁)
    rw [mul_comm s (d 0)] at this
    omega
  have hv : n+s*(m-d 0) = j+d 1 := by omega
  change I^n * (C _ * (x K^(M-d 1)*((x K*I)^s)^(m-d 0))) =
    x K^(s*m)*(C _*((x K*I)^j*I^(d 1)))
  rw [← pow_mul,mul_pow,mul_pow]
  rw [show x K^(M-d 1)*(x K^(s*(m-d 0))*I^(s*(m-d 0))) =
      x K^(s*m+j)*I^(s*(m-d 0)) by rw [← mul_assoc,← pow_add,ht],
    pow_add,mul_assoc (x K^j),← pow_add I,← hv,pow_add]
  ring

theorem dual_dvd [CharZero K] (hs : 0 < s) (hl : 0 < l)
    (hb : Box P m M) (hp : Level (dir s 1) P M) (he : M = s*m+l*m)
    (hc : Deep l (l*m) (subst (x K) (y K+along p) (reindex (dir s 1) M 1 P)))
    (hq : Polynomial.X^l ∣ q-p.comp (Polynomial.X*q)) (hu : q.eval 0 ≠ 0) :
    x K^M ∣ subst (x K) (x K^(s+l)*y K+along (Polynomial.X^s*q^s)) (Moment.turn m M P) := by
  let I := along q+x K^l*y K
  have hi : border I ≠ 0 := by simp [I,border_along,hl.ne',hu]
  obtain ⟨D,hD,hd⟩ := arc_change hs hl hu
  have hh := deep_arc hc hq
  refine subst_dvd_of_nonconstant hd ?_
  rw [subst_subst,subst_x,map_add,map_mul,map_pow,subst_x,subst_y,subst_along]
  have hw : x K^(s+l)*D+along (Polynomial.X^s*q^s) = (x K*I)^s := by
    rw [map_mul,map_pow,map_pow,along_X,mul_pow,hD,pow_add]
    ring
  rw [hw]
  apply x_pow_cancel (show border (I^(l*m)) ≠ 0 by rw [map_pow]; exact pow_ne_zero _ hi)
  rw [turn_arc hb hp he I]
  conv_lhs => rw [he,pow_add]
  exact mul_dvd_mul_left _ hh

end J2.Light
