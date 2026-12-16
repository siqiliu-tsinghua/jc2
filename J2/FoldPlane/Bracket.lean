module

public import J2.FiveTable.Triple

/-! # The bracket in the two indices of the folded table -/

@[expose] public section
noncomputable section
namespace J2.FoldPlane
open MvPolynomial Residue Fold

variable {K : Type*} [Field K] {P Q R U V W : Plane K} {J b z : K}
    {i j k m n r s a d : ℕ}

/-- The exponents of the two variables are the row m and the reversed
    position k. Both Euler operators carry the same external degree. -/
def lateral (r : ℕ) (P : Plane K) := (r:Plane K)*P-y K*pderiv 1 P

def cross (r s : ℕ) (P Q : Plane K) :=
  radial r P*lateral s Q-lateral r P*radial s Q

def diag (K : Type*) [Field K] (n : ℕ) := x K^n*y K^n

theorem lateral_mul (r s : ℕ) (P Q : Plane K) :
    lateral (r+s) (P*Q) = lateral r P*Q+P*lateral s Q := by
  rw [lateral,lateral,lateral,pderiv_mul,Nat.cast_add]; ring

theorem cross_self (r : ℕ) (P : Plane K) : cross r r P P = 0 := by unfold cross; ring

theorem cross_swap (r s : ℕ) (P Q : Plane K) : cross r s P Q = -cross s r Q P := by
  unfold cross; ring

theorem cross_sub (r s : ℕ) (P Q V : Plane K) :
    cross r s P (Q-V) = cross r s P Q-cross r s P V := by
  simp only [cross,radial,lateral,map_sub]; ring

theorem cross_add (r s : ℕ) (P Q V : Plane K) :
    cross r s P (Q+V) = cross r s P Q+cross r s P V := by
  simp only [cross,radial,lateral,map_add]; ring

theorem cross_scale (r s : ℕ) (P Q : Plane K) (z : K) :
    cross r s P (C z*Q) = C z*cross r s P Q := by
  simp only [cross,radial,lateral,pderiv_C_mul]; ring

theorem cross_mul (r s a : ℕ) (P Q V : Plane K) :
    cross r (s+a) P (Q*V) = cross r s P Q*V+Q*cross r a P V := by
  rw [cross,cross,cross,Nat.cast_add,radial_mul,lateral_mul]; ring

theorem cross_sq (r s : ℕ) (P Q : Plane K) :
    cross r (2*s) P (Q^2) = 2*Q*cross r s P Q := by
  rw [sq,two_mul,cross_mul]; ring

theorem cross_cube (r s : ℕ) (P Q : Plane K) :
    cross r (3*s) P (Q^3) = 3*Q^2*cross r s P Q := by
  rw [pow_succ,show 3*s = 2*s+s by omega,cross_mul,cross_sq]; ring

theorem cross_diag (r s n : ℕ) (P Q : Plane K) :
    cross r (n+s) P (diag K n*Q) = diag K n*cross r s P Q := by
  have he : cross r n P (diag K n) = 0 := by
    unfold cross diag radial lateral
    rw [pderiv_mul,pderiv_mul]
    simp only [pderiv_pow,x,y,pderiv_X_self,pderiv_X_of_ne (by decide : (1:Fin 2) ≠ 0),
      pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1),mul_zero,mul_one,zero_mul,zero_add,add_zero,
      Int.cast_natCast]
    cases n with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one,pow_succ,pow_succ]; ring
  rw [cross_mul,he,zero_mul,zero_add]

theorem cross_order (r s : ℕ) (hp : x K^n ∣ P) (hq : x K^m ∣ Q) :
    x K^(n+m) ∣ cross r s P Q := by
  obtain ⟨U,rfl⟩ := hp
  obtain ⟨V,rfl⟩ := hq
  have he (i t : ℕ) (Z : Plane K) : x K^i ∣ radial t (x K^i*Z) ∧
      x K^i ∣ lateral t (x K^i*Z) := by
    constructor
    · rw [radial,pderiv_mul,mul_add,← mul_assoc (x K) _ Z,scaled_diff_pow,pderiv_X_self,mul_one]
      exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
        (dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _))
    rw [lateral,pderiv_mul,pderiv_pow,x,pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1),
      mul_zero,zero_mul,zero_add]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  rw [pow_add,cross]
  exact dvd_sub (mul_dvd_mul (he _ _ _).1 (he _ _ _).2)
    (mul_dvd_mul (he _ _ _).2 (he _ _ _).1)

theorem cross_dvd (r s : ℕ) (P : Plane K) (h : x K^n ∣ Q) : x K^n ∣ cross r s P Q := by
  simpa only [zero_add] using cross_order r s (by simp : x K^0 ∣ P) h

end J2.FoldPlane
