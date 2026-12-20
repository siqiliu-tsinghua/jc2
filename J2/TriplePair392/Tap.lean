module

public import J2.TriplePair392.Differential

/-! # Extraction in the homogeneous two-factor basis -/

@[expose] public section
noncomputable section
namespace J2.TriplePair392
open Polynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α γ : K} {e i j k l m n r : ℕ}

open TwoRoots Twisted

private theorem east_step :
    binary (-1:K) 1 (1+0) (star K 1 0) = C (-2)*X := by
  rw [show star K 1 0 = X+1 by simp [star],binary.add]
  norm_num [binary.linear,map_ofNat]
  ring

private theorem west_step :
    binary (-1:K) 1 (0+1) (star K 0 1) = C (-2) := by
  rw [show star K 0 1 = X-1 by simp [star],binary.sub]
  norm_num [binary.linear,map_ofNat]

theorem binary_star (K : Type*) [Field K] (m n : ℕ) :
    binary (-1:K) 1 (m+n) (star K m n) = C ((-2)^(m+n):K)*X^m := by
  induction m with
  | zero =>
    induction n with
    | zero => simp [star]
    | succ n ih =>
      rw [show 0+(n+1) = (0+n)+(0+1) by omega,
        show star K 0 (n+1) = star K 0 n * star K 0 1 by rw [star_mul],
        binary.mul _ _ (star_deg K 0 n).le (star_deg K 0 1).le,ih,west_step,
        pow_add (-2:K) (0+n) (0+1),map_mul]
      simp
  | succ m ih =>
    rw [show (m+1)+n = m+n+(1+0) by omega,
      show star K (m+1) n = star K m n * star K 1 0 by simp only [star_mul,Nat.add_zero],
      binary.mul _ _ (star_deg K m n).le (star_deg K 1 0).le,ih,east_step,
      pow_add (-2:K) (m+n) (1+0),map_mul,pow_succ X]
    simp only [Nat.add_zero,pow_one]
    ring

def takeW (n : ℕ) (j : ℤ) (f : Polynomial K) :=
  if Fits n j then (binary (-1:K) 1 n f).coeff (east n j) else 0

@[simp] theorem takeW_zero (n : ℕ) (j : ℤ) : takeW n j (0:Polynomial K) = 0 := by
  simp [takeW]

theorem takeW_add (n : ℕ) (j : ℤ) (f g : Polynomial K) :
    takeW n j (f+g) = takeW n j f + takeW n j g := by
  simp only [takeW,binary.add,coeff_add]
  split <;> simp

theorem takeW_term {j k : ℤ} (h : Fits n k) (a : K) :
    takeW n j (C a*W K n k) = if k = j then a*(-2)^n else 0 := by
  have hw : binary (-1:K) 1 n (W K n k) = C ((-2)^n:K)*X^(east n k) := by
    simpa only [h.1,W] using binary_star K (east n k) (west n k)
  have hd : (W K n k).natDegree = n := (star_deg ..).trans h.1
  rw [takeW,binary.scale _ _ hd.le,hw,← mul_assoc,← map_mul,coeff_C_mul_X_pow]
  by_cases he : k = j
  · subst j
    simp [h]
  rw [ite_eq_right he]
  split
  · rename_i hj
    exact ite_eq_right (by unfold Fits at h hj; omega)
  · rfl

end J2.TriplePair392
