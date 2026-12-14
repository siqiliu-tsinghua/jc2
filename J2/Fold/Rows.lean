module

public import J2.Fold.Index

/-! # The Jacobian and the truncated moment equations in the same indices -/

@[expose] public section
noncomputable section
namespace J2.Fold
open MvPolynomial Check

variable {K : Type*} [Field K] {P Q S : Plane K} {J : K} {r s n k m N : ℕ}

def jacWeight (r s : ℕ) : Kernel ℤ :=
  fun a b c d => ((r:ℤ)-b)*(s-c)+(↑d-s)*(r-a)

def logWeight (s n : ℕ) : Kernel ℤ :=
  fun a _ c _ => (s:ℤ)*a-n*c

def coeffs (w : Kernel ℤ) : Kernel K := fun a b c d => w a b c d

theorem At.left (h : At r k m n N) : (n:K) = 6*(k:K)-m := by
  have he : (n:K)+m = 6*k := by simpa using congrArg (Nat.cast : ℕ → K) h.1
  exact eq_sub_of_add_eq he

theorem At.right (h : At r k m n N) : (N:K) = r+(m:K)-5*k := by
  have he : (N:K)+5*k = r+(m:K) := by simpa using congrArg (Nat.cast : ℕ → K) h.2
  exact eq_sub_of_add_eq he

theorem At.jac (hp : Lower (4*r) P) (hq : Lower (4*s) Q) {i j : ℕ}
    (ht : At (4*r+4*s) k m i j) :
    row (read (4*r) P) (read (4*s) Q) (coeffs (jacWeight r s)) k m =
      entry (y K*localJac (5*r) (5*s) P Q) i j := by
  let W : Kernel K := fun a b c d => (5*(r:K)-a)*d-b*(5*(s:K)-c)
  rw [row_eq hp hq ht _ W]
  · have he : y K*localJac (5*r) (5*s) P Q = radial (5*r) P*(X 1*pderiv 1 Q) -
        (X 1*pderiv 1 P)*radial (5*s) Q := by unfold localJac y; ring
    rw [he,entry_sub,entry_mul,entry_mul]
    simp only [row,W,entry_euler,entry_radial,idx_right,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    push_cast
    ring
  intro a b c d x y z t h h'
  unfold W coeffs jacWeight
  rw [h.left,h.right,h'.left,h'.right]
  push_cast
  ring

theorem jac_zero (hp : Lower (4*r) P) (hq : Lower (4*s) Q)
    (hj : localJac (5*r) (5*s) P Q = C J*x K^N)
    (ht : ¬ At (4*r+4*s) k m N 1) :
    row (read (4*r) P) (read (4*s) Q) (coeffs (jacWeight r s)) k m = 0 := by
  by_contra hn
  have he := row_supported hn
  rw [he.jac hp hq,hj,show y K*(C J*x K^N) = C J*(x K^N*y K^1) by ring,entry_monomial] at hn
  split at hn
  · rename_i hh
    exact ht (by rwa [hh.1,hh.2])
  · contradiction

theorem log_zero {q : ℕ} (hs : Lower (4*n+4) S) (hp : Lower (4*s) P) (hn : border P ≠ 0)
    (hd : x K^q ∣ y K^(4*s)*P^n-S^s) (ht : 6*k < q+m) :
    row (read (4*n+4) S) (read (4*s) P) (coeffs (logWeight s n)) k m = 0 := by
  by_contra h
  have he := row_supported h
  let W : Kernel K := fun a b c d => (s:K)*(a+(b:K))-(↑(4*s:ℕ)+n*((c:K)+d))
  apply h
  rw [row_eq hs hp he _ W]
  · unfold row W
    rw [← Approx.moment_coeff]
    have := he.1
    exact x_dvd_entry (Approx.log_fold hn hd) (by omega) _
  intro a b c d x y z t h₁ h₂
  unfold W coeffs logWeight
  rw [h₁.left,h₁.right,h₂.left,h₂.right]
  push_cast
  ring

end J2.Fold
