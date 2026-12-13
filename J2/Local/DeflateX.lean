module

public import J2.Residue.Zoom

/-! # Descent of an ordinary Jacobian through a common power of X -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {n i j : ℕ} {J : K}

def deflateX (n : ℕ) : Plane K →ₗ[K] Plane K :=
  (Finsupp.lsum K (fun d : Exponent => monomial (idx (d 0 / n) (d 1)))).comp
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

abbrev inflateX (n : ℕ) : Plane K →ₐ[K] Plane K := subst (x K^n) (y K)

theorem deflateX_monomial (n : ℕ) (d : Exponent) (c : K) :
    deflateX n (monomial d c) = monomial (idx (d 0/n) (d 1)) c := by
  unfold deflateX
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,AddMonoidAlgebra.coeffLinearEquiv_apply]
  change (Finsupp.lsum K _) (Finsupp.single d c) = _
  rw [Finsupp.lsum_single]

theorem inflateX_monomial (n : ℕ) (d : Exponent) (c : K) :
    inflateX n (monomial d c) = monomial (idx (n*d 0) (d 1)) c := by
  rw [monomial_pair,monomial_pair,idx_left,idx_right,inflateX,map_mul,map_mul,map_pow,map_pow,
    subst_C,subst_x,subst_y,← pow_mul]

theorem deflateX_inflateX (hn : 0 < n) (P : Plane K) : deflateX n (inflateX n P) = P := by
  rw [P.as_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [inflateX_monomial,deflateX_monomial,idx_left,idx_right,Nat.mul_div_cancel_left _ hn,idx_eta]

theorem inflateX_injective (hn : 0 < n) : Function.Injective (inflateX (K := K) n) :=
  Function.LeftInverse.injective (deflateX_inflateX hn)

theorem inflateX_deflateX (h : ∀ d ∈ P.support, n ∣ d 0) :
    inflateX n (deflateX n P) = P := by
  rw [P.as_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [deflateX_monomial,inflateX_monomial,idx_left,idx_right,Nat.mul_div_cancel' (h d hd),idx_eta]

theorem entry_inflateX (hn : 0 < n) (P : Plane K) (i j : ℕ) :
    entry (inflateX n P) (n*i) j = entry P i j := by
  simpa [Residue.zoom,inflateX] using Residue.entry_zoom 0 hn P i j

theorem inflateX_mem (hn : 0 < n) {m : Exponent} (hm : m ∈ P.support) :
    idx (n*m 0) (m 1) ∈ (inflateX n P).support := by
  rw [mem_support_iff,← entry,entry_inflateX hn,entry,idx_eta]
  exact mem_support_iff.mp hm

theorem jac_inflateX [CharZero K] (hn : 0 < n)
    (he : jac (inflateX n P) (inflateX n Q) = C J*x K^(n*i+(n-1))) :
    jac P Q = C (J/n)*x K^i := by
  apply inflateX_injective hn
  have hu : (n:K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  apply mul_right_cancel₀ (show (n:Plane K)*x K^(n-1) ≠ 0 from
    mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ (X_ne_zero _)))
  have ha : jac (x K^n) (y K) = (n:Plane K)*x K^(n-1) := by simp [jac,x,y]
  rw [inflateX,jac_subst,ha] at he
  have hf : C (J/n)*(n:Plane K) = C J := by
    rw [← map_natCast (C : K →+* Plane K),← map_mul,div_mul_cancel₀ _ hu]
  rw [inflateX,he,map_mul,map_pow,subst_C,subst_x,← pow_mul,pow_add,← hf]
  ring

end J2
