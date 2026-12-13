module

public import J2.Local.Congruence

/-! # Extracting a common power of the second variable -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {m v i j : ℕ} {a b E F : ℤ} {c : K}

def deflateY (v : ℕ) : Plane K →ₗ[K] Plane K :=
  (Finsupp.lsum K (fun d : Exponent => monomial (idx (d 0) (d 1 / v)))).comp
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

abbrev inflateY (v : ℕ) : Plane K →ₐ[K] Plane K := subst (x K) (y K^v)

theorem deflate_monomial (v : ℕ) (d : Exponent) (c : K) :
    deflateY v (monomial d c) = monomial (idx (d 0) (d 1/v)) c := by
  unfold deflateY
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,AddMonoidAlgebra.coeffLinearEquiv_apply]
  change (Finsupp.lsum K _) (Finsupp.single d c) = _
  rw [Finsupp.lsum_single]

theorem inflate_monomial (v : ℕ) (d : Exponent) (c : K) :
    inflateY v (monomial d c) = monomial (idx (d 0) (d 1*v)) c := by
  rw [monomial_pair,monomial_pair,idx_left,idx_right,inflateY,map_mul,map_mul,map_pow,map_pow,
    subst_C,subst_x,subst_y,← pow_mul,mul_comm v]

theorem deflate_inflate (hv : 0 < v) (P : Plane K) : deflateY v (inflateY v P) = P := by
  rw [P.as_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [inflate_monomial,deflate_monomial,idx_left,idx_right,Nat.mul_div_cancel _ hv,idx_eta]

theorem inflate_injective (hv : 0 < v) : Function.Injective (inflateY (K := K) v) :=
  Function.LeftInverse.injective (deflate_inflate hv)

theorem inflate_deflate (h : ∀ d ∈ P.support, v ∣ d 1) :
    inflateY v (deflateY v P) = P := by
  rw [P.as_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [deflate_monomial,inflate_monomial,idx_left,idx_right,Nat.div_mul_cancel (h d hd),idx_eta]

theorem deflate_level (h : Bound (dir 1 a) P b) (hv : ∀ d ∈ P.support, v ∣ d 1) :
    Bound (dir 1 (v*a)) (deflateY v P) b := by
  intro d hd
  rw [P.as_sum,map_sum] at hd
  obtain ⟨e,he,hm⟩ := Finset.mem_biUnion.mp (support_sum hd)
  rw [deflate_monomial,mem_support_iff,coeff_monomial] at hm
  have heq : idx (e 0) (e 1 / v) = d := by
    by_contra hn
    exact hm (ite_eq_right hn)
  have ht := h _ he
  rw [wt_dir] at ht
  rw [← heq,wt_dir,idx_left,idx_right,← mul_assoc,← Nat.cast_mul,Nat.div_mul_cancel (hv _ he)]
  exact ht

theorem border_inflate (v : ℕ) (P : Plane K) :
    border (inflateY v P) = Polynomial.expand K v (border P) := by
  rw [inflateY,border_subst,map_pow,border_y,Polynomial.expand_eq_comp_X_pow]

theorem border_deflate (hv : 0 < v) (h : ∀ d ∈ P.support, v ∣ d 1)
    {f : Polynomial K} (he : border P = Polynomial.expand K v f) :
    border (deflateY v P) = f := by
  apply Polynomial.expand_injective hv
  rw [← border_inflate,inflate_deflate h,he]

theorem source_deflate [CharZero K] (hv : 0 < v) (hp : ∀ d ∈ P.support, v ∣ d 1)
    (hq : ∀ d ∈ Q.support, v ∣ d 1)
    (he : localJac E F P Q = C c*(x K^i*y K^(v*j+(v-1)))) :
    localJac E F (deflateY v P) (deflateY v Q) = C (c/v)*(x K^i*y K^j) := by
  apply inflate_injective hv
  have hn : (v:K) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  apply mul_right_cancel₀ (show (v:Plane K)*y K^(v-1) ≠ 0 from
    mul_ne_zero (Nat.cast_ne_zero.mpr hv.ne') (pow_ne_zero _ (X_ne_zero _)))
  have ht := localJac_subst_y E F (deflateY v P) (deflateY v Q) (y K^v)
  change localJac _ _ (inflateY v _) (inflateY v _) = _ at ht
  rw [inflate_deflate hp,inflate_deflate hq,pderiv_pow,y,pderiv_X_self,mul_one] at ht
  rw [← ht,he,inflateY,map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y,
    ← pow_mul,pow_add]
  have hf : C (c/v)*(v:Plane K) = C c := by
    rw [← map_natCast (C : K →+* Plane K),← map_mul,div_mul_cancel₀ _ hn]
  linear_combination -x K^i*y K^(v*j)*y K^(v-1)*hf

end J2
