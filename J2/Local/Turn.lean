module

public import J2.Local.Column

/-! # Exchanging the second exponent with its complementary degree

For ordinary degree at most E this is Y^E P(X/Y,1/Y). We work
with the exponent map throughout, with no Laurent ring involved.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {E F : ℤ} {m : Exponent}

def turn (E : ℤ) : Plane K →ₗ[K] Plane K :=
  (subst (y K) (x K)).toLinearMap.comp (reindex ordinary E 0)

theorem turn_monomial (E : ℤ) (m : Exponent) (c : K) :
    turn E (monomial m c) = monomial (idx (m 0) (E-wt ordinary m).toNat) c := by
  change subst (y K) (x K) (reindex ordinary E 0 _) = _
  rw [reindex_term,monomial_pair,idx_left,idx_right,map_mul,map_mul,
    map_pow,map_pow,subst_x,subst_y,subst_C,mul_comm (y K ^ _)]

theorem turn_term (E : ℤ) (i j : ℕ) (c : K) :
    turn E (C c * (x K^i * y K^j)) = C c * (x K^i * y K^(E-i-j).toNat) := by
  have he := monomial_pair (idx i j) c
  rw [idx_left,idx_right] at he
  rw [← he,turn_monomial,monomial_pair,wt_ordinary,degree_pair,idx_left,
    idx_left,idx_right,idx_right,Nat.cast_add,sub_add_eq_sub_sub]

theorem turn_hit (hm : m ∈ (turn E P).support) :
    ∃ n ∈ P.support, m = idx (n 0) (E-wt ordinary n).toNat := by
  by_contra! h
  apply mem_support_iff.mp hm
  rw [P.as_sum,map_sum,coeff_sum]
  apply Finset.sum_eq_zero
  intro n hn
  rw [turn_monomial,coeff_monomial,ite_eq_right (Ne.symm (h n hn))]

theorem turn_border (h : border P = border Q) (E : ℤ) :
    border (turn E P) = border (turn E Q) := by
  rw [← sub_eq_zero,← map_sub,← map_sub]
  have h₀ : border (P-Q) = 0 := by rw [map_sub,h,sub_self]
  ext k
  rw [border_coeff,Polynomial.coeff_zero]
  by_contra hn
  obtain ⟨m,hm,he⟩ := turn_hit (mem_support_iff.mpr hn)
  have hx := congrArg (fun d : Exponent => d 0) he
  simp only [idx_left] at hx
  apply mem_support_iff.mp hm
  rw [← idx_eta m,← hx,← border_coeff,h₀,Polynomial.coeff_zero]

theorem Bound.turn_mul (hp : Bound ordinary P E) (hq : Bound ordinary Q F) :
    turn (E+F) (P*Q) = turn E P * turn F Q := by
  change J2.subst (y K) (x K) (reindex _ _ _ _) = J2.subst (y K) (x K) (reindex _ _ _ _) * J2.subst (y K) (x K) (reindex _ _ _ _)
  rw [hp.reindex_mul hq,map_mul]

theorem turn_C_mul (E : ℤ) (c : K) (P : Plane K) :
    turn E (C c * P) = C c * turn E P := by
  rw [C_mul',map_smul,C_mul']

theorem Bound.turn_pow (hp : Bound ordinary P E) (n : ℕ) :
    turn (n*E) (P^n) = (turn E P)^n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,Nat.cast_zero,zero_mul]
    simpa using (turn_term 0 0 0 (1:K))
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ,pow_succ,(hp.pow n).turn_mul hp,ih]

theorem Bound.turn_bound (h : Bound ordinary P E) : Bound ordinary (turn E P) E := by
  intro m hm
  obtain ⟨n,hn,rfl⟩ := turn_hit hm
  have hh := h n hn
  rw [wt_ordinary,degree_pair] at hh
  rw [wt_ordinary,degree_pair,idx_left,idx_right,wt_ordinary,degree_pair]
  omega

end J2
