module

public import J2.Twenty345.Variation.Flux

/-! # The first displacement is a translation and the next residue sees only the leading coefficient -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Variation
open Polynomial GD Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {A B p q W : K[X]}
  {J u v a b c z : K} {P Q U V G H R : Plane K} {m i n : ℕ}

omit [CharZero K] in
private theorem price (he : (m:K[X])*p = 2*A*derivative W-m*derivative A*W)
    (hd : 1+p.natDegree ≤ 6+i) : (theta m 2 A W).natDegree ≤ 6+i := by
  have ht : theta m 2 A W = -(X*(C (m:K)*p)) := by
    rw [theta_eq,map_natCast,he]
    push_cast
    ring
  rw [ht,natDegree_neg]
  exact natDegree_mul_le.trans (by rw [natDegree_X]; have := natDegree_C_mul_le (m:K) p;omega)

theorem translation (ha : A.natDegree = 6) (hj : 2*A*derivative B-3*derivative A*B = C J)
    (hn : J ≠ 0) (hp : p.natDegree ≤ 5)
    (h : p*derivative B-3*derivative p*B + 2*A*derivative q-2*derivative A*q = 0) :
    ∃ c : K, p+derivative A*C c = 0 := by
  obtain ⟨Z,hz,_⟩ := flux (m := 4) (p := p) (q := q) hj hn (by norm_num; linear_combination h)
  have hd : (theta 4 2 A (A^2)).natDegree ≤ 6+0 := by
    rw [show theta 4 2 A (A^2) = 0 by rw [theta_eq,derivative_pow];norm_num [map_ofNat];ring]
    simp
  obtain ⟨L,b,hl,rfl⟩ := split ha (by rw [natDegree_pow,ha]) (by decide) (by decide)
    (price hz (i := 0) (by omega)) hd
  refine ⟨L.coeff 0,?_⟩
  rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hl)] at hz
  norm_num [derivative_mul,derivative_pow,map_ofNat] at hz
  apply mul_left_cancel₀ (by norm_num : (4:K[X]) ≠ 0)
  linear_combination hz

theorem stretch (ha : A.natDegree = 6) (hb : B.natDegree = 9)
    (hj : 2*A*derivative B-3*derivative A*B = C J) (hn : J ≠ 0)
    (hp : p.natDegree ≤ 6)
    (h : -3*derivative p*B + 2*A*derivative q-derivative A*q = 0) :
    ∃ L : K[X], ∃ d : K, L.natDegree ≤ 1 ∧
      3*p = 2*C (L.coeff 1)*A-3*derivative A*L+C d ∧
      3*q = 3*C (L.coeff 1)*B-3*derivative B*L ∧
      3*p.coeff 6 = -16*L.coeff 1*A.coeff 6 := by
  obtain ⟨Z,hz,hw⟩ := flux (m := 3) (p := p) (q := q) hj hn (by norm_num; linear_combination h)
  have hd : (theta 3 2 A B).natDegree ≤ 6+1 := by
    rw [show theta 3 2 A B = -(X*C J) by rw [theta_eq,← hj];norm_num;ring,natDegree_neg]
    exact natDegree_mul_le.trans (by simp)
  obtain ⟨L,b,hl,rfl⟩ := split ha (by rw [hb]) (by decide) (by decide)
    (price hz (i := 1) (by omega)) hd
  have hL : derivative L = C (L.coeff 1) := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hl]
    simp [derivative_mul]
  norm_num [derivative_mul,hL] at hz hw
  have he : 3*p = 2*C (L.coeff 1)*A-3*derivative A*L+C (b*J) := by
    rw [map_mul]
    linear_combination hz+C b*hj
  refine ⟨L,b*J,hl,he,by linear_combination hw,?_⟩
  have hx := congrArg (fun T : K[X] => T.coeff 6) he
  simp only [coeff_ofNat_mul,coeff_add,coeff_sub,coeff_C] at hx
  have hm : (derivative A * L).coeff 6 = A.coeff 6 * 6 * L.coeff 1 := by
    rw [coeff_mul_add_eq_of_natDegree_le (show (derivative A).natDegree ≤ 5 by
      have := natDegree_derivative_le A;omega) hl,coeff_derivative]
    norm_num
  simp only [mul_assoc,coeff_ofNat_mul,coeff_C_mul,hm] at hx
  norm_num at hx
  linear_combination hx

end J2.Twenty345.Variation
