module

public import J2.SevenOrbit.Nonzero

/-! # The terminal common derivative has degree at most fifteen -/

@[expose] public section
noncomputable section
namespace J2.SevenOrbit
open Polynomial Residue Pivot

variable {K : Type*} [Field K] {P Q : Plane K} {J a b c : K}
  {p q U V A B T : Polynomial K}

variable [CharZero K]

theorem defect_degree (hp : p.natDegree = 32) (hq : q.natDegree = 48)
    (hl : (q^2-p^3).natDegree ≤ 32) (hd : defect p q ≠ 0) :
    (defect p q).natDegree ≤ 15 := by
  have he : q*defect p q = p*derivative (q^2-p^3)-3*derivative p*(q^2-p^3) := by
    simp only [defect,map_sub,derivative_pow]
    push_cast
    rw [map_ofNat,map_ofNat]
    ring
  have hm := natDegree_mul_le (p := p) (q := derivative (q^2-p^3))
  have hn := natDegree_mul_le (p := 3*derivative p) (q := q^2-p^3)
  have hc := natDegree_mul_le (p := (3:Polynomial K)) (q := derivative p)
  have hh := natDegree_sub_le (p*derivative (q^2-p^3)) (3*derivative p*(q^2-p^3))
  rw [← he,natDegree_mul (ne_zero_of_natDegree_gt (by rw [hq]; decide : 0 < q.natDegree)) hd] at hh
  rw [natDegree_derivative] at hm hc
  norm_num at hc
  omega

omit [CharZero K] in
theorem change_jac (P Q : Plane K) (a b c : K) :
    jac (P+MvPolynomial.C a) (Q-MvPolynomial.C b*P-MvPolynomial.C c) = jac P Q := by
  simp only [jac,map_add,map_sub,MvPolynomial.pderiv_C,MvPolynomial.pderiv_C_mul]
  ring

theorem Jet.combo (h : Jet P Q) :
    ∃ d A B : Polynomial K, d ≠ 0 ∧ d.natDegree ≤ 15 ∧
      d = A*Point.base P-B*Point.base Q := by
  obtain ⟨a,b,c,hc⟩ := h.cusp
  let p := border P+C a
  let q := border Q-C b*border P-C c
  have hp : p.natDegree = 32 := by
    rw [show p = _ from rfl,natDegree_add_eq_left_of_natDegree_lt
      (by rw [natDegree_C,h.left]; decide),h.left]
  have hq : q.natDegree = 48 := by
    have hl : (C b*border P).natDegree < (border Q).natDegree := by
      have hm := natDegree_mul_le (p := C b) (q := border P)
      rw [natDegree_C,h.left] at hm
      rw [h.right]
      omega
    have hh := (natDegree_sub_eq_left_of_natDegree_lt hl).trans h.right
    rw [show q = _ from rfl,natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C,hh]; decide),hh]
  have hd : defect p q ≠ 0 := by
    obtain ⟨J,hj,he⟩ := h.equation
    obtain ⟨U,V,A,B,h₀,h₁⟩ := jac_rows ((change_jac P Q a b c).trans he)
    have hleft : border (P+MvPolynomial.C a) = p := by simp [p]
    have hright : border (Q-MvPolynomial.C b*P-MvPolynomial.C c) = q := by simp [q]
    rw [hleft,hright] at h₀ h₁
    exact obstruction (p := p) (q := q) (by omega) (ne_zero_of_natDegree_gt (by rw [hq]; decide : 0 < q.natDegree))
      hj h₀ h₁
  refine ⟨defect p q,-2*p*C b-3*q,-2*p,hd,defect_degree hp hq hc hd,?_⟩
  simp only [defect,Point.base,p,q,map_sub,map_add,derivative_mul,derivative_C]
  ring

end J2.SevenOrbit
