module

public import J2.GD.IntegralVariation
public import J2.Univariate.Orders
public import J2.Approx.Window
public import J2.Poles.EndForm
public import J2.TwoRoots.Bracket

/-! # The first variation at orders six and eight and its exceptional degree -/

@[expose] public section
noncomputable section
namespace J2.OuterFour
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K]
    {P Q R T U V W : Plane K} {J a b w z c d : K}
    {p q e g N A B F L : K[X]} {m n k i j : ℕ}

open GD

def det (p q e g : K[X]) := 3*p*g-4*e*q

def Linear (p q e g : K[X]) : Prop :=
  5*e*derivative q+6*p*derivative g-7*derivative p*g-8*derivative e*q = 0

omit [CharZero K] in
theorem linear (h : coeffX (localJac 6 8 P Q) 1 = 0) :
    Linear (border P) (border Q) (coeffX P 1) (coeffX Q 1) := by
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_radial] at h
  unfold Linear
  norm_num at h
  linear_combination h

omit [CharZero K] in
theorem Linear.equation (h : Linear p q e g) :
    13*derivative p*det p q e g-6*p*derivative (det p q e g) =
      13*e*(3*p*derivative q-4*derivative p*q) := by
  unfold Linear det at *
  norm_num [derivative_mul]
  linear_combination -3*p*h

/-- A simple root excludes the seventh power of the sixth-root parameter. -/
theorem Linear.vanish (h : Linear p q e g) (hp : p = F^3) (hq : q = F^4)
    (hs : F.rootMultiplicity z = 1) (hd : 0 < F.natDegree) : det p q e g = 0 := by
  have hf := ne_zero_of_natDegree_gt hd
  have ht := h.equation
  generalize he : det p q e g = N at *
  have hr : RowRel 2 13 F N := by
    rw [hp,hq] at ht
    norm_num [derivative_pow,map_ofNat] at ht
    unfold RowRel
    norm_num
    apply mul_left_cancel₀ (mul_ne_zero (show (3:K[X]) ≠ 0 by norm_num) (pow_ne_zero 2 hf))
    linear_combination -ht
  by_contra hn
  have hh := hr.orders (by decide) hf hn hd z
  omega

/-- In the terminal chart the only possible exceptional degree is 26. -/
theorem Linear.terminal (h : Linear p q e g) (hp : p.natDegree = 12)
    (he : e.natDegree ≤ 13) (hl : 3*p*derivative q-4*derivative p*q = C J)
    (hd : (det p q e g).natDegree < 26) (hv : X^2 ∣ det p q e g) :
    ∃ c : K, 13*C J*e = C c*X*(13*GD.radial p-12*p) := by
  have ht := h.equation
  rw [hl] at ht
  generalize hn : det p q e g = N at *
  have hw : (theta 13 6 p N).natDegree ≤ 14 := by
    rw [theta_eq]
    norm_num
    rw [show 13*N*derivative p = 13*derivative p*N by ring,ht,show X*(13*e*C J) = C (13*J)*(X*e) by rw [map_mul,map_ofNat]; ring]
    apply (natDegree_C_mul_le ..).trans
    exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  have hm : N.natDegree ≤ 2 := by
    by_contra! h'
    have := (theta_degree (m := 13) (n := 6) (ne_zero_of_natDegree_gt (by omega : 0 < p.natDegree))
      (ne_zero_of_natDegree_gt (by omega : 0 < N.natDegree)) (by omega)).2
    omega
  obtain ⟨u,hu⟩ := hv
  have hd' : u.natDegree = 0 := by
    by_cases hu' : u = 0
    · rw [hu',natDegree_zero]
    rw [hu,natDegree_mul (pow_ne_zero _ X_ne_zero) hu',natDegree_X_pow] at hm
    omega
  refine ⟨u.coeff 0,?_⟩
  rw [← eq_C_of_natDegree_eq_zero hd',GD.radial]
  rw [hu,show u = C (u.coeff 0) from eq_C_of_natDegree_eq_zero hd'] at ht
  norm_num [derivative_mul,derivative_pow,map_ofNat] at ht
  rw [← eq_C_of_natDegree_eq_zero hd'] at ht
  linear_combination -ht

end J2.OuterFour
