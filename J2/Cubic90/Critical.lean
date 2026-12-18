module

public import J2.AxisFour.Curve

/-! # One missing axis residue makes the degree-six and degree-nine curves singular -/

@[expose] public section
noncomputable section
namespace J2.Cubic90
open Polynomial Residue Poles
open scoped Classical

open AxisFour
variable {K : Type*} [Field K] [CharZero K] {p q T r A B W : K[X]} {c : K}
    {P Q : Plane K} {F : ℕ → Plane K → Plane K → Plane K}

theorem constant (h : Reduction p q T r A B c 3) (hp : p.natDegree = 6)
    (hw : W.natDegree ≤ 4) (hd : p ∣ q-W) : A = 0 ∧ r.natDegree = 0 := by
  have ht := h.major
  have hr := h.minor
  have ha := h.quotient
  have hb := h.remainder
  have he : 4*T*r+3*A-8*W = 0 := by
    have hh : p ∣ 4*T*r+3*A-8*W := by
      rw [show 4*T*r+3*A-8*W = 8*(q-W)-8*T*p by
        linear_combination -h.second+8*T*h.first]
      exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_left _ _)
    by_contra hn
    have hl : (4*T*r+3*A-8*W).natDegree ≤ 5 := by compute_degree; omega
    have := natDegree_le_of_dvd hh hn
    omega
  have hT : T ≠ 0 := ne_zero_of_natDegree_gt (show 0 < T.natDegree by omega)
  have hl : r.natDegree ≤ 1 := by
    by_cases hn : r = 0
    · simp [hn]
    have hh : (C (4:K)*(T*r)).natDegree ≤ 4 := by
      rw [map_ofNat,show 4*(T*r) = 8*W-3*A by linear_combination he]
      compute_degree; omega
    rw [natDegree_C_mul (by norm_num : (4:K) ≠ 0),natDegree_mul hT hn] at hh
    omega
  have hz : A = 0 := by
    by_contra hn
    have hh := natDegree_sub_le (r^2) B
    rw [show r^2-B = T*A by linear_combination h.square,
      natDegree_mul hT hn,natDegree_pow] at hh
    omega
  refine ⟨hz,?_⟩
  have hu : 3*B+4*C c = 0 := by
    have h₀ := h.bound
    have heq : (C (16:K)*(T^2*(3*B+4*C c))).natDegree ≤ 3 := by
      rw [map_ofNat,show 16*(T^2*(3*B+4*C c)) =
        8*r^3 - 72*r*B + 9*A^2 - 64*C c*r - AxisFour.error T r A B c by
          unfold AxisFour.error; ring]
      exact (natDegree_sub_le ..).trans (max_le (by compute_degree; omega) h₀)
    by_contra hn
    rw [natDegree_C_mul (by norm_num : (16:K) ≠ 0),
      natDegree_mul (pow_ne_zero 2 hT) hn,natDegree_pow] at heq
    omega
  have h₁ : (C (3:K)*r^2).natDegree ≤ 0 := by
    rw [map_ofNat,h.square,hz,mul_zero,zero_add,show 3*B = -(4*C c) by linear_combination hu]
    compute_degree
  rw [natDegree_C_mul (by norm_num : (3:K) ≠ 0),natDegree_pow] at h₁
  omega

variable [IsAlgClosed K]

theorem critical (h : Reduction p q T r A B c 3) (hp : p.natDegree = 6)
    (hw : W.natDegree ≤ 4) (hd : p ∣ q-W) :
    ∃ z, (derivative p).eval z = 0 ∧ (derivative q).eval z = 0 := by
  obtain ⟨ha,hr⟩ := constant h hp hw hd
  have hh : (derivative T).natDegree ≠ 0 := by rw [natDegree_derivative,h.major]; decide
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (derivative T) (degree_ne_of_natDegree_ne hh)
  rw [IsRoot] at hz
  have he := congrArg (fun f : K[X] => (derivative f).eval z) h.second
  norm_num [ha,derivative_mul,derivative_pow,derivative_eq_zero.mpr hr,hz,map_ofNat] at he
  refine ⟨z,?_,he⟩
  rw [h.first]
  norm_num [derivative_pow,hz,derivative_eq_zero.mpr hr]

end J2.Cubic90
