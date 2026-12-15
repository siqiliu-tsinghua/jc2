module

public import J2.ElevenFive.Variation
public import J2.Univariate.ClockRoots

/-! # Eliminating the transported first variation from the second centered coefficient -/

@[expose] public section
noncomputable section
namespace J2.ElevenFive
open Polynomial GD

variable {K : Type*} [Field K] {A B p q S T U V N Z F G f g l : K[X]}
    {κ J u v a b c d r : K} {i j k m n : ℕ}

def variance (A p : K[X]) (c d : K) : K[X] :=
  7*X*(p+C c*derivative A)^2 - 6*C c*A*(2*p+C c*derivative A) +
    6*C d*X*A*derivative A

def centered (A p U W : K[X]) (c : K) :=
  X^2*((U+2*C c)*p+C c^2*derivative A-A*W)

theorem cancellation {W E : K[X]} (hp : p = U*derivative A-3*V*A)
    (hv : 7*X*V = X*derivative U+2*U)
    (hw : X*(2*S-(U*derivative p-2*V*p)) = 2*X*derivative A*W-A*(X*derivative W+2*W))
    (he : 2*E = 2*S + 2*C c*derivative p + 2*C d*derivative A +
      C c^2*derivative (derivative A)) :
    X^2*variance A p c d - 3*theta 3 1 A (centered A p U W c) =
      2*X^3*(3*A*E-(p+C c*derivative A)^2) := by
  rw [variance,centered,theta_eq]
  simp only [map_add,map_sub,derivative_mul,derivative_C,derivative_ofNat,derivative_pow,
    derivative_X,Nat.cast_ofNat,Nat.cast_one,map_ofNat]
  norm_num [map_ofNat]
  linear_combination -3*X^2*A*hw-3*X^3*A*he-3*X^2*p*A*hv+9*X^3*p*hp

theorem scalar_le (a : K) (hf : f.natDegree ≤ i) : (C a*f).natDegree ≤ i :=
  (natDegree_C_mul_le ..).trans hf

theorem sum_le (hf : f.natDegree ≤ i) (hg : g.natDegree ≤ i) :
    (f+g).natDegree ≤ i := (natDegree_add_le ..).trans (max_le hf hg)

theorem diff_le (hf : f.natDegree ≤ i) (hg : g.natDegree ≤ i) :
    (f-g).natDegree ≤ i := (natDegree_sub_le ..).trans (max_le hf hg)

theorem prod_le (hf : f.natDegree ≤ i) (hg : g.natDegree ≤ j) :
    (f*g).natDegree ≤ i+j := natDegree_mul_le.trans (Nat.add_le_add hf hg)

theorem variance_le (ha : A.natDegree = 12) (hp : p.natDegree ≤ 12) (c d : K) :
    (variance A p c d).natDegree ≤ 25 := by
  have hd : (derivative A).natDegree ≤ 11 := (natDegree_derivative_le _).trans (by omega)
  have he := (scalar_le c hd).trans (by decide : 11 ≤ 12)
  rw [variance,← map_ofNat C (n := 7),← map_ofNat C (n := 6),← map_ofNat C (n := 2),sq]
  apply sum_le
  · apply diff_le
    · exact prod_le (scalar_le 7 (le_of_eq natDegree_X))
        (prod_le (sum_le hp he) (sum_le hp he))
    · rw [← map_mul]
      exact (prod_le (scalar_le _ ha.le) (sum_le (scalar_le 2 hp) he)).trans (by decide)
  rw [← map_mul]
  exact (prod_le (prod_le (scalar_le _ natDegree_X.le) ha.le) hd).trans (by decide)

end J2.ElevenFive
