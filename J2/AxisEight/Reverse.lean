module

public import J2.AxisEight.Transport
public import J2.IntegralAxis.Cube

/-! # The quadratic action at infinity and its degree shift -/

@[expose] public section
noncomputable section
namespace J2.AxisEight
open Polynomial Residue IntegralAxis

variable {K : Type*} [Field K] [CharZero K] {P Q U V : Plane K} {J j h a b c d e : K}
    {A B F G H I M N T R W L : K[X]} {k i n m : ℕ}
    {f g r t φ ψ : K[X]} {q : ℕ}
open GD
local notation "D" => GD.radial

/-- On the reversed series, m counts factors of a cubic root while d
counts the degree gained by transport. -/
def op (r : K[X]) (m d : ℕ) (f : K[X]) :=
  (m*(46*r+D r)+d*(8*r-D r))*f-6*r*D f

def rhs (t f : K[X]) := 4*t*D f-(28*t+D t)*f

omit [CharZero K] in
theorem backwards (h : A.natDegree ≤ n+1) :
    reflect n (derivative A) = ((n+1:ℕ):K[X])*reflect (n+1) A-D (reflect (n+1) A) := by
  rw [← GD.reflect_radial h,GD.radial,mirror_X ((natDegree_derivative_le _).trans (by omega))]

omit [CharZero K] in
theorem mirror {d : ℕ} (ha : A.natDegree ≤ n) (hr : R.natDegree ≤ 2) (hn : 0 < n)
    (he : n = 8*m+d) (hi : m = i+d) :
    reflect (n+1) (act R i A) = op (reflect 2 R) m d (reflect n A) := by
  obtain _|n := n
  · omega
  have hd : (derivative A).natDegree ≤ n := (natDegree_derivative_le ..).trans (by omega)
  have ht : (derivative R).natDegree ≤ 1 := (natDegree_derivative_le ..).trans (by omega)
  rw [act,mul_assoc,mul_assoc (i:K[X]),reflect_sub,
    ← Nat.cast_ofNat (R := K[X]) (n := 6),mirror_nat,mirror_nat,
    show n+1+1 = 2+n by omega,reflect_mul _ _ hr hd,
    show 2+n = 1+(n+1) by omega,reflect_mul _ _ ht ha,backwards ha,backwards hr]
  have hw : ((n+1:ℕ):K[X]) = 8*(m:K[X])+d := by rw [he];push_cast;rfl
  rw [op,hw,hi]
  push_cast
  ring

omit [CharZero K] in
theorem reverse_br (ha : A.natDegree ≤ 24) (ht : T.natDegree ≤ 4) :
    reflect 27 (br 3 4 A T) =
      3*reflect 24 A*(4*reflect 4 T-D (reflect 4 T))-
      4*(24*reflect 24 A-D (reflect 24 A))*reflect 4 T := by
  have hd : (derivative A).natDegree ≤ 23 := (natDegree_derivative_le ..).trans (by omega)
  have hh : (derivative T).natDegree ≤ 3 := (natDegree_derivative_le ..).trans (by omega)
  rw [br,mul_assoc,mul_assoc ((4:ℕ):K[X]),reflect_sub,mirror_nat,mirror_nat,
    reflect_mul _ _ ha hh,reflect_mul _ _ hd ht,
    backwards (n := 3) ht,backwards (n := 23) ha]
  push_cast
  ring

omit [CharZero K] in
theorem op_congr (h : Agree q f g) (r : K[X]) (m d : ℕ) :
    Agree q (op r m d f) (op r m d g) :=
  ((Agree.refl _).mul h).sub ((Agree.refl _).mul h.radial)

omit [CharZero K] in
theorem op_mul (r : K[X]) (m n i j : ℕ) (f g : Polynomial K) :
    op r (m+n) (i+j) (f*g) = op r m i f*g + f*op r n j g := by
  simp only [op,GD.radial,derivative_mul,Nat.cast_add]
  ring

omit [CharZero K] in
theorem op_first (r φ : K[X]) : op r 3 0 (φ^3) = 3*φ^2*op r 1 0 φ := by
  simp only [op,GD.radial,derivative_pow]
  norm_num [map_ofNat]
  ring

omit [CharZero K] in
theorem op_second (r φ U : K[X]) :
    op r 3 1 (3*φ^2*U) = 6*φ*op r 1 0 φ*U+3*φ^2*op r 1 1 U := by
  simp only [op,GD.radial,derivative_mul,derivative_pow,derivative_ofNat]
  norm_num [map_ofNat]
  ring

omit [CharZero K] in
theorem op_third (r φ : K[X]) :
    let U := op r 1 0 φ
    3*U^3-3*op r 3 2 (3*φ*U^2)+op r 3 2 (op r 3 1 (op r 3 0 (φ^3))) =
      3*φ^2*op r 1 2 (op r 1 1 U) := by
  intro U
  rw [op_first,op_second]
  change 3*U^3-3*op r 3 2 (3*φ*U^2)+op r 3 2 (6*φ*U*U+3*φ^2*op r 1 1 U) = _
  generalize hv : op r 1 1 U = V
  have hh (V : K[X]) : op r 3 2 (3*φ^2*V) =
      6*φ*op r 1 0 φ*V+3*φ^2*op r 1 2 V := by
    simp only [op,GD.radial,derivative_mul,derivative_pow,derivative_ofNat]
    norm_num [map_ofNat]
    ring
  have he : op r 3 2 (3*φ*U^2) =
      3*op r 1 0 φ*U^2+6*φ*U*op r 1 1 U := by
    generalize U = W
    simp only [op,GD.radial,derivative_mul,derivative_pow,derivative_ofNat]
    norm_num [map_ofNat]
    ring
  have hs : op r 3 2 (6*φ*U*U+3*φ^2*V) =
      2*op r 3 2 (3*φ*U^2)+op r 3 2 (3*φ^2*V) := by
    simp only [op,GD.radial,derivative_mul,derivative_add,derivative_pow,derivative_ofNat]
    norm_num [map_ofNat]
    ring
  rw [hs,he,hh,hv]
  change 3*U^3 - 3*(3*U*U^2+6*φ*U*V) + (2*(3*U*U^2+6*φ*U*V)+
    (6*φ*U*V+3*φ^2*op r 1 2 V)) = _
  ring

end J2.AxisEight
