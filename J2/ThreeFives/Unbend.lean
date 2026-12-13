module

public import J2.ThreeFives.Moments
public import J2.TwoRoots.Bracket
public import J2.Quartic.Plane
public import J2.GD.Reflection

/-! # Reflecting a translation of the first three coefficients -/

@[expose] public section
noncomputable section
namespace J2.ThreeFives
open Polynomial

variable {K : Type*} [Field K] {P Q U V : Plane K} {e r s i j n m k : ℕ}
    {L b d a c J : K} {f g F G H I : Polynomial K}
local notation "D" => GD.radial

theorem scale_coeff (a : K) (P : Plane K) (i : ℕ) :
    coeffX (MvPolynomial.C a*P) i = C a*coeffX P i := by
  ext j
  rw [coeffX_coeff,coeff_C_mul,coeffX_coeff,entry,entry,MvPolynomial.coeff_C_mul]

theorem unbend_zero (d : K) (P : Plane K) :
    coeffX (unbend d P) 0 = coeffX P 0 := by
  rw [coeffX_zero,unbend,border_shear _ (by decide : 0 < 1),coeffX_zero]

theorem unbend_step (d : K) (P : Plane K) (i : ℕ) :
    ((i:Polynomial K)+1)*coeffX (unbend d P) (i+1) =
      coeffX (unbend d (MvPolynomial.pderiv 0 P)) i-
      C d*coeffX (unbend d (MvPolynomial.pderiv 1 P)) i := by
  have hh : MvPolynomial.pderiv 0 (unbend d P) =
      unbend d (MvPolynomial.pderiv 0 P)-MvPolynomial.C d*unbend d (MvPolynomial.pderiv 1 P) := by
    simp [unbend,pderiv_subst,shiftY,x,y]
    ring
  rw [← coeffX_dx,hh,coeffX_sub,scale_coeff]

theorem unbend_one (d : K) (P : Plane K) :
    coeffX (unbend d P) 1 = coeffX P 1-C d*derivative (coeffX P 0) := by
  have hh := unbend_step d P 0
  rw [unbend_zero,unbend_zero,coeffX_dx,coeffX_dy] at hh
  simpa using hh

theorem unbend_two (d : K) (P : Plane K) :
    2*coeffX (unbend d P) 2 = 2*coeffX P 2-
      2*C d*derivative (coeffX P 1)+C d^2*derivative (derivative (coeffX P 0)) := by
  have hh := unbend_step d P 1
  simp only [unbend_one,coeffX_dx,coeffX_dy,Nat.cast_zero,Nat.cast_one,zero_add,one_mul] at hh
  linear_combination hh

def grad (e : ℕ) (f : Polynomial K) := X*(3*(e:Polynomial K)*f-D f)

theorem grad_eq (h : f.natDegree ≤ e*3) : reflect (e*3) (derivative f) = grad e (reflect (e*3) f) := by
  have hp : (reflect (e*3) f).natDegree ≤ e*3 :=
    natDegree_reflect_le.trans (max_le le_rfl h)
  ext j
  rw [grad,coeff_reflect,coeff_derivative]
  rcases j with _|j
  · rw [revAt_le (by omega),Nat.sub_zero,coeff_X_mul_zero,
      coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < e*3+1),zero_mul]
  rw [coeff_X_mul,coeff_sub,mul_assoc,← map_ofNat C,coeff_C_mul,coeff_natCast_mul,GD.radial_coeff]
  rcases lt_trichotomy j (e*3) with hl|he|hg
  · rw [coeff_reflect,revAt_le hl.le,revAt_le (by omega : j+1 ≤ e*3),
      ← Nat.cast_succ (R := K),show e*3-(j+1)+1 = e*3-j by omega,show (e*3-(j+1)).succ = e*3-j by omega,Nat.cast_sub hl.le,Nat.cast_mul,Nat.cast_ofNat]
    ring
  · rw [revAt_eq_self_of_lt (by omega : e*3 < j+1),
      coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < j+1+1),he,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [revAt_eq_self_of_lt (by omega : e*3 < j+1),
    coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < j+1+1),
    coeff_eq_zero_of_natDegree_lt (by omega : (reflect (e*3) f).natDegree < j)]
  ring

def firstRow (e : ℕ) (d : K) (f F : Polynomial K) := F-C d*grad e f

def secondRow (e : ℕ) (d : K) (f F H : Polynomial K) :=
  2*H-C (2*d)*grad e F+C (d^2)*grad e (grad e f)

structure Axis (e : ℕ) (L b d : K) (f F H : Polynomial K) : Prop where
  mean : X^3 ∣ f*((e:Polynomial K)*alpha L b)+firstRow e d f F
  variance : X^6 ∣ (e:Polynomial K)*f*secondRow e d f F H-((e:Polynomial K)-1)*firstRow e d f F^2

theorem Rect.unbend_first (h : Rect P e d) :
    revLayer (unbend d P) e 1 = firstRow e d (revLayer P e 0) (revLayer P e 1) := by
  unfold revLayer
  rw [unbend_one,reflect_sub,reflect_C_mul,grad_eq (component_bound h.width 0)]
  rfl

theorem Rect.unbend_second (h : Rect P e d) :
    2*revLayer (unbend d P) e 2 =
      secondRow e d (revLayer P e 0) (revLayer P e 1) (revLayer P e 2) := by
  have hb := component_bound h.width 0
  have hh := congrArg (reflect (e*3)) (unbend_two d P)
  rw [← map_ofNat C,← map_mul,← map_pow,reflect_C_mul,reflect_add,reflect_sub,
    reflect_C_mul,reflect_C_mul,reflect_C_mul,grad_eq (component_bound h.width 1),
    grad_eq ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hb)),grad_eq hb,map_ofNat] at hh
  exact hh

theorem Trace.axis (ht : Trace P e L b d) (h : Rect P e d) (hl : L ≠ 0) (he : 2 ≤ e) :
    Axis e L b d (revLayer P e 0) (revLayer P e 1) (revLayer P e 2) := by
  obtain ⟨hm,hv⟩ := ht.moments h hl he
  have h₀ : revLayer (unbend d P) e 0 = revLayer P e 0 := by unfold revLayer; rw [unbend_zero]
  rw [h₀,h.unbend_first] at hm hv
  refine ⟨hm,?_⟩
  rw [← h.unbend_second]
  convert hv using 1
  ring

end J2.ThreeFives
