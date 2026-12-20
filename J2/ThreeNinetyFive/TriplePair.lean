module

public import J2.Poles.DirectCover

/-! # Comparing two equal ratios at roots of the cubic clock -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyFive.Triples
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {F L W S T : K[X]} {x y z a b c d u v J w : K}

def Relation (F L W : K[X]) :=
  5*derivative F*L*W-F*(derivative L*W+4*L*derivative W)

omit [IsAlgClosed K] [CharZero K] in
theorem derivatives (he : Relation F L W = 1)
    (hf : F.eval x = 0) (ha : (derivative F).eval x = a)
    (hb : (derivative (derivative F)).eval x = 2*b)
    (hc : (derivative (derivative (derivative F))).eval x = 6) :
    5*a*L.eval x*W.eval x = 1 ∧
    10*b*L.eval x*W.eval x + 4*a*(derivative L).eval x*W.eval x +
      a*L.eval x*(derivative W).eval x = 0 ∧
    30*L.eval x*W.eval x + 18*b*(derivative L).eval x*W.eval x +
      12*b*L.eval x*(derivative W).eval x +
      3*a*(derivative (derivative L)).eval x*W.eval x -
      3*a*L.eval x*(derivative (derivative W)).eval x = 0 := by
  have h₀ := congrArg (eval x) he
  have h₁ := congrArg (fun G : K[X] => (derivative G).eval x) he
  have h₂ := congrArg (fun G : K[X] => (derivative (derivative G)).eval x) he
  simp only [Relation,derivative_mul,derivative_add,derivative_sub,derivative_ofNat,
    derivative_one,map_zero,eval_mul,eval_sub,eval_add,eval_ofNat,eval_zero,eval_one,
    hf,ha,hb,hc] at h₀ h₁ h₂
  refine ⟨by linear_combination h₀,by linear_combination h₁,?_⟩
  linear_combination h₂

omit [IsAlgClosed K] in
theorem at_pair (he : Relation ((X-C x)*(X-C y)*(X-C z)) L W = 1)
    (hl : L.eval x ≠ 0) (ht : T.natDegree ≤ 1)
    (hw : W = C c*L + (X-C x)*(X-C y)*T) :
    (x-y)*(x-z)*(x-y)^2*T.eval z =
      5*c*L.eval x*(2*(x-z)^2+3*(x-z)*(x-y)+2*(x-y)^2) := by
  have hd : T.eval z = T.eval x-(x-z)*(derivative T).eval x := by
    have hp : T = C (T.coeff 1)*X+C (T.coeff 0) := by
      apply Polynomial.ext
      intro i
      match i with
      | 0 => simp
      | 1 => simp
      | i+2 => rw [coeff_eq_zero_of_natDegree_lt (by omega : T.natDegree < i+2)]
               simp
    conv_lhs => rw [hp]
    conv_rhs => rw [hp]
    simp [derivative_mul]
    ring
  obtain ⟨_,h₁,h₂⟩ := derivatives he (x:=x) (a:=(x-y)*(x-z)) (b:=(x-y)+(x-z))
    (by simp) (by simp [derivative_mul]) (by simp [derivative_mul]; ring)
    (by norm_num [derivative_mul])
  rw [hd]
  rw [hw] at h₁ h₂
  simp [derivative_mul] at h₁ h₂
  apply mul_left_cancel₀ hl
  linear_combination ((x-y)*(x-z)*h₂-6*((x-y)+(x-z))*h₁)/6

def septic (u : K) := (2*u^2+3*u+2)^2*(u-1)^3

omit [IsAlgClosed K] in
theorem seventh (he : Relation ((X-C x)*(X-C y)*(X-C z)) L W = 1)
    (hxy : x ≠ y) (ht : T.natDegree ≤ 1) (hw : W = C c*L + (X-C x)*(X-C y)*T)
    (hz : W.eval z = d*L.eval z) :
    (d-c)^2 = 25*d*c*septic ((x-z)/(x-y)) := by
  let r := (x-z)/(x-y)
  let a := (x-y)*(x-z)
  have h₀ := sub_ne_zero.mpr hxy
  have hr : r*(x-y) = x-z := div_mul_cancel₀ _ h₀
  have ha : (z-x)*(z-y) = (r-1)*a := by
    unfold a
    linear_combination -(x-z)*hr
  have hx : 5*a*L.eval x*(c*L.eval x) = 1 := by
    have hh := congrArg (eval x) he
    simpa [Relation,derivative_mul,hw,a] using hh
  have hl : L.eval x ≠ 0 := by intro h; simp [h] at hx
  have hh : 5*((r-1)*a)*L.eval z*(d*L.eval z) = 1 := by
    have hh := congrArg (eval z) he
    rw [← ha]
    simpa [Relation,derivative_mul,hz] using hh
  have hu : a*T.eval z = 5*c*L.eval x*(2*r^2+3*r+2) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 h₀)
    have hv := at_pair he hl ht hw
    unfold a
    rw [← hr] at hv ⊢
    linear_combination hv
  have hv : (d-c)*L.eval z = (r-1)*(5*c*L.eval x*(2*r^2+3*r+2)) := by
    rw [hw,eval_add,eval_mul,eval_C,eval_mul,eval_mul,eval_sub,eval_X,eval_C,
      eval_sub,eval_X,eval_C,ha] at hz
    rw [← hu]
    linear_combination -hz
  change (d-c)^2 = 25*d*c*septic r
  calc
    _ = 5*(r-1)*a*d*((d-c)*L.eval z)^2 := by linear_combination -(d-c)^2*hh
    _ = _ := by
      rw [hv]
      unfold septic
      linear_combination 25*d*c*(2*r^2+3*r+2)^2*(r-1)^3*hx

end J2.ThreeNinetyFive.Triples
