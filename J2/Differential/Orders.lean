module

public import J2.Differential.Primitive
public import J2.GD.Orders
public import J2.Lower.Exact
public import J2.Cover.Orbit

/-! # Root orders of a leading differential -/

@[expose] public section
noncomputable section
namespace J2.Differential
open Polynomial Residue CommonRow

variable {K : Type*} [Field K] {P T U : Plane K} {p g h : K[X]} {E F n l d k : ℕ}
    {a b z : K}

variable [CharZero K]

theorem order_or_bound (hp : p ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0)
    (eq : E*p*derivative g - d*g*derivative p = C a*p^k*h) (z : K) :
    E*g.rootMultiplicity z = d*p.rootMultiplicity z ∨
    1+k*p.rootMultiplicity z+h.rootMultiplicity z ≤ p.rootMultiplicity z+g.rootMultiplicity z := by
  refine or_iff_not_imp_right.mpr fun hlt => ?_
  obtain ⟨u,hu,hu'⟩ := order_factor hp z
  obtain ⟨v,hv,hv'⟩ := order_factor hg z
  obtain ⟨w,hw,_⟩ := order_factor hh z
  let L := X-C z
  let m := p.rootMultiplicity z
  let j := g.rootMultiplicity z
  let A := (m:K[X])*u+L*derivative u
  let B := (j:K[X])*v+L*derivative v
  have hA : L*derivative p = L^m*A := at_order_derivative hu
  have hB : L*derivative g = L^j*B := at_order_derivative hv
  change p = L^m*u at hu
  change g = L^j*v at hv
  have he : L^(m+j)*(E*u*B-d*v*A) = L^(1+k*m+h.rootMultiplicity z)*(C a*u^k*w) := by
    calc
      _ = E*p*(L*derivative g) - d*g*(L*derivative p) := by rw [pow_add,hA,hB,hu,hv]; ring
      _ = L*(C a*p^k*h) := by linear_combination L*eq
      _ = _ := by
        conv_lhs => rw [hu,hw]
        rw [pow_add,pow_add,pow_one,mul_pow,mul_comm k m,pow_mul]; unfold L; ring
  have hz := eval_eq_zero_of_order_lt he (lt_of_not_ge hlt)
  simp only [A,B,L,eval_sub,eval_add,eval_mul,eval_natCast,eval_X,eval_C,sub_self,zero_mul,
    add_zero] at hz
  have ht : ((E:K)*j-d*m)*(u.eval z*v.eval z) = 0 := by linear_combination hz
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right (mul_ne_zero hu' hv'))

omit [CharZero K] in
theorem deficiency [IsAlgClosed K] (hp : p ≠ 0) (hg : g ≠ 0)
    (hd : E*g.natDegree ≤ d*p.natDegree)
    (hne : E*p*derivative g - d*g*derivative p ≠ 0) :
    ∃ z, E*g.rootMultiplicity z < d*p.rootMultiplicity z := by
  by_contra! ho
  have hp' := pow_ne_zero d hp
  have hg' := pow_ne_zero E hg
  obtain ⟨v,hv⟩ := GD.dvd_of_orders (q := g^E) hp' fun z => by
    rw [order_pow hg,order_pow hp]; exact ho z
  have hn := right_ne_zero_of_mul (hv ▸ hg' : p^d*v ≠ 0)
  have h := congrArg natDegree hv
  rw [natDegree_mul hp' hn,natDegree_pow,natDegree_pow] at h
  rw [eq_C_of_natDegree_eq_zero (by omega : v.natDegree = 0)] at hv
  apply hne
  apply mul_left_cancel₀ hg'
  have hr := scaled_derivative_pow g E
  rw [hv,derivative_mul,derivative_C,mul_zero,add_zero] at hr
  rw [hv]
  linear_combination -p*hr + g*C (v.coeff 0)*scaled_derivative_pow p d

/-- The order constraints keep the same exponent at every root. -/
theorem test [IsAlgClosed K] (hp : Bound (dir 1 l) P E) (ht : Bound (dir 1 l) T F)
    (he : 0 < E) (hd : l*(border P).natDegree = E)
    (hs : First (localJac E F P T) n h) :
    ∃ (k d : ℕ) (g : K[X]), g ≠ 0 ∧ n+d = E*k+F ∧ l*g.natDegree ≤ d ∧
      (∃ z, E*g.rootMultiplicity z < d*(border P).rootMultiplicity z) ∧
      ∀ z, E*g.rootMultiplicity z = d*(border P).rootMultiplicity z ∨
        1+k*(border P).rootMultiplicity z+h.rootMultiplicity z ≤
          (border P).rootMultiplicity z+g.rootMultiplicity z := by
  have hd' : 0 < (border P).natDegree := Nat.pos_of_mul_pos_left (hd.symm ▸ he)
  have hn := ne_zero_of_natDegree_gt hd'
  obtain ⟨k,d,a,g,ha,hg,he',ht',eq⟩ := primitive hp ht he hd' hs
  refine ⟨k,d,g,hg,he',ht',deficiency hn hg ?_ ?_,order_or_bound hn hg hs.ne eq⟩
  · rw [← hd,mul_right_comm]
    exact Nat.mul_le_mul_right _ ht'
  rw [eq]
  exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero _ hn)) hs.ne

end J2.Differential
