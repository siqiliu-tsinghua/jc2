module

public import J2.Pivot.Groups
public import J2.Quintic.Shift

/-! # Even order of the derivative product with zero first variations -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial
open scoped Classical

open Pivot Pivot.Point
variable {K E : Type*} [Field K] [Field E] {P Q U V : Plane K} {a b z J : K}
    {f g : K[X]} {m n i j k l : ℕ} {h : Point K E}

variable {d : K[X]}

def drift (d : K[X]) (P : Plane K) :=
  MvPolynomial.pderiv 0 P + vertical d*MvPolynomial.pderiv 1 P

theorem drift_form (d : K[X]) (P : Plane K) :
    border (drift d P) = coeffX P 1 + d*derivative (border P) := by
  rw [drift,map_add,map_mul,border_dx,border_dy,border_vertical]

theorem drift_jac (d : K[X]) (P Q : Plane K) :
    jac P Q = drift d P*MvPolynomial.pderiv 1 Q-MvPolynomial.pderiv 1 P*drift d Q := by
  rw [drift,drift,jac]
  ring

def moving (d a : K[X]) := vertical a - x K*vertical (d*derivative a)

private theorem principal (a : K[X]) :
    border (moving d a) = a ∧ coeffX (moving d a) 1 = -(d*derivative a) := by
  rw [moving,← border_dx,map_sub,map_sub,MvPolynomial.pderiv_mul,
    vertical_dx,vertical_dx]
  simp [x]

private theorem omitted (hp : border P = 0) (hq : coeffX P 1 = 0) :
    x K^2 ∣ P := by
  obtain ⟨Q,rfl⟩ := x_dvd hp
  have hu := border_dx (x K*Q)
  rw [hq,MvPolynomial.pderiv_mul] at hu
  have hh : border Q = 0 := by simpa [x] using hu
  rw [sq]
  exact mul_dvd_mul_left _ (x_dvd hh)

private theorem lifted (hp : border (drift d P) = 0) (hq : border (drift d Q) = 0)
    (ep : base P ≠ 0) (eq : base Q ≠ 0)
    (h₁ : (base P).rootMultiplicity z ≤ (base Q).rootMultiplicity z) :
    ∃ A B U : Plane K, (border A).eval z ≠ 0 ∧
      A*MvPolynomial.pderiv 1 Q-B*MvPolynomial.pderiv 1 P=x K^2*U := by
  obtain ⟨a,ha,hv⟩ := order_factor ep z
  obtain ⟨b,hb⟩ := (le_rootMultiplicity_iff eq).mp h₁
  refine ⟨moving d a,moving d b,?_⟩
  have hs : a*derivative (border Q)-b*derivative (border P)=0 := by
    change a*base Q-b*base P = 0
    rw [hb]
    linear_combination -b*ha
  suffices x K^2 ∣ moving d a*MvPolynomial.pderiv 1 Q-moving d b*MvPolynomial.pderiv 1 P by
    obtain ⟨U,hu⟩ := this
    exact ⟨U,by rwa [(principal _).1],hu⟩
  apply omitted
  · rw [map_sub,map_mul,map_mul,border_dy,border_dy,(principal _).1,(principal _).1]
    exact hs
  rw [drift_form,add_eq_zero_iff_eq_neg] at hp hq
  rw [coeffX_sub,coeffX_mul,coeffX_mul]
  norm_num [Finset.sum_range_succ,(principal (d:=d) a).1,(principal (d:=d) a).2,
    (principal (d:=d) b).1,(principal (d:=d) b).2,coeffX_dy,hp,hq,border_dy,map_neg,derivative_mul]
  have hh := congrArg derivative hs
  rw [map_sub,derivative_mul,derivative_mul,map_zero] at hh
  linear_combination -d*hh - derivative d*hs

variable [IsAlgClosed E]

private theorem even_block (hp : border (drift d P) = 0) (hq : border (drift d Q) = 0)
    (ep : base P ≠ 0) (eq : base Q ≠ 0)
    (h₁ : (base P).rootMultiplicity z ≤ (base Q).rootMultiplicity z)
    (hs : h.Separation (h.line 1 P) (h.line 1 Q) 2) :
    h.single 1 P Q z = h.r^(2*(base P).rootMultiplicity z) := by
  obtain ⟨A,B,U,ha,hb⟩ := lifted hp hq ep eq h₁
  rw [single,← h.piece_card (by decide : 0 < 1) ep z,pow_mul]
  apply weights_const
  intro w hw
  have hw' := mem_block.mp hw
  have h₀ := isRoot_of_mem_roots hw'.1
  change (h.line 1 P).eval w = 0 at h₀
  have hm := hs w hw'.2.le
  rw [h₀,map_zero,max_eq_right zero_le] at hm
  apply le_antisymm _ hm
  have hx := congrArg (eval w) (congrArg (fiber h.ι (h.e^1)) hb)
  rw [map_sub,map_mul,map_mul,map_mul,fiber_dy,fiber_dy,map_pow,fiber_x,eval_sub,eval_mul,
    eval_mul,eval_mul,eval_pow,eval_C] at hx
  rw [line,crit] at h₀ ⊢
  rw [h₀,mul_zero,sub_zero] at hx
  have hu := congrArg h.ν hx
  rw [map_mul,(h.specialize A (by decide : 0 < 1)).eval hw'.2 ha,one_mul,map_mul,
    map_pow,map_pow,pow_one] at hu
  rw [pow_one,hu,pow_one]
  apply mul_le_of_le_one_right zero_le
  simpa only [pow_one] using (h.specialize U (by decide : 0 < 1)).le hw'.2.le

theorem even_total (hp : border (drift d P) = 0) (hq : border (drift d Q) = 0)
    (ep : base P ≠ 0) (eq : base Q ≠ 0)
    (hs : h.Separation (h.line 1 P) (h.line 1 Q) 2) :
    ∃ n : ℕ, h.total 1 P Q = h.r^(2*n) := by
  have hh (z : K) : ∃ n : ℕ, h.single 1 P Q z=h.r^(2*n) := by
    rcases le_total ((base P).rootMultiplicity z) ((base Q).rootMultiplicity z) with h₁|h₁
    · exact ⟨_,even_block hp hq ep eq h₁ hs⟩
    refine ⟨_,Eq.trans ?_ (even_block hq hp eq ep h₁ hs.swap)⟩
    exact weight_swap (h.line_lift P (by decide)) (h.line_lift Q (by decide)) ep eq z
  unfold total portion part
  generalize (base P).roots.toFinset=S
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp [pieces,weight]⟩
  | @insert a S ha ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨m,hm⟩ := hh a
    refine ⟨m+n,?_⟩
    rw [pieces,Finset.sum_insert ha,weights_sum,mul_add,pow_add]
    exact congrArg₂ (·*·) hm hn

end J2.Split360.Nine
