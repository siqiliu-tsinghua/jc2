module

public import J2.TwoFiftyTwo.Levels.Points
public import J2.Residue.Horizontal
public import J2.Transfer.Infinity

/-! # Sharp decay at the two levels of mass fifteen -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Levels
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T R : Plane K} {z t : K} {r k j : ℕ} {A : Polynomial K}

theorem Profile.sharp (a : Profile K r k j) (h : Horizontal P Q T r 7 30 6)
    (g : Branch P Q H z 36 r 7 15 6 3 1 3 2 k) (hr : Fraction P Q (r*6) A R)
    (ha : A ≠ 0) :
    slice R (r*6-1) ≠ 0 ∧ (slice R (r*6-1)).natDegree+5 = (A*slice P (r*6)).natDegree := by
  have hd := mul_ne_zero ha h.top_orders.1
  have hw := (a.pole g (h.minimal.horizontal h.left) hr hd).1
  refine ⟨hw,(h.infinity hr ha hw (by decide : 0 < 5) (by decide)).antisymm ?_⟩
  by_contra! hl
  obtain ⟨t,ht,hv⟩ := h.large_pole_of_decay hr ha hw (k := 6) hl (by decide : 7+30 < 7*6)
  obtain ⟨_,ho,U,w,u⟩ := a.shape.place h ht
  have hh := h.translate t
  have hi := a.pole u (hh.minimal.horizontal hh.left) (hr.translate t)
  rw [slice_translateX,slice_translateX,← mul_comp] at hi
  have he := (hi (mt comp_X_add_C_eq_zero_iff.mp hd)).2
  rw [order_comp hd (by simp),order_comp hw (by simp),eval_add,eval_X,eval_C,zero_add] at he
  omega

theorem Profile.deep (a : Profile K r k j) (h : Horizontal P Q T r 7 30 6)
    (g : Branch P Q H z 36 r 7 15 6 3 1 3 2 k) :
    ∃ p : Polynomial K, p.natDegree < 6 ∧
      Light.Deep 6 (r*36) (translateY p (atInfinity (r*36) P)) := by
  have hp := h.minimal.horizontal h.left
  have hq := h.minimal.horizontal_right h.right
  have hm := Nat.mul_pos h.data.left_pos h.pos
  obtain ⟨n,R,hr⟩ := fraction hp.bound hm hq.bound
  obtain ⟨hs,hd,_⟩ := h.top_orders
  have ha := pow_ne_zero n hs
  obtain ⟨hw,he⟩ := a.sharp h g hr ha
  have hb := total_bound g.degrees.left
  have ht : (slice P (r*6)).natDegree+r*6 = r*36 := by rw [hd]; omega
  have hv : r*36 = (5+1)*(r*6) := by omega
  have hh := hr.infinity_common hp.bound hm ha hs hw h.minimal.keller hb ht
    (by decide : 0 < 5) hv he
  obtain ⟨p,hl,hp',_⟩ := common_infinity h.minimal.keller hb (total_bound g.degrees.right)
    hp.bound hs ht hm (by decide : 2 ≤ 6) hv hh
  exact ⟨p,hl,hp'⟩

end J2.TwoFiftyTwo.Levels
