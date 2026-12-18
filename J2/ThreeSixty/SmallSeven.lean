module

public import J2.ThreeSixty.Table
public import J2.ThreeNineteen.Seven

/-! # An additional third-order pole on a second horizontal component -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixty
open Polynomial Residue Poles
open scoped Classical

open Sieve
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}

theorem sevenSmall (g : Routed P Q H z 3 5 63 9 24 9 3 1 3 2 7 ⟨24,3,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  have hp := h.minimal.horizontal h.left
  have hq := h.minimal.horizontal_right h.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by decide) hq.bound
  have ha := pow_ne_zero n h.top_orders.1
  have hd := mul_ne_zero ha h.top_orders.1
  have hn := (ThreeNineteen.seven_pole g.toBranch hp hq hr hd).1
  obtain ⟨t,ht,he⟩ := h.large_pole hr ha hn (by decide : 7*9 ≤ 63)
    (by decide : 11+63 < 11*7)
  obtain ⟨L,w,M,B,u,v,D,c,k,path,hg,hw,hm⟩ := h.screened ht (lo := 360) (hi := 360)
    (by decide) (by decide)
  have hs : (sites (afterNine 360 360) 3 5 63 9).all (fun t =>
      decide (t.1 = Edge.mk 24 9 3 1 3 2 7 ∧ t.2.endpoint = 24)) = true := by
    rw [to360]
    decide +kernel
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true (List.all_eq_true.mp hs _ hm)
  change path.endpoint = 24 at h₂
  simp only [Edge.mk.injEq] at h₁
  rcases h₁ with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have h' := h.translate t
  have hu := (ThreeNineteen.seven_pole hg.toBranch (h'.minimal.horizontal h'.left)
    (h'.minimal.horizontal_right h'.right) (hr.translate t) (by
      rw [slice_translateX,← mul_comp]
      exact mt comp_X_add_C_eq_zero_iff.mp hd)).2
  rw [slice_translateX,slice_translateX,← mul_comp,order_comp hd (by simp),
    order_comp hn (by simp),eval_add,eval_X,eval_C,zero_add] at hu
  norm_num at he hu
  omega

end J2.ThreeSixty
