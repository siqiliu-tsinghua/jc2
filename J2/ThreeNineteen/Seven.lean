module

public import J2.ThreeNineteen.Direct
public import J2.TwoSeventy.Seven

/-! # The degree-315 pair of sevenfold angles carries two third-order poles -/

@[expose] public section
noncomputable section
namespace J2.ThreeNineteen
open Polynomial Residue TwoForty Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}
variable {A : K[X]} {R : Plane K}

omit [CharZero K] [IsAlgClosed K] in
private theorem inside {a b : ℤ} (h : Bound (axis 1) P a) (c u : K) :
    Bound (dir (-1) 1) (center u (MvPolynomial.C c*reindex (mixed 3 1) b 1 P)) a := by
  apply Bound.subst _ (bound_x _ _) (bound_center (by decide) u)
  apply Bound.C_mul
  intro t ht
  have := reindex_y (w := mixed 3 1) b h _ ht
  rw [wt_axis] at this
  rw [wt_dir]
  omega

theorem seven_pole {d : ℕ} (g : Branch P Q H z d 3 5 24 9 3 1 3 2 7)
    (hp : Top (axis 1) P 27) (hq : Top (axis 1) Q 45)
    (hr : Fraction P Q 27 A R) (hd : A*slice P 27 ≠ 0) :
    slice R 26 ≠ 0 ∧ (A*slice P 27).rootMultiplicity 0 ≤ (slice R 26).rootMultiplicity 0+3 := by
  obtain ⟨hz,ho⟩ := g.single_orbit (l := 1) (by decide) (by decide +kernel)
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates g
  let F := GD.unitLeading (col H)
  let U := MvPolynomial.C a*reindex (mixed 3 1) 9 1 P
  let V := MvPolynomial.C b*reindex (mixed 3 1) 15 1 Q
  have h₀ : InnerSeven (center (z^3) U) (center (z^3) V) (F.comp (X+C (z^3))) J := by
    refine ⟨hf.translate _,?_,?_,inside hp.bound a _,inside hq.bound b _⟩
    · rw [order_comp hf.monic.ne_zero (by rw [map_add,derivative_C]; simp),eval_add,eval_X,eval_C,zero_add,hz]
    intro t ht
    rw [order_comp hf.monic.ne_zero (by rw [map_add,derivative_C]; simp),eval_add,eval_X,eval_C]
    exact ho _ (by simpa)
  have ht : (slice U 27).eval 0 = 1 := by
    rw [slice_border,show border U = F^3 from hf.first,
      ← (show (F^3).natDegree = 27 by rw [natDegree_pow,show F.natDegree = 9 from hf.degree]),
      coeff_natDegree,(hf.monic.pow 3).leadingCoeff]
  obtain ⟨L,W,hw,_,hx⟩ := hr.cover hp (by decide) g.edge.pos g.leading_left.bound
    g.leading_right.bound ha hb (e := 9) rfl (by decide : 0 < 300) (ht.trans_ne one_ne_zero)
  have h₁ : X^6 ∣ slice W 26 := X_pow_dvd_iff.mpr fun i hi => by
    rw [slice_coeff]
    exact TwoSeventy.early hf hz ho hw hi
  have h₂ : (slice W 26).coeff 6 ≠ 0 := by
    rw [slice_coeff]
    exact h₀.pole ⟨_,_,hw.shift _,shift_entry hw.low (by decide) _ 6⟩
  obtain ⟨hn,he⟩ := hx.ramified_order (by decide) hd (by decide : 6 < 300) h₁ h₂
  exact ⟨hn,by norm_num at he; omega⟩

theorem fifth (g : Routed P Q H z 3 5 54 9 24 9 3 1 3 2 7 ⟨24,3,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  have hp := h.minimal.horizontal h.left
  have hq := h.minimal.horizontal_right h.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by decide) hq.bound
  have ha := pow_ne_zero n h.top_orders.1
  have hd := mul_ne_zero ha h.top_orders.1
  have hn := (seven_pole g.toBranch hp hq hr hd).1
  obtain ⟨t,ht,he⟩ := h.large_pole hr ha hn (by decide : 6*9 ≤ 54)
    (by decide : 12+54 < 12*6)
  obtain ⟨L,w,M,B,u,v,D,c,k,path,hg,hw,hm⟩ := h.screened ht (lo := 315) (hi := 319)
    (by decide) (by decide)
  have hs : (sites (afterNine 315 319) 3 5 54 9).all (fun t =>
      decide (t.1 = Edge.mk 24 9 3 1 3 2 7 ∧ t.2.endpoint = 24)) = true := by
    rw [to319]
    decide +kernel
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true (List.all_eq_true.mp hs _ hm)
  change path.endpoint = 24 at h₂
  simp only [Edge.mk.injEq] at h₁
  rcases h₁ with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have h' := h.translate t
  have hu := (seven_pole hg.toBranch (h'.minimal.horizontal h'.left)
    (h'.minimal.horizontal_right h'.right) (hr.translate t) (by
      rw [slice_translateX,← mul_comp]
      exact mt comp_X_add_C_eq_zero_iff.mp hd)).2
  rw [slice_translateX,slice_translateX,← mul_comp,order_comp hd (by simp),
    order_comp hn (by simp),eval_add,eval_X,eval_C,zero_add] at hu
  norm_num at he hu
  omega

end J2.ThreeNineteen
