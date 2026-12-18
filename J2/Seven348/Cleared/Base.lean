module

public import J2.Seven348.Input
public import J2.TwoTwentyEight.Cleared
public import J2.Moment.Charts

/-! # The simple nodes and common denominator at sevenfold sites -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Cleared
open Polynomial Poles Residue
open scoped Classical

open TwoTwentyEight (Site weight_dvd)

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R Z : Plane K}
    {f M B D E : K[X]} {J z r ε : K} {s : Finset K} {i j k n : ℕ}

structure Sites (P Q R : Plane K) (f : K[X]) (J : K) (s : Finset K) (M : K[X]) : Prop
    extends Pair P Q R f J where
  order : ∀ z ∈ s, f.rootMultiplicity z = 7
  light : ∀ z ∉ s, f.rootMultiplicity z ≤ 1
  top : M.Monic
  factor : f = nodes s^7*M
  unit : ∀ z ∈ s, M.eval z ≠ 0

omit [CharZero K] in
theorem sites (h : Pair P Q R f J) (ho : ∀ z ∈ s, f.rootMultiplicity z = 7)
    (hl : ∀ z ∉ s, f.rootMultiplicity z ≤ 1) : ∃ M, Sites P Q R f J s M := by
  have hs : group f 7 = s := by
    ext z
    rw [mem_group (by decide : 0 < 7)]
    exact ⟨fun he => by by_contra hn; have := hl _ hn; omega,ho z⟩
  obtain ⟨M,hm,hf,hn⟩ := group_factor h.monic (by decide : 0 < 7)
  rw [hs] at hf
  refine ⟨M,h,ho,hl,hm,hf,?_⟩
  intro z hz he
  have hh := (rootMultiplicity_pos hm.ne_zero).mpr he
  rw [hn,ite_eq_left (ho _ hz)] at hh
  omega

def den (s : Finset K) : Plane K := vertical (nodes s^7)

omit [CharZero K] [IsAlgClosed K] in
theorem den_monic (hs : 7*s.card = n) : MonicY (den s) n :=
  monic_vertical ((nodes_monic s).pow 7) (by rw [natDegree_pow,nodes_degree,hs])

omit [CharZero K] [IsAlgClosed K] in
theorem den_box (hs : 7*s.card = n) : Moment.Box (den s) 0 n := by
  refine ⟨?_,(den_monic hs).bound⟩
  intro a ha
  rw [wt_axis]
  by_contra! hn
  apply MvPolynomial.mem_support_iff.mp ha
  have he : entry (den s) (a 0) (a 1) = 0 := by
    rw [den,← coeffX_coeff,coeffX_vertical,ite_eq_right (by omega),coeff_zero]
  rwa [entry,idx_eta] at he

omit [CharZero K] [IsAlgClosed K] in
theorem shift (hz : z ∈ s) :
    ∃ L : K[X], (nodes s).comp (X+C z) = X*L ∧
      L.eval 0 = (derivative (nodes s)).eval z := by
  refine ⟨(nodes (s.erase z)).comp (X+C z),?_,?_⟩
  · rw [nodes_split hz,mul_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right]
  rw [eval_comp,eval_add,eval_X,eval_C,zero_add,nodes_derivative hz]

omit [CharZero K] [IsAlgClosed K] in
theorem lead (hz : z ∈ s) (he : coeffX Z i = nodes s^k*B) :
    entry (center z Z) i k = ((derivative (nodes s)).eval z)^k*B.eval z := by
  obtain ⟨L,hL,he'⟩ := shift hz
  rw [← coeffX_coeff,coeffX_center,he,mul_comp,pow_comp,hL,mul_pow,mul_assoc]
  rw [coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero,
    eval_mul,eval_pow,he',eval_comp,eval_add,eval_X,eval_C,zero_add]

omit [CharZero K] [IsAlgClosed K] in
theorem den_weight (hz : z ∈ s) :
    Bound (inward 1 2) (center z (den s)) (-7) := by
  obtain ⟨L,hL,_⟩ := shift hz
  rw [den,center_vertical,pow_comp,hL,map_pow,map_mul,vertical_X]
  have hl : Bound (inward 1 2) (vertical L) 0 := by
    intro a _
    rw [wt_inward]
    omega
  exact (((bound_y _ _).mul hl).pow 7).mono (by decide)

theorem Sites.tie (h : Sites P Q R f J s M) (hz : z ∈ s) :
    Tie (center z P) (center z Q) 2 3 7 1 2 :=
  HundredEight.seven_chart (h.chart (h.order _ hz) (by decide))

theorem Sites.quiet (h : Sites P Q R f J s M) : Moment.Quiet P (den s*Q) 48 8 := by
  apply Moment.quiet_of_charts (r := 28) h.table.monic (by decide) (by decide : 0 < 1)
    (by decide : 0 < 2) (h.source.multiple _)
  intro z k hk ht
  rw [h.first,order_pow h.monic.ne_zero] at ht
  by_cases hz : z ∈ s
  · left
    rw [h.order _ hz] at ht
    subst k
    refine ⟨(h.tie hz).first,?_,fun i hi => by omega⟩
    rw [map_mul]
    exact ((den_weight hz).mul (h.tie hz).second).mono (by decide)
  have := h.light _ hz
  rw [show k = 2 by omega]
  right
  exact ⟨by decide,fun i hi => by omega⟩

structure Clearing (P Q Z : Plane K) (s : Finset K) (n : ℕ) : Prop where
  width : 7*s.card = n
  box : Moment.Box Z 7 (n+24)
  relation : x K^8 ∣ den s*Q-P*Z

theorem Sites.clear (h : Sites P Q R f J s M) (hs : 7*s.card = n) :
    ∃ Z, Clearing P Q Z s n := by
  have hq : Bound (axis 1) Q 72 := h.table.second.axis_of_level (by decide)
  obtain ⟨Z,hy,hx,hZ⟩ := h.quiet.clear h.table.monic (by decide) ((den_monic hs).bound.mul hq)
  exact ⟨Z,hs,⟨hx,hy.mono (by omega)⟩,hZ⟩

end J2.Seven348.Cleared
