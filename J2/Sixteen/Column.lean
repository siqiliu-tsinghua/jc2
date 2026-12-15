module

public import J2.MomentOrder.Single
public import J2.CoverTilt.Parent
public import J2.CoverTilt.Reverse
public import J2.Poles.NestedSplit

/-! # The sixteenfold center and its one complementary root of order four -/

@[expose] public section
noncomputable section
namespace J2.Sixteen
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}
    {b : K} {a d e k n m N : ℕ}

open MomentOrder

structure Column (P Q R : Plane K) (f : K[X]) (J b : K) : Prop extends
    FullClass 2 3 20 4 20 6 16 4 P Q R f J where
  other : b ≠ 0
  shape : f = X^16*(X-C b)^4

/-- The old origin, viewed along the same arc for both members of the pair. -/
def Placed (P Q : Plane K) (b : K) : Prop :=
  ∃ p : K[X], p.eval 0 = b ∧
    Bound (inward 5 1) (subst (x K) (y K + along p) P) (-40) ∧
    Bound (inward 5 1) (subst (x K) (y K + along p) Q) (-60)

omit [CharZero K] [IsAlgClosed K] in
theorem Placed.shear (t : Placed P Q b) (hi : 0 < i) (z : K) :
    Placed (subst (x K) (shiftY i z) P) (subst (x K) (shiftY i z) Q) b := by
  obtain ⟨p,hp,hu,hv⟩ := t
  refine ⟨p-C z*X^i,by simp [hp,zero_pow hi.ne'],?_⟩
  simp only [subst_subst,shiftY,map_add,map_mul,map_pow,subst_y,subst_x,subst_C,
    map_sub,along_X,along_C,add_assoc,sub_add_cancel]
  exact ⟨hu,hv⟩

theorem column (h : Branch P Q H z 100 2 3 80 20 5 1 20 4 16) :
    ∃ U V R : Plane K, ∃ f J b, Column U V R f J b ∧ Placed U V b := by
  obtain ⟨α,β,R,J,D⟩ := Cover.full_coordinates h (γ := 6) rfl rfl
  obtain ⟨u,hu,hx,_⟩ := Cover.orbit h
  have hw := neg_ne_zero.mpr hu
  have t := D.translate u
  let F := (GD.unitLeading (col H)).comp (X+C u)
  have he (v : K) : F.rootMultiplicity v =
      (GD.unitLeading (col H)).rootMultiplicity (v+u) := by
    rw [order_comp D.monic.ne_zero (by simp),eval_add,eval_X,eval_C]
  have hr : F.rootMultiplicity 0 = 16 := by rw [he,zero_add]; exact hx _ rfl
  have hl (x : K) (hn : x ≠ 0) : F.rootMultiplicity x ≤ 4 := by
    have hh := Cover.two_orders t.monic.ne_zero hn
    rw [hr,t.degree] at hh
    unfold F
    omega
  have hs : F.rootMultiplicity (-u) = 4 := by
    refine le_antisymm (hl _ hw) ?_
    rw [he,neg_add_cancel,GD.unit_order h.col_ne]
    have := h.col_zero
    omega
  refine ⟨_,_,_,F,J,-u,⟨⟨t,hr,?_,?_⟩,hw,two_roots t.monic hw t.degree hr hs⟩,?_⟩
  · intro x
    by_cases hn : x = 0
    · exact Or.inr (hn ▸ hr)
    exact Or.inl (hl x hn)
  · rw [← t.degree]
    exact group_lt t.monic.ne_zero (z := -u) (by rw [hs]; decide) (by rw [hs]; decide)
  refine ⟨C (-u),eval_C,?_⟩
  simp only [center,subst_subst,subst_x,map_add,subst_y,subst_C,along_C,map_neg,
    add_assoc,neg_add_cancel,add_zero,subst_id]
  exact ⟨Cover.original_bound h.leading_left.bound α,Cover.original_bound h.leading_right.bound β⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Column.parent (t : Column P Q R f J b) : ParentColumn P Q 40 60 32 4 6 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,⟨R,t.table⟩,?_,?_,?_,
    J,t.jn,t.equation⟩
  · rw [t.second]; exact pow_ne_zero _ t.monic.ne_zero
  · rw [t.first,order_pow t.monic.ne_zero,t.root]
  intro z hn
  rw [t.first,order_pow t.monic.ne_zero]
  have := t.others (by decide) (by decide) hn
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem Column.rim (t : Column P Q R f J b) :
    border P = C 1*(X^32*expand K 1 ((X-C b)^8)) := by
  rw [t.first,t.shape,mul_pow,← pow_mul,← pow_mul,expand_one,map_one,one_mul]

omit [CharZero K] [IsAlgClosed K] in
theorem Column.shear (t : Column P Q R f J b) (hi : 0 < i) (ht : i ≤ 6) (z : K) :
    Column (subst (x K) (shiftY i z) P) (subst (x K) (shiftY i z) Q)
      (subst (x K) (shiftY i z) R) f J b :=
  ⟨t.toFullClass.shear hi ht z,t.other,t.shape⟩

end J2.Sixteen
