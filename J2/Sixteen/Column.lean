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

theorem column (h : Branch P Q H z 100 2 3 80 20 5 1 20 4 16) :
    ∃ U V R : Plane K, ∃ f J b, Column U V R f J b := by
  obtain ⟨U,V,R,u,J,t⟩ := full_class_at h (γ := 6) rfl rfl (l := 4)
    (by decide) (by decide) (by decide +kernel)
  have he (v : K) : ((GD.unitLeading (col H)).comp (X+C u)).rootMultiplicity v =
      (col H).rootMultiplicity (v+u) := by
    rw [order_comp (GD.unit_monic h.col_ne).ne_zero (by simp),eval_add,eval_X,eval_C,
      GD.unit_order h.col_ne]
  have hu : u ≠ 0 := by
    have hh := t.root
    rw [he,zero_add] at hh
    intro h₀
    rw [h₀] at hh
    have := h.col_zero
    omega
  have hw := neg_ne_zero.mpr hu
  refine ⟨_,_,_,_,_,_,t,hw,two_roots t.monic hw t.degree t.root ?_⟩
  have hh := t.others (by decide) (by decide) hw
  rw [he,neg_add_cancel] at hh ⊢
  have := h.col_zero
  omega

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
