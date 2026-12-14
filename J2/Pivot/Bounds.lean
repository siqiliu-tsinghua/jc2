module

public import J2.Pivot.Transport

/-! # Estimating a critical product from selected centers and a bound for all remaining roots -/

@[expose] public section
noncomputable section
namespace J2.Pivot
open Polynomial

variable {K L : Type*} [Field K] [Field L] {P Q : Plane K} {E D : ℤ} {J : K} {m n i j d : ℕ}

namespace Point
open scoped Classical
variable (h : Point K L)

theorem separate_local (hi : 0 < i)
    (he : localJac E D P Q = MvPolynomial.C J*x K^n) (hj : J ≠ 0) :
    h.Separation (h.line i P) (h.line i Q) (i*n) := by
  refine Separation.of_eq (neg_ne_zero.mpr hj) ?_
  intro z hz
  refine ⟨_,_,(h.specialize (radial D Q) hi).le hz,(h.specialize (radial E P) hi).le hz,?_⟩
  have hv := congrArg (eval z) (congrArg (fiber h.ι (h.e^i)) he)
  rw [localJac,map_sub,map_mul,map_mul,fiber_dy,fiber_dy,
    eval_sub,eval_mul,eval_mul,map_mul,map_pow,fiber_x,fiber_C,eval_mul,eval_C,eval_pow,eval_C] at hv
  rw [map_neg,neg_mul,pow_mul,← hv,line,line,crit,crit]
  ring

theorem separate_jac (hi : 0 < i)
    (he : jac P Q = MvPolynomial.C J*x K^n) (hj : J ≠ 0) :
    h.Separation (h.line i P) (h.line i Q) (i*n) := by
  refine Separation.of_eq (neg_ne_zero.mpr hj) ?_
  intro z hz
  refine ⟨_,_,(h.specialize (MvPolynomial.pderiv 0 Q) hi).le hz,
    (h.specialize (MvPolynomial.pderiv 0 P) hi).le hz,?_⟩
  have hv := congrArg (eval z) (congrArg (fiber h.ι (h.e^i)) he)
  rw [jac,map_sub,map_mul,map_mul,fiber_dy,fiber_dy,
    eval_sub,eval_mul,eval_mul,map_mul,map_pow,fiber_x,fiber_C,eval_mul,eval_C,eval_pow,eval_C] at hv
  rw [map_neg,neg_mul,pow_mul,← hv,line,line,crit,crit]
  ring

theorem any_part {s : Multiset L} (hs : s ≤ h.portion i P)
    (sep : h.Separation (h.line i P) (h.line i Q) m) :
    h.r^(m*s.card) ≤ h.weight s (h.line i Q) := by
  rw [pow_mul]
  apply weights_lower
  intro z hz
  have hu := Multiset.mem_of_le hs hz
  have hn := sep z (portion_unit hu)
  have he : (h.line i P).eval z = 0 :=
    isRoot_of_mem_roots (Multiset.mem_of_le (h.portion_le i P) hu)
  rw [he,map_zero,max_eq_right zero_le] at hn
  exact hn

theorem pieces_lower (i : ℕ) (P Q : Plane K) (S : Finset K) (M : K → ℕ)
    (hs : ∀ z ∈ S, h.r^(M z) ≤ h.single i P Q z) :
    h.r^(∑ z ∈ S, M z) ≤ h.weight (h.pieces (h.line i P) S) (h.line i Q) := by
  induction S using Finset.induction_on with
  | empty => simp [pieces,weight]
  | @insert a S ha ih =>
    rw [pieces,Finset.sum_insert ha,Finset.sum_insert ha,pow_add,weights_sum]
    exact mul_le_mul' (hs a (Finset.mem_insert_self ..))
      (ih fun z hz => hs z (Finset.mem_insert_of_mem hz))

variable [IsAlgClosed K] [IsAlgClosed L]

theorem all_lower (hi : 0 < i) (hf : base P ≠ 0)
    (sep : h.Separation (h.line i P) (h.line i Q) m) :
    h.r^(m*(base P).natDegree) ≤ h.total i P Q := by
  rw [← h.portion_card hi hf]
  exact h.any_part le_rfl sep

theorem estimate (hi : 0 < i) (hf : base P ≠ 0)
    (sep : h.Separation (h.line i P) (h.line i Q) m)
    (S : Finset K) (M : K → ℕ)
    (hs : ∀ z ∈ S, 0 < (base P).rootMultiplicity z)
    (hu : ∀ z ∈ S, h.r^(M z) ≤ h.single i P Q z) :
    h.r^((∑ z ∈ S, M z) + m*((base P).natDegree-∑ z ∈ S, (base P).rootMultiplicity z))
      ≤ h.total i P Q := by
  have ht : S ⊆ (base P).roots.toFinset := fun z hz =>
    Multiset.mem_toFinset.mpr ((mem_roots hf).mpr ((rootMultiplicity_pos hf).mp (hs z hz)))
  have hh : h.pieces (h.line i P) S ≤ h.portion i P :=
    Finset.sum_le_sum_of_subset ht
  let t := h.portion i P - h.pieces (h.line i P) S
  have he : h.pieces (h.line i P) S+t = h.portion i P :=
    (add_comm _ _).trans (Multiset.sub_add_cancel hh)
  have hc : t.card = (base P).natDegree-∑ z ∈ S, (base P).rootMultiplicity z := by
    rw [show t = _ from rfl,Multiset.card_sub hh,h.portion_card hi hf,
      (h.line_lift P hi).pieces_count hf]
  rw [total,← he,weights_sum,pow_add,← hc]
  exact mul_le_mul' (h.pieces_lower i P Q S M hu)
    (h.any_part (Multiset.sub_le_self _ _) sep)

theorem total_cross (hi : 0 < i) (hf : base P ≠ 0)
    (hd : (h.line i P).natDegree = (base P).natDegree) :
    h.total i P Q = h.cross (h.e^i) P Q := by
  have he := Multiset.eq_of_le_of_card_le (h.portion_le i P) (by
    rw [h.portion_card hi hf,← (IsAlgClosed.splits _).natDegree_eq_card_roots,hd])
  rw [total,he]
  rfl

end Point

end J2.Pivot
