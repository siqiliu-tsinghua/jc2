module

public import J2.ThreeEightyFour.TripleDoubleMoments

/-! # The two sets of moments force one common angular value -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.TripleColumn
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R G : Plane K} {J z v t : K} {f g : K[X]} {w a : K → K} {i : ℕ}

open scoped Classical
open TripleSixteen (SimpleOrTriple)
variable {s : Finset K} {T : K[X]}

omit [CharZero K] [IsAlgClosed K] in
theorem opposite_bound (hm : InitialMoments s w 3)
    (hn : InitialMoments s (fun z => a z*w z) 3)
    (hw : ∀ z ∈ s, w z ≠ 0) (hz : z ∈ s) (ht : a z ≠ t) :
    3 < (s.filter fun y => a y ≠ t).card := by
  let p (y : K) := (a y-t)*w y
  have hp : InitialMoments (s.filter fun y => a y ≠ t) p 3 := by
    intro j hj
    calc
      _ = ∑ y ∈ s, y^j*p y := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro y hy ha
        have he : a y = t := by
          by_contra h'
          exact ha (Finset.mem_filter.mpr ⟨hy,h'⟩)
        simp [p,he]
      _ = (∑ y ∈ s, y^j*(a y*w y))-t*∑ y ∈ s, y^j*w y := by
        rw [Finset.mul_sum,← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun y _ => by unfold p; ring
      _ = 0 := by rw [hn j hj,hm j hj,mul_zero,sub_zero]
  have hv (y : K) (hy : y ∈ s.filter fun y => a y ≠ t) : p y ≠ 0 := by
    obtain ⟨hy,hd⟩ := Finset.mem_filter.mp hy
    exact mul_ne_zero (sub_ne_zero.mpr hd) (hw y hy)
  obtain ⟨_,hd,_⟩ := hp.interpolate ⟨z,Finset.mem_filter.mpr ⟨hz,ht⟩⟩ hv
  omega

omit [IsAlgClosed K] in
theorem common_value (hs : s.card ≤ 6) (hm : InitialMoments s w 3)
    (hn : InitialMoments s (fun y => a y*w y) 3)
    (hw : ∀ y ∈ s, w y ≠ 0) (ha : ∀ y ∈ s, 3*(a y)^2-6*a y+1 = 0)
    (hz : z ∈ s) : ∀ y ∈ s, a y = a z := by
  intro y hy
  by_contra hh
  have hx := opposite_bound hm hn hw hy hh
  have hu := opposite_bound hm hn hw hz (Ne.symm hh)
  have hs' (x y : K) (hx : x ∈ s) (hy : y ∈ s) (he : a x ≠ a y) :
      a x+a y = 2 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr he)
    linear_combination (ha x hx-ha y hy)/3
  have hd : Disjoint (s.filter fun x => a x ≠ a y) (s.filter fun x => a x ≠ a z) := by
    apply Finset.disjoint_left.mpr
    intro x h₁ h₂
    obtain ⟨hx,hl⟩ := Finset.mem_filter.mp h₁
    have hr := (Finset.mem_filter.mp h₂).2
    apply hh
    linear_combination hs' x y hx hy hl - hs' x z hx hz hr
  have ht := Finset.card_le_card (Finset.union_subset
    (Finset.filter_subset (fun x => a x ≠ a y) s) (Finset.filter_subset (fun x => a x ≠ a z) s))
  rw [Finset.card_union_of_disjoint hd] at ht
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem linear_moments (hm : InitialMoments s w 4) (hd : T.natDegree ≤ 1)
    (ht : ∀ z ∈ s, T.eval z = w z*(derivative (nodes s)).eval z) :
    InitialMoments s (fun z => (derivative (nodes s)).eval z*w z^2) 3 := by
  intro j hj
  calc
    _ = T.coeff 1*(∑ z ∈ s, z^(j+1)*w z)+T.coeff 0*(∑ z ∈ s, z^j*w z) := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z hz => ?_
      have he := ht z hz
      conv_lhs at he => rw [eq_X_add_C_of_natDegree_le_one hd,eval_add,eval_mul,eval_C,eval_X,eval_C]
      rw [pow_succ]
      linear_combination -z^j*w z*he
    _ = 0 := by rw [hm (j+1) (by omega),hm j (by omega)];ring

omit [CharZero K] [IsAlgClosed K] in
theorem vanishing_nodes (hz : z ∈ s) : (nodes s).eval z = 0 := by
  rw [nodes_split hz]
  simp

theorem uniform (h : Data 3 4 4 3 20 5 P Q R f J) (hs : SimpleOrTriple f)
    (ht : ∀ z ∈ group f 3, Sample P Q f z J (w z) (a z))
    (hm : InitialMoments (group f 3) w 4) (hd : T.natDegree ≤ 1)
    (he : ∀ z ∈ group f 3, T.eval z = w z*(derivative (nodes (group f 3))).eval z)
    (hc : (group f 3).card ≤ 6) (hz : z ∈ group f 3) :
    ∀ y ∈ group f 3, a y = a z := by
  refine common_value hc (linear_moments hm hd he) ?_
    (fun y hy => mul_ne_zero (nodes_simple hy) (pow_ne_zero _ (ht y hy).vn))
    (fun y hy => (ht y hy).law) hz
  intro j hj
  have hv := derivative_moments h hs ht ((nodes_monic (group f 3)).mul (monic_X_pow j))
    (by rw [natDegree_mul (nodes_monic _).ne_zero (monic_X_pow j).ne_zero,
      nodes_degree,natDegree_X_pow];omega)
    (fun y hy => by rw [eval_mul,vanishing_nodes hy,zero_mul])
  rw [← hv]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [derivative_mul,eval_add,eval_mul,eval_mul,vanishing_nodes hy,eval_pow,eval_X]
  ring

end J2.ThreeEightyFour.TripleColumn
