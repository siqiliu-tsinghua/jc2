module

public import J2.TwoFiftyFive.Four
public import J2.Opposite.Masses

/-! # Counting each fourfold orbit once in the weighted sum -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R : Plane K}
    {J a : K} {L f : Polynomial K}
open scoped Classical

omit [CharZero K] [IsAlgClosed K] in
theorem double_ne (h : Orbits f L 4 1) (ha : a ∈ doubles L) : a ≠ 0 := by
  rintro rfl
  rw [mem_doubles,rootMultiplicity_eq_zero h.nz] at ha
  contradiction

theorem four_orbits (g : Four P Q R f J) (h : Orbits f L 4 1)
    (hu : Cover.Character 17 4 34 P) (hv : Cover.Character 17 4 51 Q)
    (ht : ∀ z, f.rootMultiplicity z ≤ 2) :
    ∃ W : K → K, (∑ a ∈ doubles L, W a) = 0 ∧ ∀ a ∈ doubles L,
      ∃ z : K, z ≠ 0 ∧ z^4 = a ∧ 9*(W a)^3*(amplitude f 2 z)^2 = -J*z^6 := by
  obtain ⟨w,hw,hc,he⟩ := four_sum g h.order_zero hu hv ht
  choose p hp using fun a : K => IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 4)
  have hn (a : K) (ha : a ∈ doubles L) : p a ≠ 0 := by
    intro h'
    have := hp a
    rw [h',zero_pow (by decide : 4 ≠ 0)] at this
    exact double_ne h ha this.symm
  have hm (a : K) (ha : a ∈ doubles L) : p a ∈ doubles f := by
    rw [mem_doubles,h.order (hn a ha),hp]
    exact mem_doubles.mp ha
  refine ⟨fun a => w (p a),?_,fun a ha => ⟨p a,hn a ha,hp a,he _ (hm a ha)⟩⟩
  have hmap (z : K) (hz : z ∈ doubles f) : z^4 ∈ doubles L := by
    have hzn : z ≠ 0 := by
      rintro rfl
      rw [mem_doubles,h.order_zero] at hz
      contradiction
    rwa [mem_doubles,← h.order hzn,← mem_doubles]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun z : K => z^4) hmap] at hw
  apply mul_left_cancel₀ (by norm_num : (4:K) ≠ 0)
  rw [mul_zero,← hw,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hset : ((doubles f).filter fun z => z^4 = a) = (X^4-C a).roots.toFinset := by
    ext z
    rw [Finset.mem_filter,Multiset.mem_toFinset,mem_roots (X_pow_sub_C_ne_zero (by decide) a),
      IsRoot,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero]
    refine and_iff_right_of_imp fun hx => ?_
    have hz : z ≠ 0 := by rintro rfl; simp [(double_ne h ha).symm] at hx
    rw [mem_doubles,h.order hz,hx]
    exact mem_doubles.mp ha
  have hw' (z : K) (hz : z ∈ (doubles f).filter fun z => z^4 = a) : w z = w (p a) := by
    obtain ⟨hz,hz'⟩ := Finset.mem_filter.mp hz
    exact hc z hz (p a) (hm a ha) ((hp a).trans hz'.symm)
  rw [Finset.sum_congr rfl hw',Finset.sum_const,hset,fiber_card (by decide) (double_ne h ha),
    nsmul_eq_mul,Nat.cast_ofNat]

end J2.TwoFiftyFive
