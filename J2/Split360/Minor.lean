module

public import J2.Split360.Board
public import J2.Split360.Pole
public import J2.RationalMinors.Extreme
public import J2.OneFifty.Endgame

/-! # The denominator of the first nonzero horizontal moment -/

@[expose] public section
noncomputable section
namespace J2.Split360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w e x₀ y₀ J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}
open RationalMinors Minors

omit [CharZero K] [IsAlgClosed K] in
theorem first (M : ℕ → K[X]) : (principal M 1).det = M 0 := by
  rw [Matrix.det_fin_one];rfl

omit [CharZero K] [IsAlgClosed K] in
theorem second (M : ℕ → K[X]) (h : M 0 = 0) : (principal M 2).det = -(M 1)^2 := by
  rw [Matrix.det_fin_two]
  change M 0*M 2-M 1*M 1 = _
  rw [h,zero_mul,zero_sub,sq]

omit [CharZero K] in
theorem atPair (hf : f ≠ 0) (hg : g ≠ 0)
    (hh : ∀ t : K, t = 0 ∨ t = b → f.rootMultiplicity t ≤ g.rootMultiplicity t+k)
    (hl : ∀ t : K, t ≠ 0 → t ≠ b → f.rootMultiplicity t ≤ g.rootMultiplicity t) :
    f.natDegree ≤ g.natDegree+2*k := by
  have hx : pair b^k ≠ 0 := pow_ne_zero _ (mul_ne_zero X_ne_zero (X_sub_C_ne_zero _))
  have ht : f ∣ g*pair b^k := by
    apply GD.dvd_of_orders hf
    intro t
    rw [rootMultiplicity_mul (mul_ne_zero hg hx),order_pow (show pair b ≠ 0 from
      mul_ne_zero X_ne_zero (X_sub_C_ne_zero _))]
    by_cases hm : t = 0 ∨ t = b
    · have hy : (pair b).IsRoot t := by rcases hm with rfl | rfl <;> simp [pair]
      exact (hh t hm).trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _
        ((rootMultiplicity_pos (show pair b ≠ 0 from mul_ne_zero X_ne_zero
          (X_sub_C_ne_zero _))).mpr hy)) _)
    push Not at hm
    exact (hl t hm.1 hm.2).trans (Nat.le_add_right _ _)
  have hd := natDegree_le_of_dvd ht (mul_ne_zero hg hx)
  rw [natDegree_mul hg hx,natDegree_pow,pair,natDegree_mul X_ne_zero (X_sub_C_ne_zero _),
    natDegree_X,natDegree_X_sub_C,mul_comm k] at hd
  exact hd

namespace Board
variable (h : Board P Q T b e u v J)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem rightOrders :
    slice Q 60 ≠ 0 ∧ (slice Q 60).natDegree = 5*60 ∧
    ∀ z : K, (slice Q 60).rootMultiplicity z = 4*(row T).rootMultiplicity z := by
  obtain ⟨_,β,_,hb,_,he⟩ := h.horizontal.powers
  have hs : slice Q 60 = C β*(row T)^4 := by
    change row (stripe Q (4*15)) = _
    rw [he,map_mul,row_C,map_pow]
  have hn := mul_ne_zero (C_ne_zero.mpr hb) (pow_ne_zero 4 h.horizontal.ne)
  rw [hs]
  exact ⟨hn,by rw [natDegree_mul (C_ne_zero.mpr hb) (pow_ne_zero 4 h.horizontal.ne),natDegree_C,
    natDegree_pow,h.horizontal.degree],fun z => by rw [rootMultiplicity_mul hn,
      rootMultiplicity_C,order_pow h.horizontal.ne,zero_add]⟩

theorem atHeavy (ht : t = 0 ∨ t = b)
    (hr : Rows Q (P^2) 60 1 A M) (hd : A*slice Q 60 ≠ 0) (hj : j ≤ 2) :
    (j = 1 → M j ≠ 0) ∧
    (M j ≠ 0 → 2*(A*slice Q 60).rootMultiplicity t+10 ≤
      2*(M j).rootMultiplicity t+(j*5+15)) := by
  have hu := h.horizontal
  obtain ⟨H,z,g⟩ := site15 hu h.centered (t := t) (by
    rcases ht with rfl|rfl;exact hu.order_zero h.centered;exact h.second)
  obtain ⟨R,ht',he'⟩ := hr.translate t j hj
  rw [map_pow] at ht'
  have hh := hu.translate t
  have hd' : A.comp (X+C t)*slice (translateX t Q) 60 ≠ 0 := by
    rw [slice_translateX,← mul_comp]; exact mt comp_X_add_C_eq_zero_iff.mp hd
  have hx := pole g.toBranch (hh.minimal.horizontal_right hh.right) ht' hd'
  dsimp only at he'
  rw [he',slice_translateX,← mul_comp] at hx
  refine ⟨fun he hz => hx.1 he (by rw [hz,zero_comp]),fun hn => ?_⟩
  have h₁ := hx.2 (mt comp_X_add_C_eq_zero_iff.mp hn)
  rwa [order_comp hd (by simp),order_comp hn (by simp),eval_add,eval_X,eval_C,zero_add] at h₁

omit [IsAlgClosed K] in
theorem light (ht : t ≠ 0) (ht' : t ≠ b) : (slice Q 60).rootMultiplicity t ≤ 20 := by
  have hl := three_orders h.horizontal.ne ht ht' h.left.symm
  rw [h.horizontal.order_zero h.centered,h.second,h.horizontal.degree] at hl
  rw [h.rightOrders.2.2]
  omega
end Board

end J2.Split360
