module

public import J2.Split360.Nine.Ratio
public import J2.Split360.Sharp

/-! # Sharp second principal minor for the 30 + 30 row -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w e x₀ y₀ J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}
open RationalMinors Minors

namespace Board
variable (h : Board P Q T b u v J)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem rightOrders :
    slice Q 60 ≠ 0 ∧ (slice Q 60).natDegree = 5*60 ∧
    ∀ z : K, (slice Q 60).rootMultiplicity z = 5*(row T).rootMultiplicity z := by
  obtain ⟨_,β,_,hb,_,he⟩ := h.horizontal.powers
  have hs : slice Q 60 = C β*(row T)^5 := by
    change row (stripe Q (5*12)) = _
    rw [he,map_mul,row_C,map_pow]
  have hn := mul_ne_zero (C_ne_zero.mpr hb) (pow_ne_zero 5 h.horizontal.ne)
  rw [hs]
  exact ⟨hn,by rw [natDegree_mul (C_ne_zero.mpr hb) (pow_ne_zero 5 h.horizontal.ne),natDegree_C,
    natDegree_pow,h.horizontal.degree],fun z => by rw [rootMultiplicity_mul hn,
      rootMultiplicity_C,order_pow h.horizontal.ne,zero_add]⟩

theorem atHeavy (ht : t = 0 ∨ t = b)
    (hr : Rows Q (P^2) 60 1 A M) (hd : A*slice Q 60 ≠ 0) (hj : j ≤ 1) :
    M j ≠ 0 → (A*slice Q 60).rootMultiplicity t+7 ≤
      (M j).rootMultiplicity t+(j*3+9) := by
  have hu := h.horizontal
  obtain ⟨H,z,g⟩ := site12 hu h.centered (t := t) (by
    rcases ht with rfl|rfl;exact hu.order_zero h.centered;exact h.second)
  obtain ⟨R,ht',he'⟩ := hr.translate t j (by omega)
  rw [map_pow] at ht'
  have hh := hu.translate t
  have hd' : A.comp (X+C t)*slice (translateX t Q) 60 ≠ 0 := by
    rw [slice_translateX,← mul_comp]; exact mt comp_X_add_C_eq_zero_iff.mp hd
  obtain ⟨p,q,J,hp,hq,hf⟩ := Cover.face_coordinates g.toBranch
  have hx := pole g.toBranch (hh.minimal.horizontal_right hh.right) ht' hd' hj hp hq hf
  dsimp only at he'
  rw [he',slice_translateX,← mul_comp] at hx
  intro hn
  have h₁ := hx.2 (mt comp_X_add_C_eq_zero_iff.mp hn)
  rwa [order_comp hd (by simp),order_comp hn (by simp),eval_add,eval_X,eval_C,zero_add] at h₁

omit [IsAlgClosed K] in
theorem light (ht : t ≠ 0) (ht' : t ≠ b) : (slice Q 60).rootMultiplicity t ≤ 20 := by
  have hl := three_orders h.horizontal.ne ht ht' h.left.symm
  rw [h.horizontal.order_zero h.centered,h.second,h.horizontal.degree] at hl
  rw [h.rightOrders.2.2]
  omega
theorem nonzero (hr : Rows Q (P^2) 60 1 A M) (hd : A*slice Q 60 ≠ 0)
    (h₀ : M 0 = 0) : M 1 ≠ 0 := by
  intro h₁
  have hy := h.horizontal.minimal.horizontal_right h.horizontal.right
  obtain ⟨H,z,g⟩ := site12 h.horizontal h.centered (h.horizontal.order_zero h.centered)
  simp only [translateX,map_zero,add_zero,subst_id] at g
  obtain ⟨p,q,J,hp,hq,hf⟩ := Cover.face_coordinates g.toBranch
  obtain ⟨R,hR,hR'⟩ := hr 0 (by decide)
  obtain ⟨W,hW,hW'⟩ := hr 1 (by decide)
  exact linear (shape g.toBranch hf) (pow_ne_zero 3 g.root_ne)
    ((pole g.toBranch hy hR hd (by decide) hp hq hf).1 (hR'.trans h₀))
    ((pole g.toBranch hy hW hd (by decide) hp hq hf).1 (hW'.trans h₁))

theorem budget (hr : Rows Q (P^2) 60 1 A M) (hd : A*slice Q 60 ≠ 0) :
    (principal M 2).det ≠ 0 ∧
    2*(A*slice Q 60).natDegree ≤ (principal M 2).det.natDegree+20 := by
  have hs := h.horizontal
  have hy := (hs.minimal.horizontal_right hs.right).bound
  have hpow : Powered Q (P^2) := ⟨Q,P,1,2,hs.minimal.keller.swap,by decide,(pow_one _).symm,rfl⟩
  have h₀ : M 0 = 0 := by
    by_contra hn
    have hn' : (principal M 1).det ≠ 0 := by rw [first];exact hn
    have hi := hr.infinity_powered hpow hy (by decide) hd (by decide) hn'
      h.rightOrders.2.1 (by decide) (total_bound hs.data.right) (by decide)
    rw [first] at hi
    have hb : (A*slice Q 60).natDegree ≤ (M 0).natDegree+2*2 := by
      refine atPair (b := b) hd hn (fun t ht => ?_) (fun t ht ht' => ?_)
      · have := h.atHeavy ht hr hd (by decide : 0 ≤ 1) hn
        omega
      have hl := h.light ht ht'
      have hf := hr.finite_powered (z := t) hpow hy hd (by decide) hn' (by omega)
      rw [first] at hf
      omega
    omega
  have hn := h.nonzero hr hd h₀
  have hh : (principal M 2).det ≠ 0 := by rw [Split360.second M h₀]; exact neg_ne_zero.mpr (pow_ne_zero _ hn)
  refine ⟨hh,?_⟩
  have hb : (A*slice Q 60).natDegree ≤ (M 1).natDegree+2*5 := by
    refine atPair (b := b) hd hn (fun t ht => ?_) (fun t ht ht' => ?_)
    · have := h.atHeavy ht hr hd (by decide : 1 ≤ 1) hn
      omega
    have hl := h.light ht ht'
    have hf := hr.finite_powered (z := t) hpow hy hd (by decide) hh (by omega)
    rw [Split360.second M h₀,show -(M 1)^2 = (M 1)^2*C (-1) by simp,
      scaled_order (pow_ne_zero _ hn) (by simp),order_pow hn] at hf
    omega
  rw [Split360.second M h₀,natDegree_neg,natDegree_pow]
  omega

theorem sharp :
    ∃ B M i, Minors.Table (atInfinity 360 Q) (atInfinity 216 P^2) B 60 2400 1 M ∧
      (∃ a : K, a ≠ 0 ∧ border (atInfinity 360 Q) = C a*border B) ∧
      (principal M 2).det.coeff i ≠ 0 ∧ i ≤ 168 := by
  have hs := h.horizontal
  have hy := (hs.minimal.horizontal_right hs.right).bound
  have hh : Bound (dir 1 1) P ↑(216:ℕ) := total_bound hs.data.left
  have hg : Bound (dir 1 1) Q ↑(360:ℕ) := total_bound hs.data.right
  obtain ⟨hd,hk,_⟩ := h.rightOrders
  have ht : (slice (reindex (dir 1 1) ↑(360:ℕ) 1 Q) 60).eval 0 ≠ 0 :=
    hg.dir_top (i := (slice Q 60).natDegree) (by decide) (by rw [hk];decide)
      (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hd)
  obtain ⟨A,M,hA,t⟩ := rows (Q := P^2) hy (by decide) hd 1
  obtain ⟨hn,he⟩ := h.budget t (mul_ne_zero hA hd)
  obtain ⟨B,L,i,ht',hb,hi,hu⟩ := t.reverse hy (by decide) hg (hh.pow 2) ht
    (mul_ne_zero hA hd) (by decide) hn he 2400
  rw [hh.reindex_pow] at ht'
  exact ⟨B,L,i,ht',⟨_,ht,hb⟩,hi,by omega⟩


end Board

end J2.Split360.Nine
