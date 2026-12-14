module

public import J2.TwoTwentyEight.Marks
public import J2.OneFortySeven.Scale

/-! # Local sevenfold data with a cleared quotient on the initial face -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Check OneSixtyEight.Seven MvPolynomial

variable {K : Type*} [Field K] {P Q Z : Plane K} {m J d s : K} {σ : ℕ → K}

/-- The initial data of a terminal sevenfold point. Only the leading
part of the denominator clearing is needed here. -/
structure Site (P Q Z : Plane K) (m J : K) : Prop where
  mn : m ≠ 0
  jn : J ≠ 0
  p : Bound (inward 1 2) P (-14)
  q : Bound (inward 1 2) Q (-21)
  z : Bound (inward 1 2) Z (-14)
  left : entry P 0 14 = m^2
  right : entry Q 0 21 = m^3
  source : localJac 8 12 P Q = C J*x K^17
  rel : ∀ i j : ℕ, i < 8 → 2*i+j = 28 → entry Q i (j-7) = entry (P*Z) i j

namespace Site

theorem rescale (h : Site P Q Z m J) (hn : s ≠ 0) :
    Site (dilate s 1 1 P) (dilate s 1 1 Q) (dilate s 1 1 Z) m (J*s^17) := by
  refine ⟨h.mn,mul_ne_zero h.jn (pow_ne_zero _ hn),h.p.dilate _ _ _,h.q.dilate _ _ _,
    h.z.dilate _ _ _,by simp [entry_dilate,h.left],by simp [entry_dilate,h.right],
    by simpa using localJac_dilate h.source s 1 1 1,?_⟩
  intro i j hi hj
  have he : dilate s 1 1 P*dilate s 1 1 Z = dilate s 1 1 (P*Z) := by simp [dilate]
  rw [he,entry_dilate,entry_dilate,h.rel i j hi hj,one_pow,one_pow]

theorem record (h : Site P Q Z m J) :
    Actual P Q Z m⁻¹ (fun k => vector P Q Z m⁻¹ (decode k)) := by
  refine ⟨⟨h.p,?_⟩,⟨h.q,?_⟩,⟨h.z,?_⟩⟩
  · intro i j hj
    rw [value_label _ (by omega),Nat.zero_add,vector,ite_eq_left (by omega),
      show 14-2*i=j by omega]
  · intro i j hj
    rw [value_label _ (by omega),vector,ite_eq_right (by omega),ite_eq_left (by omega),
      Nat.add_sub_cancel_left,show 21-2*i=j by omega]
  · intro i j hj
    rw [value_label _ (by omega),vector,ite_eq_right (by omega),ite_eq_right (by omega),
      Nat.add_sub_cancel_left,show 14-2*i=j by omega]

theorem frame (h : Site P Q Z m J) (a : Actual P Q Z m⁻¹ σ) : Frame σ := by
  refine ⟨?_,?_,?_,a.last h.source h.jn (inv_ne_zero h.mn)⟩
  · intro i j
    unfold system
    split
    · rename_i ht
      rw [pt,qt,a.p.bracket a.q (by omega),h.source,
        show y K*(C J*x K^17) = C J*(x K^17*y K^1) by ring,
        entry_monomial,ite_eq_right ht.2,mul_zero]
    split
    · rename_i ht
      have hadd (p q : Row) : rowValue σ (p++q) = rowValue σ p+rowValue σ q :=
        by simp [rowValue]
      rw [hadd,pt,qt,zt,row_pair,← scalar,a.q.slot (by omega),a.p.mul a.z (by omega),
        h.rel i j ht.1 ht.2.2]
      simp only [value_one]
      push_cast
      ring
    rfl
  · rw [a.p.read 0 14 rfl,h.left,← mul_pow,inv_mul_cancel₀ h.mn,one_pow]
  · rw [a.q.read 0 21 rfl,h.right,← mul_pow,inv_mul_cancel₀ h.mn,one_pow]

theorem constant (h : Site P Q Z m J) (a : Actual P Q Z m⁻¹ σ) :
    value σ 101*value σ 197*m^5 = J := by
  have he := a.p.bracket a.q (by decide : 2*17+1*1 ≤ 14+21) 8 12
  rw [h.source,show y K*(C J*x K^17) = C J*(x K^17*y K^1) by ring,entry_monomial,
    ite_eq_left ⟨rfl,rfl⟩,← pt,← qt,
    show localRow 8 12 pt qt 17 1 = [(101,197,1)] by decide +kernel] at he
  simp only [rowValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    Int.cast_one,one_mul] at he
  rw [he]
  field_simp [h.mn]

end Site

/-- The scale d is the inverse dilation taking the quotient coefficients
of orders four and five to the same value. -/
structure Calibrated (P Z : Plane K) (m J d : K) (σ : ℕ → K) : Prop where
  dn : d ≠ 0
  frame : Frame σ
  same : value σ 257 = value σ 263
  constant : value σ 101*value σ 197*m^5*d^17 = J
  mother : ∀ i j, 2*i+1*j = 14 → entry P i j = m^2*d^i*value σ (label i)
  quotient : ∀ i j, 2*i+1*j = 14 → entry Z i j = m*d^i*value σ (label (32+i))

theorem Site.normalize [CharZero K] (h : Site P Q Z m J) :
    ∃ d σ, Calibrated P Z m J d σ := by
  have f := h.frame h.record
  have h₄ : entry Z 4 6 ≠ 0 := fun he =>
    f.fourth (by rw [h.record.z.read 4 6 rfl,he,mul_zero])
  have h₅ : entry Z 5 4 ≠ 0 := fun he =>
    f.fifth (by rw [h.record.z.read 5 4 rfl,he,mul_zero])
  let s := entry Z 4 6 / entry Z 5 4
  have hs : s ≠ 0 := div_ne_zero h₄ h₅
  have g := h.rescale hs
  refine ⟨s⁻¹,_,inv_ne_zero hs,g.frame g.record,?_,?_,?_,?_⟩
  · change value _ (label (32+4)) = value _ (label (32+5))
    rw [g.record.z.read 4 6 rfl,g.record.z.read 5 4 rfl,entry_dilate,entry_dilate,
      one_pow,one_pow,mul_one,mul_one,one_mul,one_mul,pow_succ s 4,mul_assoc,
      show s*entry Z 5 4 = entry Z 4 6 from div_mul_cancel₀ _ h₅]
  · rw [g.constant g.record,mul_assoc,← mul_pow,mul_inv_cancel₀ hs,one_pow,mul_one]
  · intro i j hij
    have he := g.record.p.read i j hij
    rw [Nat.zero_add] at he
    rw [he,entry_dilate,one_pow,inv_pow,inv_pow]
    field_simp [h.mn]
  · intro i j hij
    rw [g.record.z.read i j hij,entry_dilate,one_pow,inv_pow]
    field_simp [h.mn]

end J2.TwoTwentyEight
