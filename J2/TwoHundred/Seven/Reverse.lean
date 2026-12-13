module

public import J2.TwoHundred.Seven.Lower
public import J2.Transfer.Cyclic
public import J2.GD.Positive.Normalize
public import J2.Approx.Nonzero

/-! # The common monic cubic on the diagonal -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K] {P Q R : Plane K} {J a z : K}
  {f g : Polynomial K} {m n k : ℕ}

theorem monic_pow_of_orders [IsAlgClosed K] (hf : f.Monic) (hn : 0 < n)
    (hd : ∀ z : K, n ∣ f.rootMultiplicity z) :
    ∃ g : Polynomial K, g.Monic ∧ f = g^n := by
  obtain ⟨c,p,hc,he⟩ := pow_of_orders hf.ne_zero hd
  have hp : p ≠ 0 := fun h => hf.ne_zero (by rw [he,h,zero_pow hn.ne',mul_zero])
  have hu := GD.unit_monic hp
  refine ⟨_,hu,(eq_of_monic_of_dvd_of_natDegree_le (hu.pow _) hf ?_ ?_)⟩
  · apply GD.dvd_of_orders (hu.pow n).ne_zero
    intro w
    rw [he,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ hp)),
      rootMultiplicity_C,zero_add,order_pow hp,order_pow hu.ne_zero,GD.unit_order hp]
  · rw [he,natDegree_C_mul hc,natDegree_pow,natDegree_pow,GD.unit_degree hp]

theorem MonicY.diagonal (h : MonicY P m) (hp : Level (dir 1 1) P m) :
    Top (dir 1 1) P m ∧ (faceCol (dir 1 1) m P).Monic ∧
      (faceCol (dir 1 1) m P).natDegree = m := by
  have hv := h.border_top
  rw [border_coeff] at hv
  have hm : idx 0 m ∈ P.support := MvPolynomial.mem_support_iff.mpr (hv.trans_ne one_ne_zero)
  have hi := h.invert hp
  have hb := hp.border_reindex 1
  simp only [dir_one,mul_one] at hi hb
  refine ⟨top_of_mem (by simpa [Level] using hp) hm (by simp [wt_idx]),?_⟩
  change border _ = faceCol _ _ _ at hb
  rw [← hb]
  exact ⟨hi.border_monic,hi.border_degree⟩

namespace TwoHundred.Seven

structure Sheet (P Q R : Plane K) (f g : Polynomial K) (a J : K) : Prop extends
    Column P Q R f a J where
  hp : Top (dir 1 1) P 45
  hq : Top (dir 1 1) Q 60
  gm : g.Monic
  gd : g.natDegree = 3
  faceP : faceCol (dir 1 1) 45 P = g^15
  faceQ : faceCol (dir 1 1) 60 Q = g^20

variable [CharZero K] [IsAlgClosed K]

theorem Column.cubic (h : Column P Q R f a J) (hp : Level (dir 1 1) P 45)
    (hq : Level (dir 1 1) Q 60) : ∃ g, Sheet P Q R f g a J := by
  have hm : MonicY Q 60 :=
    ⟨hq.axis_of_level (by decide),Double.monic_slice (n := 4) (m := 15) (γ := 1) hq h.second h.monic h.degree⟩
  have hm' : MonicY P 45 := h.table.monic
  obtain ⟨ht,hm₁,hd₁⟩ := hm'.diagonal hp
  obtain ⟨hu,hm₂,hd₂⟩ := hm.diagonal hq
  obtain ⟨g,hg,he⟩ := monic_pow_of_orders hm₁ (n := 15) (by decide)
    (h.sector.orders (by decide) (by decide) (by decide) ht)
  have hd : g.natDegree = 3 := by
    rw [he,natDegree_pow] at hd₁
    omega
  refine ⟨g,h,ht,hu,hg,hd,he,?_⟩
  have hj : Bound (dir 1 1) (localJac 15 20 P Q) 32 := by
    rw [show localJac 15 20 P Q = MvPolynomial.C J*x K^32 from h.equation]
    exact ((bound_x K _).pow 32).C_mul J
  have hr := ht.localRel hu hj (by decide)
  refine (eq_of_monic_of_dvd_of_natDegree_le (hg.pow 20) hm₂ ?_ ?_)
  · apply GD.dvd_of_orders (hg.pow 20).ne_zero
    intro w
    have ho := hr.orders (by decide) hm₁.ne_zero hm₂.ne_zero (by omega) w
    rw [he,order_pow hg.ne_zero] at ho
    norm_num [dir_zero] at ho
    rw [order_pow hg.ne_zero]
    omega
  · apply hd₂.le.trans
    rw [natDegree_pow,hd]

end TwoHundred.Seven
end J2
