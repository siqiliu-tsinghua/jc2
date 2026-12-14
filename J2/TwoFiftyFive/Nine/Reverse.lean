module

public import J2.TwoFiftyFive.Nine.Lower
public import J2.TwoHundred.Seven.Reverse

/-! # The common monic quintic on the diagonal -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Nine
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R : Plane K} {J a z : K}
  {f g : Polynomial K} {m n k : ℕ}

structure Sheet (P Q R : Plane K) (f g : Polynomial K) (a J : K) : Prop extends
    Column P Q R f a J where
  hp : Top (dir 1 1) P 50
  hq : Top (dir 1 1) Q 75
  gm : g.Monic
  gd : g.natDegree = 5
  faceP : faceCol (dir 1 1) 50 P = g^10
  faceQ : faceCol (dir 1 1) 75 Q = g^15

variable [CharZero K] [IsAlgClosed K]

theorem Column.quintic (h : Column P Q R f a J) (hp : Level (dir 1 1) P 50)
    (hq : Level (dir 1 1) Q 75) : ∃ g, Sheet P Q R f g a J := by
  have hm : MonicY Q 75 :=
    ⟨hq.axis_of_level (by decide),Double.monic_slice (n := 3) (m := 25) (γ := 1) hq h.second h.monic h.degree⟩
  have hm' : MonicY P 50 := h.table.monic
  obtain ⟨ht,hm₁,hd₁⟩ := hm'.diagonal hp
  obtain ⟨hu,hm₂,hd₂⟩ := hm.diagonal hq
  obtain ⟨g,hg,he⟩ := monic_pow_of_orders hm₁ (n := 10) (by decide)
    (h.sector.orders (by decide) (by decide) (by decide) ht)
  have hd : g.natDegree = 5 := by
    rw [he,natDegree_pow] at hd₁
    omega
  refine ⟨g,h,ht,hu,hg,hd,he,?_⟩
  have hj : Bound (dir 1 1) (localJac 10 15 P Q) 22 := by
    rw [show localJac 10 15 P Q = MvPolynomial.C J*x K^22 from h.equation]
    exact ((bound_x K _).pow 22).C_mul J
  have hr := ht.localRel hu hj (by decide)
  refine (eq_of_monic_of_dvd_of_natDegree_le (hg.pow 15) hm₂ ?_ ?_)
  · apply GD.dvd_of_orders (hg.pow 15).ne_zero
    intro w
    have ho := hr.orders (by decide) hm₁.ne_zero hm₂.ne_zero (by omega) w
    rw [he,order_pow hg.ne_zero] at ho
    norm_num [dir_zero] at ho
    rw [order_pow hg.ne_zero]
    omega
  · apply hd₂.le.trans
    rw [natDegree_pow,hd]

end J2.TwoFiftyFive.Nine
