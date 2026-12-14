module

public import J2.DoubleTests.Reverse
public import J2.DoubleTests.Spacing

/-! # A full reverse chart at a prescribed integral slope -/

@[expose] public section
noncomputable section
namespace J2.DoubleTests
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R G : Plane K} {f : Polynomial K} {J z v : K}
    {m n r s D B c γ N i j a b l E F L H : ℕ}
    {d A u τ M g k : ℕ} {q : ℕ}

theorem chart (h : Branch P Q G z g r s M B u d D c k) (hγ : γ = u+d)
    (he : D+d*g = B*γ) (ha : d ∣ u+A) (ht : 0 < τ) (ht' : τ ≤ γ) (hc : τ ≤ c)
    (hτ : d ∣ τ+A) (hd : D.Coprime c) (hb : B = q*D) (hl : D < B)
    (hq : q*τ = 1+d) (hw : Spaced c q τ d)
    (hz : (GD.unitLeading (col G)).rootMultiplicity 0 = 1) :
    ∃ U V R : Plane K, ∃ J : K, Data r s D c B τ U V R (GD.unitLeading (col G)) J ∧
      Grid U A d ↑(r*D:ℕ) ∧ Grid V A d ↑(s*D:ℕ) ∧
        Width (invert τ (r*B) U) (d*(r*D)) := by
  obtain ⟨U,V,R,J,t,hs,hs'⟩ := on_grid h hγ he ha
  have h₁ : 0 < (GD.unitLeading (col G)).rootMultiplicity 0 := by omega
  have h₂ : (GD.unitLeading (col G)).rootMultiplicity 0 < B := by have := t.dp; omega
  have h₃ := ht.trans_le hc
  have hm : r*B = q*(r*D) := by rw [hb,mul_left_comm]
  have hn : r*B*τ = r*D+d*(r*D) := by rw [hm,mul_right_comm q,hq,add_mul,one_mul]
  have hr : 0 < r := by have := t.left; omega
  have aux {P Q R : Plane K} {w : Weight}
      (e : Data r s D c B γ P Q R (GD.unitLeading (col G)) J)
      (hg : Grid P A d ↑(r*D:ℕ)) (hx : 0 < w 0) (hy : τ*w 0 < w 1)
      (hp : Level w P (r*B)) : ∃ a : K, PureRow w P (r*B) a :=
    hw.pure ht hτ (e.outer_orders h₃ hd hl h₁ h₂).2 hg hm (Nat.mul_lt_mul_of_pos_left hl hr)
      e.equation e.jn (by rw [Nat.sub_add_cancel e.bound,add_mul]) h₃ hx hy hp
  obtain ⟨_,_,_,e,hg,hg'⟩ := descend t h₃ hd hl h₁ h₂ ht ht' hs hs' aux
  exact ⟨_,_,_,_,e,hg,hg',reverse_width e ht hc hd hl h₁ h₂ h.edge.pos hg hτ hn⟩

end J2.DoubleTests
