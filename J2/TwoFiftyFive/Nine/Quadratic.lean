module

public import J2.TwoFiftyFive.Nine.Width
public import J2.TwoHundred.Seven.Rows

/-! # One monic quadratic for both inverse rows, allowing coincident points -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Nine
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R W : Plane K}
    {f g : Polynomial K} {a J z : K} {t : K} {m r : ℕ}

open TwoHundred.Seven (reverse)

def Depth (P Q : Plane K) (z : K) (r : ℕ) : Prop :=
  Bound (inward 2 r) (center z (reverse 50 P)) (-(2*↑(20*r:ℕ))) ∧
  Bound (inward 2 r) (center z (reverse 75 Q)) (-(2*↑(30*r:ℕ)))

theorem Sheet.depth (h : Sheet P Q R f g a J)
    (hw : WeightedPole (invert 1 50 P) (y K-MvPolynomial.C t) 40 2 z m)
    (hr : r = 1 ∨ r = 2 ∧ z = t) (hm : m ≤ 10+20*r) : Depth P Q z r := by
  have hp := h.deep hw hr hm
  have hq := (h.reverse_source.centered z).companion (h.starts hw.order)
    (by omega : 0 < 3-(r:ℤ)) (by decide) (by decide) hp
  rcases hr with rfl|⟨rfl,_⟩
  · exact ⟨hp,hq⟩
  constructor
  · intro d hd
    have := hp d hd
    rw [wt_inward] at this ⊢
    omega
  · intro d hd
    have := hq d hd
    rw [wt_inward] at this ⊢
    omega

theorem Sheet.choose (h : Sheet P Q R f g a J) :
    ∃ D : Polynomial K, D.Monic ∧ D.natDegree = 2 ∧
      ∀ z : K, 0 < D.rootMultiplicity z → Depth P Q z (D.rootMultiplicity z) := by
  classical
  obtain ⟨x,i,hx⟩ := h.pole 0
  obtain ⟨y,j,hy⟩ := h.pole x
  let D := (X-C x)*(X-C y)
  have hm : D.Monic := (monic_X_sub_C x).mul (monic_X_sub_C y)
  refine ⟨D,hm,by simp [D,natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)],?_⟩
  intro w hw
  have he : D.rootMultiplicity w = (if w = x then 1 else 0)+(if w = y then 1 else 0) := by
    rw [show D = _ from rfl,rootMultiplicity_mul hm.ne_zero,
      rootMultiplicity_X_sub_C,rootMultiplicity_X_sub_C]
  have hd : (border (invert 1 50 P)).natDegree = 50 := by
    rw [h.back,natDegree_pow,h.gd]
  rw [he] at hw ⊢
  by_cases hxy : x = y
  · subst y
    have h' : w = x := by by_contra hn; simp [hn] at hw
    subst w
    simp only [ite_true]
    exact h.depth hy (.inr ⟨rfl,rfl⟩)
      ((hy.order ▸ order_le_degree _ _ : j ≤ _).trans_eq hd)
  have hn : border (invert 1 50 P) ≠ 0 := by rw [h.back]; exact pow_ne_zero _ h.gm.ne_zero
  have ht := Cover.two_orders hn hxy
  rw [hx.order,hy.order,hd] at ht
  have h₁ := hx.weight
  have h₂ := hy.weight
  by_cases h' : w = x
  · subst w
    simp only [ite_true,ite_eq_right hxy,add_zero]
    exact h.depth hx (.inl rfl) (by omega)
  have h'' : w = y := by by_contra hn'; simp [h',hn'] at hw
  subst w
  simp only [ite_eq_right h',ite_true,zero_add]
  exact h.depth hy (.inl rfl) (by omega)

theorem Sheet.rows (h : Sheet P Q R f g a J) :
    ∃ D : Polynomial K, D.Monic ∧ D.natDegree = 2 ∧
      (∀ i, D^(20-i) ∣ coeffX (reverse 50 P) (2*i)) ∧
      ∀ i, D^(30-i) ∣ coeffX (reverse 75 Q) (2*i) := by
  obtain ⟨D,hm,hd,ht⟩ := h.choose
  exact ⟨D,hm,hd,row_divisibility hm.ne_zero (by decide : 0 < 2) (fun z hz => (ht z hz).1),
    row_divisibility hm.ne_zero (by decide : 0 < 2) (fun z hz => (ht z hz).2)⟩

end J2.TwoFiftyFive.Nine
