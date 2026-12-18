module

public import J2.Split360.Nine.Product
public import J2.Split360.Nine.Board

/-! # The exact critical products in the light and heavy charts -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

open Pivot Pivot.Point
variable {K E : Type*} [Field K] [Field E] {P Q U V : Plane K} {a b z J : K}
    {f g : K[X]} {m n i j k l : ℕ} {h : Point K E}

variable [CharZero K] [IsAlgClosed K] [IsAlgClosed E]

theorem light (h : Point K E) (hj : J ≠ 0)
    (he : localJac 18 30 P Q = MvPolynomial.C J*x K^46)
    (ht : (border P).rootMultiplicity 0 = 6)
    (hp : Bound (inward 3 1) P (-(18:ℤ))) (hq : Bound (inward 3 1) Q (-(30:ℤ))) :
    h.single 6 P Q 0=h.r^810 := by
  have h₁ : Bound (inward 3 1) (center 0 P) (-(18:ℤ)) := by simpa [center] using hp
  have h₂ : Bound (inward 3 1) (center 0 Q) (-(30:ℤ)) := by simpa [center] using hq
  have h₃ := move_source (a:=3) (b:=1) (m:=18) (n:=30) h₁ h₂ he (E':=0) (D':=0)
    (j:=1) (by norm_num) (by norm_num) (by norm_num)
  have h₄ := Pivot.ordinary (n:=0) h₃
  have hs := clean h (by decide : 0 < 6)
    (h.separate_jac (by decide : 0 < 6) h₄ (by simpa using hj))
  rw [h.read (by decide : 0 < 6) (by decide : 0 < 3) (by decide : 0 < 1)
    h₁ h₂ ht (by decide) rfl (by rfl : 3+27=30),hs,mul_one]

open TwoTen.Ten

omit [IsAlgClosed K] [IsAlgClosed E] [CharZero K] in
private theorem mult (h : Starts (center z P) k) :
    (border P).rootMultiplicity z=k := by
  have hn := h.1
  rw [border_center] at hn
  have hh := h.2
  rwa [← row_order_zero,border_center,order_comp (mt (fun he => by rw [he,zero_comp]) hn)
    (by simp),eval_add,eval_X,eval_C,zero_add] at hh

theorem terminal (h : Point K E) (hj : J ≠ 0)
    (he : localJac 6 10 P Q = MvPolynomial.C J*x K^13)
    (ho : (border P).rootMultiplicity z=15)
    (ht : Tie (center z P) (center z Q) 3 5 5 1 3) :
    h.single 3 P Q z = h.r^336 := by
  have hp : Bound (inward 1 3) (center z P) (-(15:ℤ)) := ht.first
  have hq : Bound (inward 1 3) (center z Q) (-(25:ℤ)) := ht.second
  have hu := move_source (a:=1) (b:=3) (m:=15) (n:=25) hp hq he
    (E':=3) (D':=5) (j:=0) (by norm_num) (by norm_num) (by norm_num)
  have hs := clean h (by decide : 0 < 1)
    (h.separate_local (by decide : 0 < 1) hu (by norm_num; exact hj))
  rw [show 3=1*3 by rfl,h.read (by decide : 0 < 1) ht.ap ht.bp hp hq ho (by decide)
    rfl (by rfl : 1+24=25),hs,mul_one]

theorem group (h : Point K E) (hj : J ≠ 0) (ha : a ≠ 0)
    (he : localJac 6 10 (left P) (right Q) = MvPolynomial.C J*x K^13)
    (s : Stage P Q a b) :
    h.total 3 (left P) (right Q) = h.r^711 := by
  have hb := neg_ne_self.mpr s.nz
  have hl := mult (s.child b (.inl rfl)).first
  have hr := mult (s.child (-b) (.inr rfl)).first
  have hd : (border (left P)).natDegree=15+15 := by
    rw [s.first,natDegree_pow,TwoTen.Ten.pair,natDegree_C_mul (pow_ne_zero _ ha),
      natDegree_pow,natDegree_mul (monic_X_sub_C _).ne_zero (monic_X_add_C _).ne_zero,
      natDegree_X_sub_C,natDegree_X_add_C]
  have hn (z : K) (hz : z ≠ b) (hz' : z ≠ -b) : (border (left P)).eval z ≠ 0 := by
    simp [s.first,TwoTen.Ten.pair,ha,sub_ne_zero.mpr hz,mt eq_neg_of_add_eq_zero_left hz']
  rw [pair_product h (by decide : 0 < 3) he hj (by decide) hb.symm hn hl hr
    (by decide) (by decide) hd,terminal h hj he hl (s.term b (.inl rfl)),
    terminal h hj he hr (s.term (-b) (.inr rfl)),← pow_add,← pow_add]

end J2.Split360.Nine
