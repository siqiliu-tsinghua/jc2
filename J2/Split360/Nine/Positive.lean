module

public import J2.Split360.Nine.Groups
public import J2.Split360.Nine.Ratio

/-! # A critical product of order 1010 at either horizontal pole -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

open Pivot Pivot.Point
variable {K E : Type*} [Field K] [Field E] {P Q U V : Plane K} {a b z J : K}
    {f g : K[X]} {m n i j k l : ℕ} {h : Point K E}

variable [CharZero K] [IsAlgClosed K] [IsAlgClosed E]
open TwoTen.Ten

theorem upper_pair (h : Point K E) (ha : a ≠ 0)
    (hP : Bound (inward 3 1) P (-(18:ℤ))) (hQ : Bound (inward 3 1) Q (-(30:ℤ)))
    (he : Face 3 5 6 2 12 P Q (X^2*(X-C a)^10) J) :
    h.total 6 P Q = h.r^6060 := by
  have hn := he.monic.ne_zero
  have hz : (border P).rootMultiplicity 0 = 6 := by
    rw [he.first,order_pow hn,rootMultiplicity_mul hn,order_pow X_ne_zero,row_order_zero,
      natTrailingDegree_X,rootMultiplicity_eq_zero (by simp [IsRoot,ha])]
  have hw : (border P).rootMultiplicity a = 30 := by
    rw [he.first,order_pow hn,rootMultiplicity_mul hn,
      rootMultiplicity_eq_zero (p:=X^2) (by simp [IsRoot,ha]),order_pow (X_sub_C_ne_zero _),
      rootMultiplicity_X_sub_C,ite_eq_left rfl]
  have hd : (border P).natDegree=6+30 := by rw [he.first,natDegree_pow,he.degree]
  have hs (z : K) (hu : z ≠ 0) (hv : z ≠ a) : (border P).eval z ≠ 0 := by
    simp [he.first,hu,sub_ne_zero.mpr hv]
  have hc := he.translate a
  rw [mul_comp,pow_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,mul_comm] at hc
  obtain ⟨b,s⟩ := stage_face hc ha
  have hp : Bound (inward 1 2) (center a P) (-(30:ℤ)) := s.tie.first
  have hq : Bound (inward 1 2) (center a Q) (-(50:ℤ)) := s.tie.second
  have hj : localJac ↑(18:ℕ) ↑(30:ℕ) P Q = MvPolynomial.C J*x K^(18+30-2) := he.equation
  have ht := move_source (a:=1) (b:=2) (m:=30) (n:=50) hp hq hj
    (E':=6) (D':=10) (j:=13) (by norm_num) (by norm_num) (by norm_num)
  have hu := group h (P:=center a P) (Q:=center a Q) (J:=(↑(2:ℕ):K)*J) (by norm_num; exact he.jn) ha ht s
  have hv : h.single 6 P Q a = h.r^(3*49*(30-1))*h.r^711 :=
    (h.read (by decide : 0 < 3) s.tie.ap s.tie.bp hp hq hw (by decide)
      rfl (by rfl : 1+49=50)).trans (congrArg (_*·) hu)
  rw [pair_product h (by decide : 0 < 6) hj he.jn (by decide) ha.symm hs hz hw
    (by decide) (by decide) hd,hv,
    light h he.jn hj hz hP hQ,← pow_add,← pow_add,← pow_add]

end J2.Split360.Nine
