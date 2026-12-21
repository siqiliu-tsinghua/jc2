module

public import J2.Pair400.Read

/-! # 由带状支集及边界系数得到两端的标准方程 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R S T : Plane K}
    {a b c d e t z w J : K} {f g p q : K[X]} {i j m n l r s k : ℕ}

open TwoTwenty
variable {F G H I : K[X]}

def Edge (r : ℕ) (P : Plane K) (a c : K) :=
  border P = C c*(X+C a)^r*X^(9*r)

theorem Band.unit_row (h : Band r P) (he : Edge r P a c) (ha : a ≠ 0) (hc : c ≠ 0)
    (hm : Match r a c (bend r P) f F H) : f.coeff 0 = 1 := by
  have hs := h.read he 0
  rw [hm.row0,coeff_C_mul,coeff_X_add_C_pow] at hs
  apply mul_left_cancel₀ (show c*a^r ≠ 0 by positivity)
  simpa using hs

theorem row_bound (ha : a ≠ 0) (hc : c ≠ 0)
    (he : slice (bend r P) j = C (c*a^i)*F) : F.natDegree ≤ (9*r+j)/2 := by
  have ht := bend_degree P r j
  rwa [he,natDegree_C_mul (by positivity : c*a^i ≠ 0)] at ht

theorem Band.angle (h : Band 3 P) (k : Band 4 Q)
    (hp : Edge 3 P a c) (hq : Edge 4 Q a e)
    (ha : a ≠ 0) (hc : c ≠ 0) (he : e ≠ 0) (hw : w ≠ 0)
    (hr : Rows0 (bend 3 P) (bend 4 Q) (c*e*a^7*w))
    (hm : Match 3 a c (bend 3 P) f F H) (hn : Match 4 a e (bend 4 Q) g G I) :
    Angle a w f g F G H I := by
  have head := hr.head
  rw [hm.row0,hn.row0,top_scale,show c*a^3*(e*a^4) = c*e*a^7 by ring,
    map_mul C (c*e*a^7) w,mul_assoc _ (C w)] at head
  have h₀ := mul_left_cancel₀ (C_ne_zero.mpr (by positivity : c*e*a^7 ≠ 0)) head
  have hf := row_bound ha hc hm.row0
  have hg := row_bound ha he hn.row0
  have ht := GD.theta_le 4 3 f g
  rw [h₀,natDegree_C_mul hw,natDegree_X_pow] at ht
  refine ⟨⟨h.unit_row hp ha hc hm,k.unit_row hq ha he hn,by omega,by omega,hw,h₀⟩,
    ?_,?_,?_,row_bound ha hc hm.row1,(row_bound ha he hn.row1).trans (by decide),
    row_bound ha hc hm.row2,row_bound ha he hn.row2⟩
  · have hh := hr.line
    rw [hm.row0,hn.row0,hm.row1,hn.row1,linear,pair_scale,pair_scale,
      show c*a^(3-1)*(e*a^4) = c*e*a^6 by ring,
      show c*a^3*(e*a^(4-1)) = c*e*a^6 by ring,← mul_add] at hh
    exact (mul_eq_zero.mp hh).resolve_left (C_ne_zero.mpr (by positivity))
  · have hh := hr.next
    rw [hm.row0,hn.row0,hm.row1,hn.row1,hm.row2,hn.row2,linear,
      pair_scale,pair_scale,pair_scale,
      show c*a^(3-2)*(e*a^4) = c*e*a^5 by ring,
      show c*a^3*(e*a^(4-2)) = c*e*a^5 by ring,
      show c*a^(3-1)*(e*a^(4-1)) = c*e*a^5 by ring,← mul_add,← mul_add] at hh
    apply mul_left_cancel₀ (C_ne_zero.mpr (by positivity : c*e*a^5 ≠ 0))
    rw [linear,hh]
    simp only [map_mul,map_pow]
    ring
  have hs := h.read hp 1
  rw [hm.row1,coeff_C_mul,coeff_X_add_C_pow] at hs
  apply mul_left_cancel₀ (show c*a^2 ≠ 0 by positivity)
  norm_num [Nat.choose] at hs
  linear_combination hs
end J2.Pair400
