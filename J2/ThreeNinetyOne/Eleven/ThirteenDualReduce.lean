module

public import J2.ThreeNinetyOne.Eleven.ThirteenDualQuadratic

/-! # Only the second root direction can remain at the quadratic scale -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Seven Check.Packed Check.LinearMod
namespace Dual

variable {ξ : Point K}

variable {S T Q : ResidueField O} {m : Mon} {τ : Terms}

variable {δ : K} {I J : ResidueField O}

namespace Quad

set_option maxRecDepth 12000

theorem clip42 : crop quadratic (rhs (42+0)) =
    [((0,0,0,2,0,0,0),5),((0,0,0,1,1,0,0),2),((0,0,0,1,0,1,0),4)] := by decide +kernel

theorem clip46 : crop quadratic (rhs (42+4)) =
    [((0,1,0,1,0,0,0),4),((0,0,2,0,0,0,0),2),((0,1,0,0,0,1,0),4),((0,1,0,0,0,0,1),6),((0,0,1,1,0,0,0),4),((0,0,1,0,0,1,0),6),((0,0,0,2,0,0,0),2),((0,0,0,1,0,1,0),5),((0,0,0,1,0,0,1),1)] := by decide +kernel

theorem clip49 : crop quadratic (rhs (42+7)) =
    [((0,1,0,0,0,1,0),4),((0,1,0,0,0,0,1),6),((0,0,1,1,0,0,0),5),((0,0,1,0,0,0,1),6),((0,0,0,1,0,1,0),5)] := by decide +kernel

theorem clip50 : crop quadratic (rhs (42+8)) =
    [((0,0,1,0,0,1,0),3),((0,0,1,0,0,0,1),4),((0,0,0,2,0,0,0),3),((0,0,0,1,0,1,0),3),((0,0,0,1,0,0,1),5)] := by decide +kernel

theorem clip51 : crop quadratic (rhs (42+9)) =
    [((0,0,0,1,0,1,0),4)] := by decide +kernel

theorem clip52 : crop quadratic (rhs (42+10)) =
    [((2,0,0,0,0,0,0),3),((0,1,0,1,0,0,0),5),((0,0,2,0,0,0,0),6),((0,0,1,1,0,0,0),4),((0,0,1,0,0,1,0),3),((0,0,1,0,0,0,1),4),((0,0,0,2,0,0,0),5),((0,0,0,1,0,1,0),5),((0,0,0,1,0,0,1),6)] := by decide +kernel

variable [CharP K 7]

theorem solve {s t a b i j : K}
    (hz : ∀ k < 10, Seven.coeffs ⟨s,t,a,b,0,i,j⟩ (crop quadratic (rhs (42+k))) = 0) :
    b = 0 ∧ a = 0 ∧ t*(j-4*i) = 0 := by
  have h₀ := hz 0 (by decide)
  have h₄ := hz 4 (by decide)
  have h₇ := hz 7 (by decide)
  have h₈ := hz 8 (by decide)
  have h₉ := hz 9 (by decide)
  rw [clip42] at h₀
  rw [clip46] at h₄
  rw [clip49] at h₇
  rw [clip50] at h₈
  rw [clip51] at h₉
  simp only [Seven.coeffs,Point.value,pow_zero,pow_one,Nat.cast_ofNat,Nat.cast_one,one_mul,mul_one,
    mul_zero,add_zero,zero_add] at h₀ h₄ h₇ h₈ h₉
  have h7 : (7:K) = 0 := CharP.cast_eq_zero K 7
  have hb : 5*b^2 = 0 := by linear_combination h₀-h₉
  have hb' := eq_zero_of_pow_eq_zero (mul_eq_zero.mp hb |>.resolve_left (char_ne 5 (by decide)))
  subst b
  have ha : 4*a^2 = 0 := by linear_combination 2*(h₄-h₇)+3*h₈-3*a*i*h7
  have ha' := eq_zero_of_pow_eq_zero (mul_eq_zero.mp ha |>.resolve_left (char_ne 4 (by decide)))
  subst a
  refine ⟨rfl,rfl,?_⟩
  linear_combination -h₇+t*j*h7

omit [CharP K 7] in
theorem ninth (s t i j : K) :
    Seven.coeffs ⟨s,t,0,0,0,i,j⟩ (crop quadratic (rhs (42+10))) = 3*s^2 := by
  rw [clip52]
  norm_num [Seven.coeffs,Point.value]

end Quad

variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 7]
    (st : Stage O h v z ξ δ S T A B F)
include st

theorem Stage.reduced (hi : Red O (δ^2*ξ.j) I) (hj : Red O (δ^2*ξ.k) J) :
    S = 0 ∧ A = 0 ∧ B = 0 ∧ T ≠ 0 ∧ J = 4*I := by
  obtain ⟨hb,ha,he⟩ := Quad.solve (fun k => st.quadratic_zero hi hj (k:=k))
  subst A B
  have hn := st.quadratic_value hi hj (by decide : 10 < 12)
  rw [Quad.ninth] at hn
  obtain ⟨hs,ht⟩ := st.bottom (st.second hi hj) hn (st.quadratic_value hi hj (by decide : 11 < 12))
  simp only [ne_eq,not_true_eq_false,or_false] at ht
  exact ⟨hs,rfl,rfl,ht,sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ht)⟩

end Dual

end Thirteen

end J2.ThreeNinetyOne.Eleven
