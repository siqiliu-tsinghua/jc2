module

public import J2.ThreeNinetyOne.Eleven.ThirteenDualZoomRead

/-! # Exclusion of the bounded ratios using two binary quartics in characteristic seven -/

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

variable {ε : K} {R : ResidueField O}


namespace Zoom

set_option maxRecDepth 12000
set_option Elab.async false

theorem clip58 : valid 1 2 (rhs 58) ∧
    crop (keep (1+2)) (rhs 58) =
    [((0,0,0,0,1,0,0),1),((0,3,0,0,0,0,0),1)] := by decide +kernel

theorem clip46 : valid 2 2 (rhs (42+4)) ∧
    crop (keep (2+2)) (rhs (42+4)) =
    [((0,1,0,1,0,0,0),4),((0,0,2,0,0,0,0),2),((0,2,1,0,0,0,0),6),((0,4,0,0,0,0,0),6)] := by decide +kernel

theorem clip49 : valid 2 3 (rhs (42+7)) ∧
    crop (keep (2+3)) (rhs (42+7)) =
    [((0,1,0,0,0,1,0),4),((0,0,1,1,0,0,0),5),((0,1,2,0,0,0,0),2),((0,3,1,0,0,0,0),2),((0,5,0,0,0,0,0),1)] := by decide +kernel

theorem clip50 : valid 2 4 (rhs (42+8)) ∧
    crop (keep (2+4)) (rhs (42+8)) =
    [((0,0,1,0,0,1,0),3),((0,0,0,2,0,0,0),3),((0,2,0,0,0,1,0),3),((0,0,3,0,0,0,0),2),((0,3,0,1,0,0,0),1),((0,2,2,0,0,0,0),5),((0,4,1,0,0,0,0),6),((0,6,0,0,0,0,0),2)] := by decide +kernel

theorem clip43 : valid 2 4 (rhs (42+1)) ∧
    crop (keep (2+4)) (rhs (42+1)) =
    [((0,0,0,2,0,0,0),4),((0,0,0,1,1,0,0),3),((0,1,1,1,0,0,0),5),((0,1,1,0,1,0,0),2),((0,3,0,1,0,0,0),6),((0,4,1,0,0,0,0),4)] := by decide +kernel

theorem bound59 : valid 1 2 (rhs 59) := by decide +kernel

theorem quartics [CharP K 7] {x a b c p : K}
    (h₀ : c+x^2 = 0)
    (h₁ : 2*a^2+6*a*x+4*b+6*x^2 = 0)
    (h₂ : 2*a^2*x+5*a*b+2*a*x^2+4*p+x^3 = 0)
    (h₃ : 2*a^3*x+5*a^2*x^2+3*a*p+6*a*x^3+3*b^2+b*x^2+3*p*x+2*x^4 = 0)
    (h₄ : 5*a*b*x+2*a*c*x+4*a*x^3+4*b^2+3*b*c+6*b*x^2 = 0) :
    x = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 ∧ p = 0 := by
  have h7 : (7:K) = 0 := CharP.cast_eq_zero K 7
  have hc : c = -x^2 := by linear_combination h₀
  have hb : b = 3*a^2+2*a*x+2*x^2 := by
    linear_combination 2*h₁-(a^2+2*a*x+b+2*x^2)*h7
  subst b c
  have hp : p = -2*a^3-3*a^2*x-3*a*x^2-2*x^3 := by
    linear_combination 2*h₂-(4*a^3+3*a^2*x+3*a*x^2+p)*h7
  subst p
  have hf : 2*a^3*x+3*a^2*x^2+3*a*x^3+3*x^4 = 0 := by
    linear_combination h₃-(3*a^4+3*a^3*x+5*a^2*x^2+2*a*x^3+x^4)*h7
  have hg : a^4-a^2*x^2+a*x^3+x^4 = 0 := by
    linear_combination h₄-(5*a^4+9*a^3*x+12*a^2*x^2+7*a*x^3+3*x^4)*h7
  have hx : x^7 = 0 := by
    linear_combination (4*a^3+6*a*x^2+4*x^3)*hf + (6*a^2*x+2*a*x^2+3*x^3)*hg -
      (2*a^6*x+2*a^5*x^2+3*a^4*x^3+6*a^3*x^4+5*a^2*x^5+5*a*x^6+2*x^7)*h7
  have he := eq_zero_of_pow_eq_zero hx
  subst x
  simp at hg
  simp [hg]

end Zoom

variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 7]

theorem Axis.false (ax : Axis O h v z ξ δ T F) : False := by
  obtain ⟨ε,x,a,b,c,p,zz⟩ := ax.zoom
  have h₀ := ax.cross zz Zoom.clip58.1 Zoom.bound59
  have h₁ := ax.limit zz (by decide) (by decide) Zoom.clip46.1
  have h₂ := ax.limit zz (by decide) (by decide) Zoom.clip49.1
  have h₃ := ax.limit zz (by decide) (by decide) Zoom.clip50.1
  have h₄ := ax.limit zz (by decide) (by decide) Zoom.clip43.1
  rw [Zoom.clip58.2] at h₀
  rw [Zoom.clip46.2] at h₁
  rw [Zoom.clip49.2] at h₂
  rw [Zoom.clip50.2] at h₃
  rw [Zoom.clip43.2] at h₄
  simp only [sumTerms,Zoom.lead,axisPoint,level,Point.value,Nat.reduceAdd,Nat.reduceSub,
    Nat.cast_ofNat,Nat.cast_one,one_pow,pow_one,pow_zero,one_mul,mul_one,add_zero] at h₀ h₁ h₂ h₃ h₄
  obtain ⟨hx,ha,hb,hc,hp⟩ := Zoom.quartics (x:=x) (a:=a) (b:=b) (c:=c) (p:=p)
    (by linear_combination h₀) (by linear_combination h₁) (by linear_combination h₂)
    (by linear_combination h₃) (by linear_combination h₄)
  exact zz.active hx ha hb hc hp

theorem Stage.not_bounded (st : Stage O h v z ξ δ S T A B F)
    (hi : Red O (δ^2*ξ.j) I) (hj : Red O (δ^2*ξ.k) J) : False :=
  (st.axis hi hj).false

end Dual

end Thirteen

end J2.ThreeNinetyOne.Eleven
