module

public import J2.ThreeNinetyOne.Eleven.SecondDrift
public import J2.ThreeNinetyOne.Eleven.CubicNormal

/-! # Five columns from the divided second equation -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

open IsLocalRing DoubleMinus
namespace DoublePlus

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {f g h r s w : K[X]} {b c d e p q t : K} {n i j k m : ℕ}
  {F G H R S W : Polynomial (ResidueField O)} {a y z E P Q : ResidueField O}


variable {u v z l : K}

def coeffs (i j : ℕ) : ℤ × ℤ × ℤ :=
  let k := (i:ℤ)
  let m := 5*37*38
  let A := -m*(8*(k+2)-48)*(8*(k+2)-43)+5*38*(37-7*(k+2))*2064
  let B := 3*(38-7*(k+1))*(1400*37-2064*30)
  let C := -m*((8*(k+2)-48)*(8*(k+1)-44)+(8*(k+1)-48)*(8*(k+1)-43))+
    5*37*(38-7*(k+1))*3824
  let D := -m*(8*(k+1)-48)*(8*k-44)
  let F := m*2*(k-5)
  if j = 0 then (A,B,0) else if j = 1 then (0,C,0) else if j = 2 then (0,0,F)
  else (A,B+C,D)

def front (h : K[X]) (i j : ℕ) : K :=
  let m := coeffs i j
  m.1*h.coeff (i+2)+m.2.1*h.coeff (i+1)+m.2.2*h.coeff i

def row (h : K[X]) (i : ℕ) (a b c d e : K) :=
  front h i 0*a+front h i 1*b+front h i 2*c+front h i 3*d+lastColumn h i*e

theorem assemble [CharZero K] (h : K[X]) (i : ℕ) (u v z l : K) :
    row h i (u^2-v^2) (u*v-v^2) z (v^2) (7030*l) =
      7030*(h.coeff (i+2)*(2064*u^2-((i:K)+2)*(7/37*(2064*u^2)))+
      h.coeff (i+1)*((1-((i:K)+1)*(7/38))*
        (1400*(3/5)*u^2+3824*u*v-(3/5)*(2064*u^2-7/37*(2064*u^2))))-
      (secondDrive h u v z).coeff (i+2)+l*lastColumn h i) := by
  rw [second_next]
  norm_num [row,front,coeffs]
  ring

variable [CharZero K]

theorem slots (hv : Visible h (secondDrive h u v z) r s l) (h₀ : h.coeff 0 = 1)
    (h₁ : h.coeff 1 = 3/5) (hi : i < 10) :
    row h i (u^2-v^2) (u*v-v^2) z (v^2) (7030*(l*7⁻¹)) = 0 := by
  obtain ⟨hr,hs⟩ := hv.origin h₀
  obtain ⟨ht,hu⟩ := second_origin h₀ u v z
  rw [ht] at hr
  rw [hu] at hs
  have he : s.coeff 0 = 7/37*r.coeff 0 := by
    have hm := hv.rel 0
    norm_num at hm
    linear_combination hm/37
  have he' : s.coeff 1 = 7/38*r.coeff 1 := by
    have hm := hv.rel 1
    norm_num at hm
    linear_combination hm/38
  have hh := hv.slots hi
  rw [he',he,hs,he,hr,h₁] at hh
  rw [assemble]
  linear_combination 7030*hh

theorem root_linear (hg : Agree 49 (h^5) g) (hl : Agree 4 g (cubic p q))
    (h₀ : h.coeff 0 = 1) : h.coeff 1 = 3/5 := by
  have he := (hg.coeff (by decide : 1 < 49)).trans (hl.coeff (by decide : 1 < 4))
  rw [cubic,coeff_add,coeff_add,lin_coeff,coeff_C_mul,coeff_mul_X_pow',coeff_X_pow] at he
  simp only [show h^5 = h*h*(h*h)*h by ring,mul_coeff_one,mul_coeff_zero,h₀] at he
  norm_num [Nat.choose] at he
  linear_combination he/5

theorem row_kernel {U V Z : ResidueField O}
    (x : Lifted O f g h u v z F G H U V Z) (y : Chart O f g p q) :
    ∃ a b c d e : K, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0) ∧
      ∀ i < 10, row h i a b c d e = 0 := by
  obtain ⟨r,s,j,hr,hj⟩ := x.second
  obtain ⟨r',s',l,hv⟩ := hr.visible hj x.unit
  refine ⟨_,_,_,_,_,?_,fun _ hi => slots hv x.unit (root_linear x.fifth y.low x.unit) hi⟩
  by_cases ha : v ≠ 0
  · exact .inr (.inr (.inr (.inl (pow_ne_zero 2 ha))))
  have hz := not_ne_iff.mp ha
  rw [hz,zero_pow (by decide : 2 ≠ 0),sub_zero]
  rcases x.active with hu|hu|hu
  · exact .inl (pow_ne_zero _ (x.ru.ne hu))
  · exact False.elim (x.rv.ne hu hz)
  exact .inr (.inr (.inl (x.rz.ne hu)))

end DoublePlus

end J2.ThreeNinetyOne.Eleven
