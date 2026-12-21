module

public import J2.ThreeNinetyOne.Eleven.SingleSlots

/-! # Elimination of both response multipliers at the simple factor -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Single

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent

section

variable {R S : Type*} [NatCast R] [Add R] [Sub R] [Mul R]
  [NatCast S] [Add S] [Sub S] [Mul S]

def power (a : R) : ℕ → R
  | 0 => ((1:ℕ):R)
  | i+1 => power a i*a

def stretch (h : ℕ → R) (u : R) (i : ℕ) := h i*power u i

/-- Use the same dilation of the missing coefficient even if the first
parameter vanishes after reduction. The last seventeen equations remove the
two proportionality factors by cross multiplication. -/
def equations (h : ℕ → R) (u v z : R) (i : ℕ) : R :=
  if i < 26 then pow4 h (23+i)
  else if i < 47 then conv (pow4 h) h (28+(i-26))
  else if i = 47 then meanSlot (stretch h u) ((1:ℕ):R) v z
  else if i < 57 then
    let j := if i = 48 then 0 else i-47
    high2 h 1*low2 h u v z (2+j)-low2 h u v z 3*high2 h j
  else high3 h 0*low3 h u v z (4+(i-57))-low3 h u v z 3*high3 h (1+(i-57))

theorem preserve {P : R → S → Prop} {a b c : R} {A B C : S}
    {r : ℕ → R} {s : ℕ → S} (T : Rules P)
    (hr : Match P 49 r s) (ha : P a A) (hb : P b B) (hc : P c C) :
    Match P 65 (equations r a b c) (equations s A B C) := by
  intro i hi
  unfold equations
  split
  · exact T.fourth hr _ (by omega)
  split
  · exact T.times (T.fourth hr) hr _ (by omega)
  split
  · refine T.mean ?_ (T.num 1) hb hc
    intro j hj
    refine T.mul (hr j hj) ?_
    clear hj
    induction j with
    | zero => exact T.num 1
    | succ j ih => exact T.mul ih ha
  split
  · dsimp only
    have h₂ := T.second (by decide) hr ha hb hc
    have hh := T.far2 hr
    have hj : (if i = 48 then 0 else i-47) < 10 := by split <;> omega
    exact T.sub (T.mul (hh 1 (by decide)) (h₂ _ (by omega)))
      (T.mul (h₂ 3 (by decide)) (hh _ hj))
  have h₃ := T.third (by decide) hr ha hb hc
  have hh := T.far3 hr
  exact T.sub (T.mul (hh 0 (by decide)) (h₃ _ (by omega)))
    (T.mul (h₃ 3 (by decide)) (hh _ (by omega)))

end

theorem stretch_eq (h : K[X]) (u : K) : stretch h.coeff u = (Good.dilate u h).coeff := by
  funext i
  rw [stretch,coeff_dilate]
  congr 1
  induction i with
  | zero => rw [power,Nat.cast_one,pow_zero]
  | succ i ih => rw [power,ih,pow_succ]

theorem scaled_mean (x : Lifted O f g h u v z F G H U V Z) :
    meanSlot (stretch h.coeff u) ((1:ℕ):K) v z = 0 := by
  have hm := x.center.scale 1 u⁻¹ u
  rw [inv_mul_cancel₀ x.nonzero,one_pow,one_mul,one_mul,map_one,one_mul] at hm
  rw [stretch_eq,Nat.cast_one]
  exact mean_eq (by rw [coeff_dilate,pow_zero,mul_one,x.unit]) hm

theorem second_cross [CharZero K] (x : Lifted O f g h u v z F G H U V Z) (hi : i < 10) :
    high2 h.coeff 1*low2 h.coeff u v z (2+i) -
      low2 h.coeff u v z 3*high2 h.coeff i = 0 := by
  obtain ⟨r,s,j,hj,hn⟩ := x.second
  have ha := second_rows x.unit hj hi
  have hb := second_rows x.unit hj (by decide : 1 < 10)
  apply mul_left_cancel₀ hn
  linear_combination high2 h.coeff 1*ha-high2 h.coeff i*hb

theorem third_cross (x : Lifted O f g h u v z F G H U V Z) (hi : i < 8) :
    high3 h.coeff 0*low3 h.coeff u v z (4+i) -
      low3 h.coeff u v z 3*high3 h.coeff (1+i) = 0 := by
  obtain ⟨r,s,j,hj,hn⟩ := x.third
  have ha := third_rows x.unit hj (by omega : 1+i < 9)
  have hb := third_rows x.unit hj (by decide : 0 < 9)
  rw [← add_assoc] at ha
  apply mul_left_cancel₀ hn
  linear_combination high3 h.coeff 0*ha-high3 h.coeff (1+i)*hb

theorem vanish [CharZero K] (x : Lifted O f g h u v z F G H U V Z) (hi : i < 65) :
    equations h.coeff u v z i = 0 := by
  unfold equations
  split
  · rw [pow4_eq,x.fourth.coeff (by omega),coeff_eq_zero_of_natDegree_lt (by
      have := x.df
      omega)]
  split
  · rw [pow4_eq,conv_eq,← pow_succ,x.fifth.coeff (by omega),
      coeff_eq_zero_of_natDegree_lt (by have := x.dg; omega)]
  split
  · exact scaled_mean x
  split
  · dsimp only
    exact second_cross x (by split <;> omega)
  exact third_cross x (by omega)

end Single

end J2.ThreeNinetyOne.Eleven
