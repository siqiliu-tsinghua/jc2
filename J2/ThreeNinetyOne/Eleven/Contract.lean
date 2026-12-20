module

public import J2.Good.Multiple
public import J2.Good.OrderPower

/-! # Retaining the Euler equation at multiples of forty-nine -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Good

variable {K : Type*} [Field K] [CharP K 7]
    {f g l t u v : K[X]} {a b c : K} {i j : ℕ}

scoped instance primeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev twist (f : K[X]) := f.map (iterateFrobenius K 7 2)

theorem power (f : K[X]) : expand K 49 (twist f) = f^49 := by
  rw [twist,← map_expand]
  exact map_iterateFrobenius_expand 7 f 2

theorem contract_power (f g : K[X]) :
    contract 49 (f*g^49) = contract 49 f * twist g := by
  rw [← power,contract_mul_expand (by decide)]

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {F G L : R[X]} (φ : R →+* K)

theorem expanded (h : X*derivative F = (49:R[X])*G) :
    expand K 49 (contract 49 (F.map φ)) = F.map φ := by
  ext i
  rw [coeff_expand (by decide),coeff_contract (by decide)]
  split
  · rename_i hi
    rw [Nat.div_mul_cancel hi]
  rename_i hi
  have he' : (i:R)*F.coeff i = ((49:ℕ):R)*G.coeff i := by
    simpa only [euler_coeff,coeff_natCast_mul,show (49:R[X]) = ((49:ℕ):R[X]) from rfl]
      using congrArg (fun p : R[X] => p.coeff i) h
  rw [coeff_map]
  by_cases h₇ : 7 ∣ i
  · obtain ⟨j,rfl⟩ := h₇
    have hv : ¬ 7 ∣ j := by
      rintro ⟨a,rfl⟩
      exact hi ⟨a,by ring⟩
    have ht : (j:R)*F.coeff (7*j) = (7:R)*G.coeff (7*j) := by
      apply mul_left_cancel₀ (show (7:R) ≠ 0 by norm_num)
      push_cast at he'
      linear_combination he'
    have hw := congrArg φ ht
    simp only [map_mul,map_natCast,show (7:R) = ((7:ℕ):R) from rfl,CharP.cast_eq_zero K 7,
      zero_mul] at hw
    exact ((mul_eq_zero.mp hw).resolve_left ((CharP.cast_eq_zero_iff K 7 j).not.mpr hv)).symm
  have hw := congrArg φ he'
  rw [map_mul,map_mul,map_natCast,map_natCast,
    (CharP.cast_eq_zero_iff K 7 49).mpr (by decide),zero_mul] at hw
  exact ((mul_eq_zero.mp hw).resolve_left ((CharP.cast_eq_zero_iff K 7 i).not.mpr h₇)).symm

def Relation (f g l : K[X]) : Prop :=
  let W := contract 49 (l*g^45)
  let T := twist g
  expand K 49 W = l*g^45 ∧
    (W+X*derivative W)*T-X*derivative T*W = contract 49 (f^4*g^44)*T

theorem relation (h : Balance 5 4 49 F G L) :
    Relation (F.map φ) (G.map φ) (L.map φ) := by
  have he := Good.Balance.multiple (k := 1) (p := 49) (v := 44) h rfl
  have hw := expanded φ he
  simp only [Polynomial.map_pow,Polynomial.map_mul] at hw
  have hx := contract_euler φ (by decide : 49 ≠ 0) he
  simp only [Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_sub,
    Nat.cast_one,one_mul,map_X,← derivative_map] at hx
  refine ⟨hw,?_⟩
  let g := G.map φ
  let l := L.map φ
  let W := contract 49 (l*g^45)
  have ht : X*derivative (twist g) = contract 49 (X*derivative g*g^(49-1)) := by
    rw [← contract_expand 49 (f := twist g) (by decide),power]
    exact contract_power_euler φ (by decide : 49 ≠ 0) G
  have hb : contract 49 (X*derivative g*l*g^44)*twist g = X*derivative (twist g)*W := by
    rw [ht,← contract_power,← contract_mul_expand (by decide)]
    change expand K 49 W = l*g^45 at hw
    rw [hw]
    congr 1
    ring
  have hs := congrArg (· + contract 49 (L.map φ*G.map φ^45)) hx
  rw [← contract_add (by decide),sub_add_cancel,contract_add (by decide)] at hs
  unfold W g l at hb
  linear_combination twist (G.map φ)*hs + hb

end J2.ThreeNinetyOne.Eleven
