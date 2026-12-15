module

public import J2.ElevenAdic.Weights

/-! # The terms on each edge of the angular convolution -/

@[expose] public section
noncomputable section
namespace J2.ElevenAdic
open Polynomial GD Good ElevenFive IsLocalRing

variable {K : Type*} [Field K] {j k i m n : ℕ} {f g : K[X]} {J a : K}
variable {O : ValuationSubring K}
local notation "E" => ResidueField O
local notation "red" => residue O

/-- Keep exactly the products realizing the chosen weight at `d`. -/
def lead {R : Type*} [CommRing R] (j k d : ℕ) (U V : ℕ → R) : R :=
  ∑ i ∈ Finset.range (d+1), if wt j j i + wt j k (d-i) = wt j (j+k) d then
    ((5:R)*i-3*(d-i:ℕ))*U i*V (d-i) else 0

theorem subadditive (j k d i : ℕ) (hi : i ≤ d) :
    wt j (j+k) d ≤ wt j j i + wt j k (d-i) := by
  unfold wt west east
  split <;> omega

theorem row_coeff {R : Type*} [CommRing R] (f g : R[X]) (d : ℕ) :
    (bracket 5 3 f g).coeff d =
      ∑ i ∈ Finset.range (d+1), ((5:R)*i-3*(d-i:ℕ))*f.coeff i*g.coeff (d-i) := by
  rw [bracket,coeff_sub,coeff_natCast_mul,coeff_natCast_mul,coeff_mul,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun (i l : ℕ) => (X*derivative f : R[X]).coeff i*g.coeff l),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun (i l : ℕ) => f.coeff i*(X*derivative g : R[X]).coeff l),
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Good.euler_coeff,Good.euler_coeff]
  push_cast
  ring

namespace Zoom
variable (h : Zoom O j k)

def U (i : ℕ) := red (h.F i)
def V (i : ℕ) := red (h.G i)
def mass := red (h.param 3*h.s.J)

theorem U_base : h.U j = 1 := by
  have he := pivot (i := j) _ h.s.rf
  rw [h.first,wt_self,pow_zero,one_mul,ite_eq_left rfl] at he
  exact he

theorem V_base : h.V k = 1 := by
  have he := pivot (i := k) _ h.s.rg
  rw [h.second,wt_self,pow_zero,one_mul,ite_eq_left rfl] at he
  exact he

theorem U_off (hi : 11 < i) : h.U i = 0 := by
  have he := coeff_eq_zero_of_natDegree_lt ((shift_bound h.s.f).trans_lt (h.s.system.df.trans_lt hi))
  rw [h.first] at he
  rw [U,(mul_eq_zero.mp he).resolve_left (pow_ne_zero _ h.nz),map_zero]

theorem V_off (hi : 18 < i) : h.V i = 0 := by
  have he := coeff_eq_zero_of_natDegree_lt ((shift_bound h.s.g).trans_lt (h.s.dg.trans_lt hi))
  rw [h.second] at he
  rw [V,(mul_eq_zero.mp he).resolve_left (pow_ne_zero _ h.nz),map_zero]

def term (d i : ℕ) : O :=
  h.ρ^(wt j j i+wt j k (d-i)-wt j (j+k) d)*
    ((5:O)*i-3*(d-i:ℕ))*h.F i*h.G (d-i)

theorem term_coeff (d : ℕ) (hi : i ≤ d) :
    h.ρ^wt j (j+k) d * h.term d i =
    ((5:O)*i-3*(d-i:ℕ))*(shift h.s.f).coeff i*(shift h.s.g).coeff (d-i) := by
  rw [term,h.first,h.second]
  have hv := subadditive j k d i hi
  rw [← mul_assoc,← mul_assoc,← mul_assoc,← pow_add,Nat.add_sub_of_le hv,pow_add]
  ring

theorem term_reduce (d : ℕ) (hi : i ≤ d) :
    red (h.term d i) = if wt j j i + wt j k (d-i) = wt j (j+k) d then
      ((5:E)*i-3*(d-i:ℕ))*h.U i*h.V (d-i) else 0 := by
  have hv := subadditive j k d i hi
  simp only [term,map_mul,map_pow,map_sub,map_natCast,map_ofNat,U,V]
  split
  · rename_i he
    rw [he,Nat.sub_self,pow_zero,one_mul]
  rw [h.rz,zero_pow (by omega),zero_mul,zero_mul,zero_mul]

end Zoom

end J2.ElevenAdic
