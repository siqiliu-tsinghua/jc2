module

public import J2.ThreeNinetyOne.Eleven.VisibleReduce
public import J2.ThreeNinetyOne.Eleven.MeanReduce

/-! # The undetermined source and the missing fifth coefficient -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

open IsLocalRing
namespace DoubleMinus

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {f g h r t B w : K[X]} {b p d j : K} {n i k l : ℕ}
  {F G H R T U W : Polynomial (ResidueField O)} {a c y : ResidueField O}


variable {u v z : K}

theorem drive_coeffs (u v z : K) :
    let T := secondDrive (L 1^4) u v z
    T.coeff 4-3*T.coeff 3+6*T.coeff 2-10*T.coeff 1+15*T.coeff 0 = 768*(u-v)^2 ∧
    T.coeff 3-3*T.coeff 2+6*T.coeff 1-10*T.coeff 0 =
      -768*u^2+1536*u*v-672*v^2+2*z := by
  have ht : secondDrive (L 1^4) u v z =
      C (2064*u^2)*X^0 + C (5600*u^2+3824*u*v)*X^1 +
      C (5184*u^2+10208*u*v+1760*v^2+10*z)*X^2 +
      C (1824*u^2+9216*u*v+4608*v^2+32*z)*X^3 +
      C (176*u^2+3104*u*v+4032*v^2+36*z)*X^4 +
      C (272*u*v+1280*v^2+16*z)*X^5 + C (96*v^2+2*z)*X^6 := by
    norm_num [secondDrive,drive₂,drift,linear,GD.radial,derivative_pow,derivative_mul]
    simp only [map_ofNat]
    ring
  dsimp only
  rw [ht]
  simp only [coeff_add,coeff_C_mul_X_pow]
  norm_num
  constructor <;> ring

variable [CharP K 7]

theorem arrive {ν : ℕ → K} {a : K}
    (hn : ∀ i : ℕ, i ≤ 2 → ν (i+2) = a*amplitude (39+i))
    (he : ∀ i : ℕ, i < 5 →
      ∑ k ∈ Finset.range (i+1), (L (1:K)^4).coeff k*ν (i-k) =
        (secondDrive (L 1^4) u v z).coeff i) : v = u ∧ z = u^2 := by
  have h₀ := he 0 (by decide)
  have h₁ := he 1 (by decide)
  have h₂ := he 2 (by decide)
  have h₃ := he 3 (by decide)
  have h₄ := he 4 (by decide)
  have ha := hn 0 (by decide)
  have hb := hn 1 (by decide)
  have hc := hn 2 (by decide)
  norm_num [Finset.sum_range_succ,lin_coeff,Nat.choose,sevenths.2.1,sevenths.2.2.1,sevenths.2.2.2]
    at h₀ h₁ h₂ h₃ h₄ ha hb hc
  have hz : (7:K) = 0 := CharP.cast_eq_zero K 7
  obtain ⟨ht,hs⟩ := drive_coeffs u v z
  have hd : 768*(u-v)^2 = 0 := by
    linear_combination -ht - h₄ + 3*h₃ - 6*h₂ + 10*h₁ - 15*h₀ + hc + hb + a*hz
  have h768 : (768:K) ≠ 0 := by rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 7]; decide
  have hv := sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hd).resolve_left h768))
  subst v
  refine ⟨rfl,?_⟩
  have h2 : (2:K) ≠ 0 := by rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 7]; decide
  apply mul_left_cancel₀ h2
  linear_combination -hs - h₃ + 3*h₂ - 6*h₁ + 10*h₀ + hb + ha + (a-14*u^2)*hz

theorem center_conflict (hm : MeanAt (L (1:K)^4) 1 1 1) : False := by
  obtain ⟨t,ht,hv⟩ := hm
  let B := (1:K[X])+5*X
  have hd : -drift 6 1 1 1 (L (1:K)^4) = B*L 1^4 := by
    have hz : (7:K[X]) = 0 := CharP.cast_eq_zero _ 7
    norm_num [drift,linear,GD.radial,derivative_pow,derivative_mul,B]
    simp only [map_ofNat]
    linear_combination (6+X)*(1+X)^4*hz
  rw [hd] at ht
  have hh : Agree 6 B t := by
    apply Agree.symm
    rw [Agree,← sub_mul,mul_comm] at ht
    exact (xpow_cancel (f := L 1^4) (by simp [linear])).mp ht
  have hm' := hv.congr hh
  have he : B*(Eleven.weight B 1)^3*(Eleven.weight B 1-GD.radial (Eleven.weight B 1)) =
      1+35*X+498*X^2+3460*X^3+8600*X^4-41280*X^5-406848*X^6-1416960*X^7-
        2405376*X^8-1658880*X^9 := by
    norm_num [B,Eleven.weight,GD.radial,derivative_pow,derivative_mul]
    simp only [map_ofNat]
    ring
  unfold missingMean at hm'
  dsimp only at hm'
  rw [he] at hm'
  have hn : (41280:K) ≠ 0 := by rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 7]; decide
  apply hn
  simpa [coeff_add,coeff_sub,coeff_mul_X_pow',coeff_mul_X,coeff_one,coeff_X] using hm'

theorem incompatible (hh : Agree 6 h (L 1^4))
    (hm : MeanAt h u v z) (ha : u ≠ 0 ∨ v ≠ 0 ∨ z ≠ 0)
    (ν : ℕ → K) (a : K) (hn : ∀ i : ℕ, i ≤ 2 → ν (i+2) = a*amplitude (39+i))
    (he : ∀ i : ℕ, i < 5 →
      ∑ k ∈ Finset.range (i+1), h.coeff k*ν (i-k) = (secondDrive h u v z).coeff i) :
    False := by
  have hr := second_congr hh u v z
  obtain ⟨hv,hz⟩ : v = u ∧ z = u^2 := arrive hn (by
    intro i hi
    rw [← hr.coeff (by omega),← he _ hi]
    refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.mp hk
    rw [hh.coeff (by omega)])
  subst v
  subst z
  have hu : u ≠ 0 := by intro hx; simp [hx] at ha
  have hx := (hm.replace hh.symm).scale 1 u⁻¹ 1
  rw [mul_one,inv_mul_cancel₀ hu,← mul_pow,inv_mul_cancel₀ hu,one_pow] at hx
  apply center_conflict (K:=K)
  simpa [linear] using hx

end DoubleMinus

end J2.ThreeNinetyOne.Eleven
