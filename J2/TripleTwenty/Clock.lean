module

public import J2.TripleTwenty.Rows
public import J2.GD.Triples.Factor

/-! # Reading the six even coefficients of the degree-twenty clock -/

@[expose] public section
noncomputable section
namespace J2.TripleTwenty
open Polynomial GD.Triples

variable {K : Type*} [Field K] {a b c u A B R r : K} {L : K[X]}

def clusters (a b c : K) : K[X] := (X^2-C a)*(X^2-C b)*(X^2-C c)
def even (A B R : K) : K[X] := X^6+C A*X^4+C B*X^2+C R

theorem clusters_even (a b c : K) :
    clusters a b c = even (-(a+b)-c) (a*b+(a+b)*c) (-(a*b)*c) := by
  simp only [clusters,even,map_neg,map_add,map_sub,map_mul]
  ring

theorem unfold_clock (h : Relation (even A B R) (X^2-C u) L r) :
    28*(X^7*L)+C (18*A-30*u)*(X^5*L)+C (8*B-20*A*u)*(X^3*L)+
    C (-2*R-10*B*u)*(X^1*L) - 4*(X^8*derivative L+C (A-u)*(X^6*derivative L)+
    C (B-A*u)*(X^4*derivative L)+C (R-B*u)*(X^2*derivative L)-C (R*u)*derivative L) = C r := by
  unfold Relation even at h
  simp only [derivative_add,derivative_sub,derivative_C_mul,derivative_pow,derivative_C] at h
  simp only [map_sub,map_mul,map_ofNat,map_neg]
  norm_num [map_ofNat] at h
  linear_combination h

variable [CharZero K]

set_option maxHeartbeats 1500000 in
theorem read_clock (h : Relation (even A B R) (X^2-C u) L r)
    (hm : L.Monic) (hd : L.natDegree = 7) :
    Rows A B R u (L.coeff 5) (L.coeff 3) (L.coeff 1) := by
  have hh := unfold_clock h
  have ht : L.coeff 7 = 1 := by rw [← hd,coeff_natDegree,hm.leadingCoeff]
  have hz (n) (hn : 7 < n) : L.coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt (hd.trans_lt hn)
  have h₁ := congrArg (fun p => coeff p 12) hh
  have h₂ := congrArg (fun p => coeff p 10) hh
  have h₃ := congrArg (fun p => coeff p 8) hh
  have h₄ := congrArg (fun p => coeff p 6) hh
  have h₅ := congrArg (fun p => coeff p 4) hh
  have h₆ := congrArg (fun p => coeff p 2) hh
  simp only [coeff_sub,coeff_add,coeff_ofNat_mul,coeff_C_mul,coeff_X_pow_mul',coeff_derivative,
    coeff_C] at h₁ h₂ h₃ h₄ h₅ h₆
  norm_num [ht,hz 9 (by decide),hz 11 (by decide),hz 13 (by decide)] at h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨by linear_combination -h₁/2,by linear_combination -h₂/2,
    by linear_combination -h₃/2,by linear_combination -h₄/2,
    by linear_combination -h₅/2,by linear_combination -h₆/2⟩

theorem different (h : Relation (clusters a b c) (X^2-C u) L r) (hm : L.Monic)
    (hd : L.natDegree = 7) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Certificate.repeated a b c u ≠ 0 := by
  rw [clusters_even] at h
  exact Certificate.impossible ha hb hc (read_clock h hm hd)

end J2.TripleTwenty
