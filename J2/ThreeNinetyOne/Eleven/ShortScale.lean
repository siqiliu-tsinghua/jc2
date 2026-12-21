module

public import J2.ThreeNinetyOne.Eleven.ShortSource
import J2.ThreeNinetyOne.Eleven.ThirteenDualZoom
import J2.Good.Primitive

/-! # A common scale at infinity for the two remaining tails -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}

def outer (n : ℕ) (δ : K) (f : K[X]) := C (δ⁻¹^n)*Good.dilate δ f

theorem above (hn : δ ≠ 0) (n i : ℕ) (f : K[X]) :
    (outer n δ f).coeff (i+n) = δ^i*f.coeff (i+n) := by
  rw [outer,coeff_C_mul,coeff_dilate,pow_add,inv_pow]
  field_simp

theorem below (hf : RedPoly O f F) (hn : δ ≠ 0) (hs : Red O δ⁻¹ 0) (hi : i < n) :
    Red O ((outer n δ f).coeff i) 0 := by
  have ht := (hs.pow (n-i)).mul (hf.coeff i)
  rw [zero_pow (by omega : n-i ≠ 0),zero_mul] at ht
  convert ht using 1
  rw [outer,coeff_C_mul,coeff_dilate,show n = n-i+i by omega,pow_add,Nat.add_sub_cancel,inv_pow,inv_pow]
  field_simp

theorem part (hf : RedPoly O f (L 1^n)) (df : f.natDegree ≤ n+m) (hn : δ ≠ 0)
    (hs : Red O δ⁻¹ 0) (ha : ∀ i, 0 < i → i ≤ m → δ^i*f.coeff (i+n) ∈ O) :
    ∃ P, RedPoly O (outer n δ f) (X^n*P) ∧ P.coeff 0 = 1 ∧ P.natDegree ≤ m := by
  have ht : Red O ((outer n δ f).coeff (0+n)) 1 := by
    rw [above hn,pow_zero,one_mul,zero_add]
    simpa only [lin_coeff,Nat.choose_self,Nat.cast_one,one_pow,mul_one] using hf.coeff n
  have hd : (outer n δ f).natDegree ≤ n+m :=
    (natDegree_C_mul_le ..).trans ((Good.dilate_degree ..).trans df)
  obtain ⟨G,hG⟩ := RedPoly.of_integral (A:=O) (f:=outer n δ f) (by
    intro i
    by_cases hi : n+m < i
    · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)]
      exact O.zero_mem
    rcases lt_trichotomy i n with he|rfl|he
    · exact (below hf hn hs he).mem
    · simpa only [zero_add] using ht.mem
    rw [← Nat.sub_add_cancel he.le,above hn]
    exact ha _ (by omega) (by omega))
  have hx : X^n ∣ G := X_pow_dvd_iff.mpr fun i hi =>
    (hG.coeff i).unique (below hf hn hs hi)
  obtain ⟨P,rfl⟩ := hx
  refine ⟨P,hG,?_,natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_⟩
  · rw [← coeff_X_pow_mul P n 0]
    exact (hG.coeff _).unique ht
  rw [← coeff_X_pow_mul P n i]
  exact coeff_eq_zero_of_natDegree_lt ((hG.degree hd).trans_lt (by omega))

/-- The scale at infinity retains one of the two nonconstant tails or 7. -/
structure Frame (O : ValuationSubring K) (f g : K[X]) (δ : K)
    (P Q : Polynomial (ResidueField O)) (D : ResidueField O) : Prop where
  nz : δ ≠ 0
  small : Red O δ⁻¹ 0
  seven : Red O (δ^21*7) D
  left : RedPoly O (outer 7 δ f) (X^7*P)
  right : RedPoly O (outer 21 δ g) (X^21*Q)
  p : P.coeff 0 = 1
  q : Q.coeff 0 = 1
  dp : P.natDegree ≤ 15
  dq : Q.natDegree ≤ 6
  active : D = 0 → P = 1 → Q = 1 → False

theorem Source.scaled (y : Source O f g h v z c e) (hn : δ ≠ 0) :
    theta 5 4 (outer 7 δ f) (outer 21 δ g) = C (49*charge f g*δ^21)*X^49 := by
  have ht : theta 5 4 (outer 7 δ f) (outer 21 δ g) =
      C (δ⁻¹^7*δ⁻¹^21)*Good.dilate δ (theta 5 4 f g) := by
    simp only [theta,outer,radial_scaled,map_mul,map_sub,map_natCast]
    ring
  rw [ht,y.top,map_mul (Good.dilate δ),map_pow (Good.dilate δ),dilate_C,dilate_X,mul_pow,← map_pow,
    ← mul_assoc,← mul_assoc,← map_mul,← map_mul]
  congr 2
  field_simp

def pos (f g : K[X]) (i : ℕ) : K :=
  if i = 0 then 7 else if i ≤ 15 then f.coeff (i+7) else g.coeff ((i-15)+21)

def weight (i : ℕ) : ℕ := if i = 0 then 21 else if i ≤ 15 then i else i-15

theorem choose [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 7]
    (y : Source O f g h v z c e) : ∃ δ P Q D, Frame O f g δ P Q D := by
  have hw : ∀ i < 22, Red O (pos f g i) 0 := by
    intro i hi
    unfold pos
    split
    · simpa only [show (7:ResidueField O) = 0 from CharP.cast_eq_zero _ 7] using Red.ofNat O 7
    split
    · have ht := y.small.coeff (i+7)
      rwa [coeff_eq_zero_of_natDegree_lt ((lin_degree _ _).trans_lt (by omega))] at ht
    have ht := y.large.coeff ((i-15)+21)
    rwa [coeff_eq_zero_of_natDegree_lt ((lin_degree _ _).trans_lt (by omega))] at ht
  have hp : ∀ i < 22, 0 < weight i := by intro i hi; unfold weight; split_ifs <;> omega
  obtain ⟨δ,x,hn,hs,ht,i,hi,hx⟩ := Thirteen.Dual.weigh _ _ hw hp ⟨0,by decide,by simp [pos]⟩
  have ha (j) (hj : 0 < j) (hj' : j ≤ 15) :
      Red O (δ^j*f.coeff (j+7)) (x j) := by
    simpa [weight,pos,hj.ne',hj'] using ht j (by omega)
  have hb (j) (hj : 0 < j) (hj' : j ≤ 6) :
      Red O (δ^j*g.coeff (j+21)) (x (j+15)) := by
    simpa [weight,pos,show ¬j+15 ≤ 15 by omega] using ht (j+15) (by omega)
  obtain ⟨P,hP,h₁,dp⟩ := part (m:=15) y.small y.df hn hs fun j a b => (ha j a b).mem
  obtain ⟨Q,hQ,h₂,dq⟩ := part (m:=6) y.large y.dg hn hs fun j a b => (hb j a b).mem
  refine ⟨δ,P,Q,x 0,hn,hs,ht 0 (by decide),hP,hQ,h₁,h₂,dp,dq,?_⟩
  rintro hD rfl rfl
  by_cases hz : i = 0
  · exact hx (hz.symm ▸ hD)
  by_cases hj : i ≤ 15
  · have hu := hP.coeff (i+7)
    rw [above hn,mul_one,coeff_X_pow,ite_eq_right (by omega)] at hu
    exact hx ((ha i (by omega) hj).unique hu)
  have hu := hQ.coeff ((i-15)+21)
  rw [above hn,mul_one,coeff_X_pow,ite_eq_right (by omega)] at hu
  exact hx (by simpa [Nat.sub_add_cancel (by omega : 15 ≤ i)] using
    (hb (i-15) (by omega) (by omega)).unique hu)

end Short

end J2.ThreeNinetyOne.Eleven
