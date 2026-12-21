module

public import J2.ThreeNinetyOne.Eleven.ProjectiveScale

/-! # Reduction of a scaled monomial -/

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


variable {B D : ResidueField O} {u : ℤ} {l : ℕ}

/-- Replace each triple of p's by a pair of q's times the integral ratio. -/
def remExp (a : ℕ × ℕ) := a.1%3

def depth (a : ℕ × ℕ) := a.2+2*(a.1/3)

abbrev allowed (k l : ℕ) (a : ℕ × ℕ) := l ≤ depth a ∧ k+l ≤ remExp a+depth a

def initialPart (k l : ℕ) (u : ℤ) (c : Array2) (r : ℕ) (a : ℕ × ℕ) : ℤ :=
  if remExp a = r ∧ l ≤ depth a ∧ k+l = r+depth a then c a*u^(a.1/3) else 0

theorem Scale.rewrite (x : Scale O d p q B D u) (a : ℕ × ℕ) (c : ℤ)
    (ha : allowed k l a) :
    d^k*q⁻¹^l*((c:K)*p^a.1*q^a.2) =
    (c:K)*(p^3*q⁻¹^2)^(a.1/3)*(d*p)^remExp a*(d*q)^(depth a-l)*
      d⁻¹^(remExp a+depth a-l-k) := by
  have hd := x.nz
  have hq := x.ne
  have hw : remExp a+3*(a.1/3) = a.1 := Nat.mod_add_div _ _
  have hu : d^remExp a*d^(depth a-l) = d^k*d^(remExp a+depth a-l-k) := by
    unfold allowed at ha
    rw [← pow_add,← pow_add,show remExp a+(depth a-l)=k+(remExp a+depth a-l-k) by omega]
  have hv : q^(depth a-l)*q^l = q^a.2*q^(2*(a.1/3)) := by
    rw [← pow_add,Nat.sub_add_cancel ha.1,← pow_add,depth]
  rw [mul_pow,mul_pow,mul_pow,← pow_mul,← pow_mul,inv_pow,inv_pow,inv_pow]
  calc
    _ = (c:K)*(p^(remExp a+3*(a.1/3)))*(q^a.2*q^(2*(a.1/3)))*
        (d^k*d^(remExp a+depth a-l-k))*(q^l)⁻¹*(q^(2*(a.1/3)))⁻¹*
          (d^(remExp a+depth a-l-k))⁻¹ := by rw [hw]; field_simp
    _ = _ := by rw [← hu,← hv,pow_add]; field_simp

theorem Scale.term (x : Scale O d p q B D u) (c : Array2) (a : ℕ × ℕ)
    (hk : k+l ≤ 6) (ha : allowed k l a ∨ 7 ∣ c a) :
    Red O (d^k*q⁻¹^l*((c a:K)*p^a.1*q^a.2))
      ((initialPart k l u c 0 a:ResidueField O)*D^k+
        (initialPart k l u c 1 a:ResidueField O)*B*D^(k-1)+
        (initialPart k l u c 2 a:ResidueField O)*B^2*D^(k-2)) := by
  by_cases hg : allowed k l a
  · rw [x.rewrite a _ hg]
    have hh := ((((Red.int O (c a)).mul (x.ratio.pow (a.1/3))).mul
      (x.first.pow (remExp a))).mul (x.second.pow (depth a-l))).mul
      (x.small.pow (remExp a+depth a-l-k))
    convert hh using 1
    unfold allowed at hg
    by_cases he : k+l = remExp a+depth a
    · rw [show remExp a+depth a-l-k=0 by omega,pow_zero,mul_one,
        show depth a-l=k-remExp a by omega]
      have hr : remExp a < 3 := Nat.mod_lt _ (by decide)
      interval_cases ht : remExp a <;> simp [initialPart,ht,hg.1,he]
    have hz (r : ℕ) : initialPart k l u c r a = 0 :=
      by
        rw [initialPart,ite_eq_right]
        exact fun h => he (h.1.symm ▸ h.2.2)
    simp only [hz,Int.cast_zero,zero_mul,add_zero,zero_pow
      (by omega : remExp a+depth a-l-k ≠ 0),mul_zero]
  have hz (r : ℕ) : initialPart k l u c r a = 0 :=
    by
      rw [initialPart,ite_eq_right]
      exact fun h => hg ⟨h.2.1,by rw [h.1,h.2.2]⟩
  obtain ⟨v,hv⟩ := ha.resolve_left hg
  have hh := (((x.clear k l hk).mul (Red.int O v)).mul (x.left.pow a.1)).mul
    (x.right.pow a.2)
  simp only [zero_mul] at hh
  simp only [hz,Int.cast_zero,zero_mul,add_zero,hv,Int.cast_mul,Int.cast_ofNat]
  convert hh using 1
  ring

end DoublePlus

end J2.ThreeNinetyOne.Eleven
