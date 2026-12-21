module

public import J2.ThreeNinetyOne.Eleven.ShortPress
import J2.Good.Closed

/-! # The cubic equation after contracting the multiples of seven -/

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

namespace Press

theorem base (hg : g.coeff 0 = 1) (dg : g.natDegree ≤ 6) (a : K) :
    contract 7 (C a*X^49*(X^21*g)) = C a*X^10 := by
  have he : contract 7 (C a*g) = C a := by
    ext i
    rw [coeff_contract (by decide),coeff_C_mul,coeff_C]
    split
    next hi => rw [hi,zero_mul,hg,mul_one]
    next hi => rw [coeff_eq_zero_of_natDegree_lt (dg.trans_lt (by omega)),mul_zero]
  rw [show C a*X^49*(X^21*g) = C a*g*expand K 7 (X^10) by
    rw [map_pow,expand_X]; ring,contract_mul_expand (by decide),he]

theorem two (g : K[X]) : contract 7 (2*g) = 2*contract 7 g := by
  ext
  rw [coeff_contract (by decide),coeff_ofNat_mul,coeff_ofNat_mul,coeff_contract (by decide)]

variable [CharP K 7]

local notation "σ" => frobenius K 7

theorem cartier (he : f*g^2 = h^7)
    (ht : GD.radial (g.map σ) = contract 7 (GD.radial g*g^6)) :
    contract 7 (GD.radial g*f*g)*g.map σ = GD.radial (g.map σ)*h.map σ := by
  rw [ht,← contract_mul_power (by decide),← contract_mul_power (by decide),← he]
  congr 1
  ring

theorem read (hh : f*g^2 = h^7) (hd : contract 7 (C b*X^49*g) = C b*X^10)
    (ht : GD.radial (g.map σ) = contract 7 (GD.radial g*g^6))
    (he : 5*GD.radial (contract 7 (f*g^2)) =
      contract 7 (2*(GD.radial g*f*g)+C b*X^49*g)) (ha : a^7 = b) :
    5*GD.radial h*g = 2*h*GD.radial g+C a*X^10*g := by
  rw [hh,Good.contract_power (by decide : 7 ≠ 0),contract_add (by decide),two,hd] at he
  apply Polynomial.map_injective σ (frobenius K 7).injective
  simp only [GD.radial,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_ofNat,
    map_C,map_X,← derivative_map,frobenius_def,ha]
  unfold GD.radial at he
  have hu := cartier hh ht
  unfold GD.radial at hu
  linear_combination (g.map σ)*he + 2*hu

theorem reduced (hh : f*g^2 = h^7) (hg : g.coeff 0 = 1) (dg : g.natDegree ≤ 6)
    (ht : GD.radial ((X^21*g).map σ) =
      contract 7 (GD.radial (X^21*g)*(X^21*g)^6))
    (he : 5*GD.radial (contract 7 (X^7*f*(X^21*g)^2)) =
      contract 7 (2*(GD.radial (X^21*g)*(X^7*f)*(X^21*g))+C b*X^49*(X^21*g))) (ha : a^7 = b) :
    5*GD.radial h*g = 2*h*GD.radial g+C a*X^3*g := by
  have he' : X^7*f*(X^21*g)^2 = (X^7*h)^7 := by
    rw [mul_pow (X^7),← hh]; ring
  have hu := read he' (base hg dg _) ht he ha
  rw [radial_seven h 1,radial_seven g 3] at hu
  apply mul_left_cancel₀ (pow_ne_zero 28 (X_ne_zero (R:=K)))
  linear_combination hu

end Press

theorem from_lift [CharZero K] [CharP (ResidueField O) 7] (hg : RedPoly O g G) :
    GD.radial (G.map (frobenius (ResidueField O) 7)) = contract 7 (GD.radial G*G^6) := by
  obtain ⟨u,_,rfl⟩ := hg
  rw [← Good.contract_power (by decide)]
  exact Good.contract_power_euler (residue O) (by decide : 7 ≠ 0) u

structure Cubic (f g h : K[X]) (a : K) : Prop where
  one : h.coeff 0 = 1
  degree : h.natDegree ≤ 3
  seventh : f*g^2 = h^7
  nz : a ≠ 0
  eqn : 5*GD.radial h*g = 2*h*GD.radial g+C a*X^3*g

theorem Frame.cubic [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 7]
    (fr : Frame O f g δ P Q D) (y : Source O f g h v z c e) :
    ∃ R A, Cubic P Q R A ∧ A^7 = -D := by
  let := Good.closed_residue O
  obtain ⟨hh,he⟩ := fr.equation y
  obtain ⟨R,hr,h₁,dr⟩ := Press.extract fr.p fr.q fr.dp fr.dq hh
  obtain ⟨A,ha⟩ := IsAlgClosed.exists_pow_nat_eq (-D) (by decide : 0 < 7)
  refine ⟨R,A,⟨h₁,dr,hr,?_,Press.reduced hr fr.q fr.dq (from_lift fr.right) he ha⟩,ha⟩
  intro hz
  exact fr.nonzero y (by simpa [hz] using ha.symm)

end Short

end J2.ThreeNinetyOne.Eleven
