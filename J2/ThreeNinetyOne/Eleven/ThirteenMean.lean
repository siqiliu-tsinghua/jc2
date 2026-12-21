module

public import J2.ThreeNinetyOne.Eleven.ThirteenCenter

/-! # The reduced mean on the thirteenth power branch -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent
namespace Center

theorem reduce {s : ℕ → K} {t : ℕ → ResidueField O} (ht : Match (Red O) 6 s t)
    (hd : Red O d D) (hz : Red O z Z) : Red O (core s d z) (core t D Z) := by
  have h0 := ht 0 (by decide)
  have h1 := ht 1 (by decide)
  have h2 := ht 2 (by decide)
  have h3 := ht 3 (by decide)
  have h4 := ht 4 (by decide)
  have h5 := ht 5 (by decide)
  have r := (((((h0.pow 4).mul h5).add
    (((Red.ofNat O 8).mul (h0.pow 3)).mul ((h1.mul h4).add (h2.mul h3)))).add
    (((Red.ofNat O 28).mul (h0.pow 2)).mul (((h1.pow 2).mul h3).add (h1.mul (h2.pow 2))))).add
    ((((Red.ofNat O 56).mul h0).mul (h1.pow 3)).mul h2)).add ((Red.ofNat O 14).mul (h1.pow 5))
  have w := ((((Red.ofNat O 4).mul (h0.pow 2)).mul h3).add
    ((((Red.ofNat O 24).mul h0).mul h1).mul h2)).add ((Red.ofNat O 20).mul (h1.pow 3))
  exact (((hd.pow 4).mul r).sub (((hd.pow 2).mul hz).mul w)).add
    (((Red.ofNat O 6).mul h1).mul (hz.pow 2))

set_option maxHeartbeats 2000000 in
theorem coefficients [CharP K 7] (u v : K) :
    let t := meanAux (shape K) u v 6
    t 0 = u ∧ t 1 = 2*(v+u) ∧ t 2 = 2*(v-u) ∧ t 3 = 2*(u-v) ∧
      t 4 = 2*(v-u) ∧ t 5 = 2*(u-v) := by
  have h₇ : (7:K) = 0 := CharP.cast_eq_zero _ 7
  have h₀ : shape K 0 = 1 := by rw [shape,show entry 0 = 1 from rfl,Int.cast_one]
  have h₁ : shape K 1 = 5 := by rw [shape,show entry 1 = 5 from rfl,Int.cast_ofNat]
  have h₂ : shape K 2 = 3 := by rw [shape,show entry 2 = 3 from rfl,Int.cast_ofNat]
  have h₃ : shape K 3 = 3 := by rw [shape,show entry 3 = 3 from rfl,Int.cast_ofNat]
  have h₄ : shape K 4 = 5 := by rw [shape,show entry 4 = 5 from rfl,Int.cast_ofNat]
  have h₅ : shape K 5 = 1 := by rw [shape,show entry 5 = 1 from rfl,Int.cast_one]
  norm_num [meanAux,move,back,acc,h₀,h₁,h₂,h₃,h₄,h₅]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linear_combination (6*u)*h₇
  · linear_combination (-6*u+6*v)*h₇
  · linear_combination (22*u-6*v)*h₇
  · linear_combination (-102*u+22*v)*h₇
  · linear_combination (438*u-102*v)*h₇
  · linear_combination (-1926*u+438*v)*h₇

set_option maxHeartbeats 1000000 in
theorem formula [CharP K 7] (u v d z : K) :
    core (meanAux (shape K) u v 6) d z =
      d^4*u^4*(u-v)+d^2*z*(-2*u^3-3*u^2*v-2*u*v^2+v^3)-2*(u+v)*z^2 := by
  have h₇ : (7:K) = 0 := CharP.cast_eq_zero _ 7
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := coefficients u v
  rw [core,h₀,h₁,h₂,h₃,h₄,h₅]
  linear_combination (-9*d^4*u^5+73*d^4*u^4*v+576*d^4*u^3*v^2+896*d^4*u^2*v^3+
    448*d^4*u*v^4+64*d^4*v^5-10*d^2*u^3*z-67*d^2*u^2*v*z-82*d^2*u*v^2*z-
    23*d^2*v^3*z+2*u*z^2+2*v*z^2)*h₇

end Center

theorem Window.center [CharZero K] [CharP (ResidueField O) 7]
    (y : Window O h p q d z a b A B D Z) :
    D^4*A^4*(A-B)+D^2*Z*(-2*A^3-3*A^2*B-2*A*B^2+B^3)-2*(A+B)*Z^2 = 0 := by
  rw [← Center.formula]
  have hh : Match (Red O) 6 h.coeff (shape (ResidueField O)) := fun i hi => y.root i (by omega)
  exact (Center.reduce ((residue_rules O).recursion 6 hh y.rp y.rq) y.rd y.rz).of_eq_zero
    (Center.zero y)

end Thirteen

end J2.ThreeNinetyOne.Eleven
