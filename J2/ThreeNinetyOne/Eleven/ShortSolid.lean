module

public import J2.ThreeNinetyOne.Eleven.ShortCoarseRows

/-! # Integrality of the scalar and divisibility of the outer coefficients -/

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
open Tangent

variable {x : ℕ → ResidueField O}

variable {ε : K} {W : Polynomial (ResidueField O)} {N : K[X]} {β : K}

/-- After dividing the outer column by seven it is still integral. -/
structure Solid (O : ValuationSubring K) (r : K[X]) (c : K) : Prop where
  active : ∃ x : ℕ → ResidueField O, Edge.Bound O r (7⁻¹) x
  scalar : c ∈ O

namespace Coarse

variable [CharZero K] [CharP (ResidueField O) 7]
  {y : ℕ → ResidueField O} {S T : ResidueField O}

theorem solid [IsAlgClosed K] (pr : Profile O f g h r t l w v z c e W)
    (hb : Bands O (Good.dilate v⁻¹ w) β) : Solid O r c := by
  obtain ⟨d,x,y,S,T,sc,hn⟩ := choose O r v (β-1) (v⁻¹^2*z) c
  have hx : x 0 ≠ 0 := by
    intro hz
    have hs : Red O (d*7) 0 := hz ▸ sc.first.scaled 0 (by decide)
    have hu := Common.narrow_rows hz (fun i hi j hj =>
      ((sc.first.scaled _ hi).mul (sc.second.scaled _ hj)).eq
        ((sc.first.scaled _ hj).mul (sc.second.scaled _ hi)) (by ring))
      (fun _ hi _ => vanish pr hb sc hs hi)
    obtain ⟨he,hf⟩ := hu.empty (vanish pr hb sc hs (by decide))
    obtain ⟨hS,hT⟩ := centered pr hb sc hs
    exact hn hS hT he hf
  have ha : Red O (d*7) (x 0) := sc.first.scaled 0 (by decide)
  have hd := left_ne_zero_of_mul (ha.ne hx)
  refine ⟨⟨fun i => (x 0)⁻¹*x i,⟨?_⟩⟩,?_⟩
  · intro i hi
    convert (ha.inv hx).mul (sc.first.scaled _ hi) using 1
    field_simp
  have hc : Red O (d*c*7) (y 0) := sc.second.scaled 0 (by decide)
  convert ((ha.inv hx).mul hc).mem using 1
  field_simp

end Coarse

variable [CharZero K]

theorem Solid.coeff (hs : Solid O r c) (hi : 0 < i) (hj : i < 7) :
    Cong7 O (r.coeff i) 0 := by
  obtain ⟨x,hx⟩ := hs.active
  have hu := hx.scaled i hj
  rw [Edge.data,ite_eq_right hi.ne'] at hu
  apply Cong7.make O.zero_mem
  rw [sub_zero]
  convert (hu.mul (Red.ofNat O 4)).mem using 1
  ring

theorem Solid.lift [CharP (ResidueField O) 7] (hs : Solid O r c)
    (hh : Split O f r t) (hl : l.coeff 0 = 1) (he : Agree 55 (l^4) r)
    (hi : 0 < i) (hj : i < 7) : Cong7 O (l.coeff i) 0 := by
  obtain ⟨x,hx⟩ := hs.active
  apply Cong7.make O.zero_mem
  rw [sub_zero]
  exact (hx.early hh hl he hi hj).mem

theorem Profile.solid [CharP (ResidueField O) 7] [IsAlgClosed K]
    (pr : Profile O f g h r t l w v z c e W) : Solid O r c := by
  obtain ⟨β,hb⟩ := pr.bands
  exact Coarse.solid pr hb

end Short

end J2.ThreeNinetyOne.Eleven
