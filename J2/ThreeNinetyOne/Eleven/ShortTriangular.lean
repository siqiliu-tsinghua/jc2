module

public import J2.ThreeNinetyOne.Eleven.ShortContrast

/-! # Solving the three triangular differences at a common scale -/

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

namespace Window

theorem principal_zero [CharP (ResidueField O) 7] (ha : Red O a A) (hb : Red O b B)
    (hu : Red O (d*u) 0) (hz : ∀ i, 0 < i → i ≤ 3 → Red O (d*principal a e p q u b i) 0) :
    Red O (d*e) 0 ∧ Red O (d*p) 0 ∧ Red O (d*q) 0 := by
  have he : Red O (d*e) 0 := by
    have hr := hu.mul (((Red.ofNat O 2).mul hb).add (Red.ofNat O 3))
    have hh := hr.sub (hz 1 (by decide) (by decide))
    rw [zero_mul,sub_zero,principal] at hh
    convert hh using 1
    ring
  have hp : Red O (d*p) 0 := by
    have hr := he.mul (ha.sub (Red.ofNat O 2))
    have hh := (hz 2 (by decide) (by decide)).sub hr
    rw [zero_mul,sub_zero,principal] at hh
    exact hh.solve (Red.ofNat O 3) (char_ne 3 (by decide)) (by ring) (mul_zero _)
  have hr := (hp.mul (ha.sub (Red.one O))).add (he.mul ((Red.ofNat O 3).sub hb))
  have hh := hr.sub (hz 3 (by decide) (by decide))
  rw [zero_mul,zero_mul,add_zero,sub_zero,principal] at hh
  exact ⟨he,hp,hh.solve (Red.ofNat O 2) (char_ne 2 (by decide)) (by ring) (mul_zero _)⟩

theorem triangular [CharZero K] [CharP (ResidueField O) 7]
    (pr : Profile O f g h r t l w v z c e W) (sol : Solid O r c)
    (hb : Bands O (Good.dilate v⁻¹ w) β) (hs : Red O (d*7) 0)
    (hz : ∀ i, 0 < i → i ≤ 3 → Red O (d*contrast v z h i) 0) :
    ∀ i, 0 < i → i ≤ 3 → Red O (d*(front v h i - band β i)) 0 := by
  have hu := (sixth pr sol hb).scale hs
  rw [sub_zero] at hu
  have he : Red O (d*(v*h.coeff 6)) 0 := by
    simpa only [mul_left_comm v,zero_mul] using pr.stage.vel.mul hu
  have ht := principal_zero (e:=changeAt v h 1) (p:=changeAt v h 2) (q:=changeAt v h 3)
    (front_red pr sol hb (by decide : 1 < 7)) pr.gap he (by
      intro i hi hj
      have hh := (hz i hi hj).sub ((reduced pr sol hb hi hj).scale hs)
      rwa [← mul_sub,sub_sub_cancel,sub_zero] at hh)
  intro i hi hj
  apply transfer pr sol hb hs (by omega)
  interval_cases i
  · exact ht.1
  · exact ht.2.1
  exact ht.2.2

end Window

end Short

end J2.ThreeNinetyOne.Eleven
