module

public import J2.ThreeNinetyOne.Eleven.ShortSixth

/-! # Divisibility and the middle unit in the third response -/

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

namespace Sixth

theorem central [CharP K 7] : (shell K^6).coeff 35 = 1 := by
  have he : (shell K)^6 = Polynomial.expand K 7 ((1+X)^12) := by
    rw [shell,← pow_mul,map_pow,map_add,map_one,expand_X]
  rw [he,show (35:ℕ) = 5*7 from rfl,coeff_expand_mul (by decide),coeff_one_add_X_pow]
  have h₇ : (7:K)=0 := CharP.cast_eq_zero _ 7
  rw [show Nat.choose 12 5 = 792 by decide]
  push_cast
  linear_combination 113*h₇

variable [CharZero K] [CharP (ResidueField O) 7]
  (pr : Profile O f g h r t l w v z c e W) (sol : Solid O r c)
include pr sol

omit [CharZero K] in
theorem residue : Match (Red O) 49 h.coeff (shell (ResidueField O)).coeff := by
  obtain ⟨x,hx⟩ := sol.active
  have st := pr.stage
  intro i hi
  obtain ⟨_,_,hu,_,_,hv,_,_⟩ := st.roots.aligned hx st.frame st.split i hi
  rw [hv.eq ((Inner.shell_red O).coeff i) rfl] at hu
  exact hu

omit [CharZero K] in
theorem middle : Red O ((h^6).coeff 35) 1 := by
  have hh := (residue_rules O).sixth (residue pr sol) 35 (by decide)
  rwa [pow6_eq,pow6_eq,central] at hh

structure Columns (O : ValuationSubring K) (h : K[X]) (v : K) : Prop where
  lower : 7⁻¹*high3 h.coeff 0 ∈ O
  middle : Red O (7⁻¹*high3 h.coeff 1) 5
  upper : v⁻¹*(7⁻¹*high3 h.coeff 2) ∈ O

theorem columns (hb : Bands O (Good.dilate v⁻¹ w) β) (s : Fine.sample O v z h 7⁻¹ x)
    (hw : CoeffBound O v afterSeven (divided (v*β) w)) :
    Columns O h v := by
  obtain ⟨hh,hd⟩ := s.divided_root pr sol hb hw
  have hm := lower hh hd pr.stage.vel hb.root
  have hu := pr.stage.source.sys.one
  refine ⟨?_,?_,upper hh hd pr.stage.vel pr.nz hb.root hu (s.slope pr sol hb)⟩
  · convert mul_mem (Red.ofNat O 34).mem hm using 1
    simp only [high3,pow6_eq]
    norm_num [acc,hu]
    ring
  have hj : Red O (h.coeff 1) 0 := by
    simpa [shell_coeff,slot] using residue pr sol 1 (by decide)
  have hk := ((residue_rules O).sixth (residue pr sol) 34 (by decide))
  rw [pow6_eq] at hk
  have ha := ((Red.ofNat O 5).mul (middle pr sol)).add (((Red.ofNat O 4).mul hj).mul hk)
  rw [mul_one,mul_zero,zero_mul,add_zero] at ha
  convert ha using 1
  simp only [high3,pow6_eq]
  norm_num [acc,hu]
  ring

end Sixth

end Short

end J2.ThreeNinetyOne.Eleven
