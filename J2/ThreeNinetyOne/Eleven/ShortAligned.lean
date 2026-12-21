module

public import J2.ThreeNinetyOne.Eleven.ShortParallel

/-! # The outer response rows act additively on the inner root -/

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

def shell (K : Type*) [Field K] : K[X] := (1+X^7)^2

def slot (i : ℕ) := if i = 0 then 1 else if i = 7 then 2 else if i = 14 then 1 else 0

theorem shell_coeff (K : Type*) [Field K] (i : ℕ) : (shell K).coeff i = slot i := by
  rw [shell,show (1+X^7:K[X])^2 = 1+2*X^7+X^14 by ring,
    coeff_add,coeff_add,coeff_one,coeff_ofNat_mul,coeff_X_pow,coeff_X_pow,slot]
  split_ifs <;> first | omega | norm_num

theorem outer_unit (fr : Frame O f g δ P Q D)
    (hw : RedPoly O (Good.dilate δ w) H) (hu : w.coeff 0 = 1) : RedPoly O w 1 := by
  apply RedPoly.of_coeff
  intro i
  by_cases hi : i = 0
  · rw [hi,hu,coeff_one_zero]; exact Red.one O
  have ht := (hw.coeff i).mul (fr.small.pow i)
  rw [coeff_dilate,zero_pow hi,mul_zero,mul_assoc,← mul_pow,mul_inv_cancel₀ fr.nz,
    one_pow,mul_one] at ht
  rw [coeff_one,ite_eq_right hi]
  exact ht

open Parallel

theorem Edge.Bound.parallel [CharP (ResidueField O) 7] (b : Edge.Bound O r d x)
    (hs : Split O f r t) (hl : l.coeff 0 = 1) (he : Agree 55 (l^4) r) :
    Match (Parallel O d) 49 (join l.coeff (shell K).coeff) (join l.coeff (shell K).coeff) := by
  have hn : ∀ i : Fin 49, (7:ℤ) ∣ (Edge.lift i:ℤ) - slot i := by decide +kernel
  intro i hi
  obtain ⟨hu,y,_,ht⟩ := Edge.root hs b hl he i hi
  obtain ⟨u,hd⟩ := hn ⟨i,hi⟩
  change (Edge.lift i:ℤ)-(slot i:ℤ) = _ at hd
  have hh : (Edge.lift i:ResidueField O) = slot i := by
    have hm := (CharP.intCast_eq_zero_iff (ResidueField O) 7 _).mpr (hn ⟨i,hi⟩)
    simpa [sub_eq_zero] using hm
  simp only [Edge.seed,Tangent.Layer.ref,Int.cast_zero,zero_mul,add_zero,Int.cast_natCast] at hu ht
  rw [hh] at hu
  rw [join,shell_coeff]
  refine step hu (Red.nat _ _) (B:=y+x 0*u) ?_
  have hx : (Edge.lift i:K) - (slot i:K) = 7*(u:K) := by
    simpa only [Int.cast_sub,Int.cast_natCast,Int.cast_mul,Int.cast_ofNat] using
      congrArg (Int.cast : ℤ → K) hd
  have hv : Red O (d*7) (x 0) := b.frame.seven
  convert ht.add (hv.mul (Red.int O u)) using 1
  linear_combination d*hx

def Aligned (O : ValuationSubring K) (d : K) (h l w : K[X]) :=
  Match (Parallel O d) 49 (join h.coeff (shell K*w).coeff) (join l.coeff (shell K).coeff)

theorem Roots.aligned [CharP (ResidueField O) 7] (ht : Roots O h r t l w δ P H)
    (b : Edge.Bound O r d x) (fr : Frame O f g δ P Q D) (hs : Split O f r t) :
    Aligned O d h l w := by
  have hl := b.parallel hs ht.l0 ht.left
  have hw := outer_unit fr ht.large ht.w0
  have he : Match (Parallel O d) 49 (join w.coeff w.coeff) (join (1:K[X]).coeff (1:K[X]).coeff) :=
    fun i _ => same (hw.coeff i) ((RedPoly.one O).coeff i)
  intro i hi
  have hu := (Parallel.rules O d).times hl he i hi
  rw [Parallel.prod _ _ _ _ hi,Parallel.prod _ _ _ _ hi,mul_one,mul_one] at hu
  rw [join,join,ht.product.coeff (by omega : i < 55)]
  exact hu

namespace Aligned
variable (ha : Aligned O d h l w)
include ha

theorem high_2 (hi : i < 10) :
    Parallel O d (high2 h.coeff i,high2 (shell K*w).coeff i)
      (high2 l.coeff i,high2 (shell K).coeff i) := by
  have hu := (Parallel.rules O d).far2 ha i hi
  rwa [high2_pair _ _ hi,high2_pair _ _ hi] at hu

theorem low_2 (hv : Red O v 0) (hz : Red O z 0) (hi : i < 49) :
    Parallel O d (low2 h.coeff 1 v z i,low2 (shell K*w).coeff 1 v z i)
      (low2 l.coeff 1 0 0 i,low2 (shell K).coeff 1 0 0 i) := by
  have hu := (Parallel.rules O d).second (by decide) ha (same (Red.one O) (Red.one O))
    (same hv (Red.zero O)) (same hz (Red.zero O)) i hi
  rwa [low2_pair _ _ _ _ _ _ hi,low2_pair _ _ _ _ _ _ hi] at hu

theorem high_3 (hi : i < 9) :
    Parallel O d (high3 h.coeff i,high3 (shell K*w).coeff i)
      (high3 l.coeff i,high3 (shell K).coeff i) := by
  have hu := (Parallel.rules O d).far3 ha i hi
  rwa [high3_pair _ _ hi,high3_pair _ _ hi] at hu

theorem low_3 (hv : Red O v 0) (hz : Red O z 0) (hi : i < 49) :
    Parallel O d (low3 h.coeff 1 v z i,low3 (shell K*w).coeff 1 v z i)
      (low3 l.coeff 1 0 0 i,low3 (shell K).coeff 1 0 0 i) := by
  have hu := (Parallel.rules O d).third (by decide) ha (same (Red.one O) (Red.one O))
    (same hv (Red.zero O)) (same hz (Red.zero O)) i hi
  rwa [low3_pair _ _ _ _ _ _ hi,low3_pair _ _ _ _ _ _ hi] at hu

end Aligned

end Short

end J2.ThreeNinetyOne.Eleven
