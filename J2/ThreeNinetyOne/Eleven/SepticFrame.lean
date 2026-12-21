module

public import J2.ThreeNinetyOne.Eleven.SepticBounds

/-! # Scaled readings for the retained monomials -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Check.Packed
namespace Series

variable {ξ : Point K} {x : ℕ → ResidueField O} {Y : ResidueField O}

def Recorded (O : ValuationSubring K) (ξ : Point K) (d : K)
    (x : ℕ → ResidueField O) (m : Mon) :=
  ∃ y, Packs 61 x (coord m) y ∧ Red O (d*((factor m:K)*ξ.value m)) y

namespace Control

variable (y : Control O ξ Y) (hb : Bounds O ξ d x)
include y hb

theorem pure (i j : ℕ) (hi : i+7*j ≤ 21) :
    Recorded O ξ d x (i,j,0,0,0) := by
  by_cases h₁ : i+7*j < 7
  · have hj : j = 0 := by omega
    subst j
    have ht : ∀ j : Fin 7, coord (j,0,0,0,0) = lit 0 ∧ factor (j,0,0,0,0) = 49 := by
      decide +kernel
    obtain ⟨hc,hf⟩ := ht ⟨i,by omega⟩
    rw [Recorded,hc,hf]
    refine ⟨_,Packs.zero _ _,?_⟩
    simpa [Point.value,mul_assoc] using (y.multiple hb).mul (y.small.pow i)
  by_cases h₂ : i+7*j = 7
  · have ht : (i = 7 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by omega
    rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨_,Packs.axis x (by decide : 0 < 61),?_⟩
      rw [show factor (7,0,0,0,0) = 7 by decide]
      simpa [Point.value] using hb.top
    refine ⟨_,Packs.axis x (by decide : 6 < 61),?_⟩
    rw [show factor (0,1,0,0,0) = 7 by decide]
    simpa [Point.value] using hb.mid
  have h₃ : 7 < i+7*j := by omega
  have ht : ∀ i : Fin 22, ∀ j : Fin 4, 7 < i.val + 7*j.val → i.val+7*j.val ≤ 21 →
      coord (i,j,0,0,0) = lit 0 ∧ factor (i,j,0,0,0) = 7 := by decide +kernel
  obtain ⟨hc,hf⟩ := ht ⟨i,by omega⟩ ⟨j,by omega⟩ h₃ hi
  rw [Recorded,hc,hf]
  refine ⟨_,Packs.zero _ _,?_⟩
  have ht := hb.top.mul (y.scaled (i,j,0,0,0) (i:=7)
    (by simp only [weight]; omega) (Or.inl (by simp only [weight]; omega)))
  rw [mul_zero] at ht
  convert ht using 1
  push_cast
  field_simp [y.pn]

theorem weak : Red O (d*(7*ξ.s)) 0 ∧ Red O (d*(7*ξ.z)) 0 ∧ Red O (d*(7*ξ.r)) 0 := by
  have hs := (hb.vel.mul y.ratio).mul (y.small.pow 12)
  have hz := (hb.gap.mul y.ratio).mul (y.small.pow 13)
  have hr := (hb.corr.mul y.ratio).mul (y.small.pow 13)
  rw [zero_pow (by decide : 12 ≠ 0),mul_zero] at hs
  rw [zero_pow (by decide : 13 ≠ 0),mul_zero] at hz hr
  refine ⟨?_,?_,?_⟩
  · convert hs using 1
    field_simp [y.pn]
  · convert hz using 1
    field_simp [y.pn]
  convert hr using 1
  field_simp [y.pn]

theorem keep (m : Mon) (hm : m ∈ slots) : Recorded O ξ d x m := by
  obtain ⟨hs,hz,hr⟩ := y.weak hb
  simp only [slots,List.mem_append,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_cons,
    List.not_mem_nil,or_false] at hm
  rcases hm with ⟨j,hj,i,hi,rfl⟩|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact y.pure hb _ _ (by omega)
  · refine ⟨_,Packs.zero _ _,?_⟩
    simpa [factor,index,Point.value] using hr
  · refine ⟨_,Packs.axis x (by decide : 4 < 61),?_⟩
    simpa [factor,index,Point.value] using hb.corr
  · refine ⟨_,Packs.zero _ _,?_⟩
    simpa [factor,index,Point.value] using hs
  · refine ⟨_,Packs.zero _ _,?_⟩
    convert hs.mul y.small using 1 <;> norm_num [factor,index,Point.value]
    ring
  · refine ⟨_,Packs.axis x (by decide : 2 < 61),?_⟩
    simpa [factor,index,Point.value] using hb.vel
  · refine ⟨_,Packs.zero _ _,?_⟩
    convert hs.mul y.small_all.2.2.2.1 using 1 <;> norm_num [factor,index,Point.value]
    ring
  · refine ⟨_,Packs.zero _ _,?_⟩
    simpa [factor,index,Point.value] using hz
  · refine ⟨_,Packs.axis x (by decide : 3 < 61),?_⟩
    simpa [factor,index,Point.value] using hb.gap

theorem frame [CharP (ResidueField O) 7] [CharZero K] : Frame O ξ d 61 x :=
  ⟨y.multiple hb,y.tail hb,y.keep hb,y.small_all⟩

end Control
end Series

end Septic

end J2.ThreeNinetyOne.Eleven
