module

public import J2.ThreeNinetyOne.Eleven.ThirteenSevenApply
public import J2.ThreeNinetyOne.Eleven.ThirteenPoint

/-! # Two further coordinates from the third high column -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Check.Packed
namespace Seven

variable {δ : K} {ξ : Point K} {η : Point (ResidueField O)}
    {γ : Mode} {x : ℕ → ResidueField O}

def Point.Small (O : ValuationSubring K) (ξ : Point K) : Prop :=
  Red O ξ.s 0 ∧ Red O ξ.t 0 ∧ Red O ξ.a 0 ∧ Red O ξ.b 0 ∧ Red O ξ.c 0 ∧ Red O ξ.j 0 ∧ Red O ξ.k 0

def point (h : K[X]) : Point K :=
  let r := Jet.point h
  ⟨r.s,r.t,r.a,r.b,r.c,high3 h.coeff 0,high3 h.coeff 2⟩

def Anchored (h : K[X]) (ξ : Point K) :=
  ∀ i, i ≤ 5 ∨ i = 7 → coeffs ξ (reference i) = h.coeff i

theorem anchored [CharZero K] (h₀ : h.coeff 0 = 1) (h₁ : h.coeff 1 = 5) :
    Anchored h (point h) := by
  intro i hi
  rcases hi with hi|rfl
  · interval_cases i <;>
      norm_num [reference,coeffs,Point.value,point,Jet.point,Jet.coords,h₀,h₁] <;> ring
  norm_num [reference,coeffs,Point.value,point,Jet.point,Jet.coords]
  ring

theorem point_small [CharP (ResidueField O) 7]
    (y : Window O h p q d z a b A B D Z) : (point h).Small O := by
  obtain ⟨hs,ht,ha,hb,hc⟩ := Jet.point_small y.root
  exact ⟨hs,ht,ha,hb,hc,y.high3_zero (by decide),y.high3_zero (by decide)⟩

def gap (h : K[X]) (ξ : Point K) (i : ℕ) := h.coeff i - coeffs ξ (reference i)

theorem gap_small (hs : ξ.Small O)
    (h₀ : Match (Red O) 55 h.coeff (shape (ResidueField O))) (hi : i < 49) :
    Red O (gap h ξ i) 0 := by
  have fr : Frame 21 O ξ 0 3 (fun _ => 0) := by
    refine ⟨by rw [zero_mul]; exact Red.zero O,fun _ _ => ?_,fun m _ => ?_,hs⟩
    · rw [zero_mul]
      exact Red.zero O
    rw [zero_mul]
    refine ⟨0,?_,Red.zero O⟩
    unfold coord
    split_ifs <;> first | exact Packs.axis (fun _ => 0) (by decide) | exact Packs.zero _ _
  have he := center fr (reference i)
  rw [show head (reference i) = entry i from heads ⟨i,hi⟩] at he
  simpa only [gap,shape,sub_self] using (h₀ i (by omega)).sub he

end Seven

end Thirteen

end J2.ThreeNinetyOne.Eleven
