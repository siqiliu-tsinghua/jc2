module

public import J2.ThreeNinetyOne.Eleven.ThirteenTableApply
public import J2.ThreeNinetyOne.Eleven.ThirteenPair

/-! # Fixing the coefficients of the five free directions -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Check.Packed
namespace Jet

variable {δ : K} {ξ : Point K} {η : Point (ResidueField O)}
    {γ : Mode} {x : ℕ → ResidueField O}

def Point.Small (O : ValuationSubring K) (ξ : Point K) : Prop :=
  Red O ξ.s 0 ∧ Red O ξ.t 0 ∧ Red O ξ.a 0 ∧ Red O ξ.b 0 ∧ Red O ξ.c 0

def coords (r s t u v : K) : Point K :=
  let a := (-8*r+3*s-u)*4⁻¹
  let b := (-12*r+3*s+2*t-3*u)*4⁻¹
  ⟨(-4*r+2*s+2*t-4*u)*4⁻¹,(16*r-5*s-2*t+5*u)*4⁻¹,a,b,v-5*b-a⟩

def point (h : K[X]) :=
  coords (h.coeff 2-3) (h.coeff 3-3) (h.coeff 4-5) (h.coeff 5-1) (h.coeff 7-5)

def Anchored (h : K[X]) (ξ : Point K) :=
  ∀ i, i ≤ 5 ∨ i = 7 → coeffs ξ (reference i) = h.coeff i

theorem anchored [CharZero K] (h₀ : h.coeff 0 = 1) (h₁ : h.coeff 1 = 5) :
    Anchored h (point h) := by
  intro i hi
  rcases hi with hi|rfl
  · interval_cases i <;>
      norm_num [reference,coeffs,Point.value,point,coords,h₀,h₁] <;> ring
  norm_num [reference,coeffs,Point.value,point,coords]

theorem coords_small [CharP (ResidueField O) 7] {r s t : K} (hr : Red O r 0)
    (hs : Red O s 0) (ht : Red O t 0) (hu : Red O u 0) (hv : Red O v 0) :
    (coords r s t u v).Small O := by
  have h4 := (Red.ofNat O 4).inv (char_ne 4 (by decide))
  have ha : Red O ((-8*r+3*s-u)*4⁻¹) 0 := by
    simpa using (((((Red.ofNat O 8).neg.mul hr).add ((Red.ofNat O 3).mul hs)).sub hu).mul h4)
  have hb : Red O ((-12*r+3*s+2*t-3*u)*4⁻¹) 0 := by
    simpa using (((((Red.ofNat O 12).neg.mul hr).add ((Red.ofNat O 3).mul hs)).add
      ((Red.ofNat O 2).mul ht)).sub ((Red.ofNat O 3).mul hu)).mul h4
  refine ⟨?_,?_,ha,hb,?_⟩
  · simpa [coords] using (((((Red.ofNat O 4).neg.mul hr).add ((Red.ofNat O 2).mul hs)).add
      ((Red.ofNat O 2).mul ht)).sub ((Red.ofNat O 4).mul hu)).mul h4
  · simpa [coords] using (((((Red.ofNat O 16).mul hr).sub ((Red.ofNat O 5).mul hs)).sub
      ((Red.ofNat O 2).mul ht)).add ((Red.ofNat O 5).mul hu)).mul h4
  simpa [coords] using (hv.sub ((Red.ofNat O 5).mul hb)).sub ha

theorem point_small [CharP (ResidueField O) 7]
    (h₀ : Match (Red O) 55 h.coeff (shape (ResidueField O))) :
    (point h).Small O := by
  apply coords_small
  · have he := h₀ 2 (by decide)
    rw [shape,show entry 2 = 3 from rfl,Int.cast_ofNat] at he
    simpa using he.sub (Red.ofNat O 3)
  · have he := h₀ 3 (by decide)
    rw [shape,show entry 3 = 3 from rfl,Int.cast_ofNat] at he
    simpa using he.sub (Red.ofNat O 3)
  · have he := h₀ 4 (by decide)
    rw [shape,show entry 4 = 5 from rfl,Int.cast_ofNat] at he
    simpa using he.sub (Red.ofNat O 5)
  · have he := h₀ 5 (by decide)
    rw [shape,show entry 5 = 1 from rfl,Int.cast_one] at he
    simpa using he.sub (Red.one O)
  · have he := h₀ 7 (by decide)
    rw [shape,show entry 7 = 5 from rfl,Int.cast_ofNat] at he
    simpa using he.sub (Red.ofNat O 5)

def gap (h : K[X]) (ξ : Point K) (i : ℕ) := h.coeff i - coeffs ξ (reference i)

theorem gap_small (hs : ξ.Small O)
    (h₀ : Match (Red O) 55 h.coeff (shape (ResidueField O))) (hi : i < 49) :
    Red O (gap h ξ i) 0 := by
  have fr : Frame .top O ξ 0 3 (fun _ => 0) := by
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

end Jet

end Thirteen

end J2.ThreeNinetyOne.Eleven
