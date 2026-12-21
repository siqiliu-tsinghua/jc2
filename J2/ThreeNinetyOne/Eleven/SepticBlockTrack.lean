module

public import J2.ThreeNinetyOne.Eleven.SepticBlockRules
public import J2.ThreeNinetyOne.Eleven.SepticBlockProof

/-! # A simultaneous scale for the high-order reference and the multipliers -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Check.Packed Check.LinearMod

namespace Block

variable {Y : ResidueField O} {δ ρ : K} {x : ℕ → ResidueField O}

def point (p q v z ρ : K) : Series.Point K := ⟨p,q,ρ,v-8*p,z⟩

def errors (h : K[X]) (p q v z c ρ b : K) (i : ℕ) : K :=
  if i < 7 then match i with
    | 0 => 7*p^7
    | 1 => 7*(c-6*p^5)
    | 2 => p^2*(v-8*p)
    | 3 => p*z
    | 4 => p*ρ
    | 5 => 7*p^5*b^2
    | _ => 7*q
  else h.coeff (i-6) - Series.coeffs (point p q v z ρ) (reference (i-6))

def Scaled (O : ValuationSubring K) (h : K[X]) (p q v z c ρ b d : K)
    (x : ℕ → ResidueField O) : Prop :=
  ∀ i < 61, Red O (d*errors h p q v z c ρ b i) (x i)

theorem scale [IsAlgClosed K] [CharZero K] (O : ValuationSubring K) (h : K[X])
    (p q v z c ρ b : K) (hp : p ≠ 0) :
    ∃ d x, Scaled O h p q v z c ρ b d x ∧ ∃ i < 61, x i ≠ 0 := by
  let w (i : Fin 61) := errors h p q v z c ρ b i
  have hw : w 0 ≠ 0 := by change 7*p^7 ≠ 0; exact mul_ne_zero (by norm_num) (pow_ne_zero _ hp)
  obtain ⟨d,_,hm,i,hi⟩ := weighted O w (fun _ => 1) (fun _ => Nat.one_pos) ⟨_,hw⟩
  simp only [pow_one] at hm hi
  let W (j : Fin 61) : O := ⟨w j*d,hm j⟩
  let x (j : ℕ) := if hj : j < 61 then residue O (W ⟨j,hj⟩) else 0
  refine ⟨d,x,fun j hj => ⟨W ⟨j,hj⟩,mul_comm _ _,by simp [x,hj]⟩,i,i.isLt,?_⟩
  simp [x,i.isLt,show W i = 1 from Subtype.ext hi]

variable [CharZero K] [CharP (ResidueField O) 7] (y : Deep O h p q v z c e Y)

include y

theorem control (hδ : Red O δ 0) :
    Series.Control O (point p q v z (7*p^5*δ)) Y := by
  refine ⟨y.small,y.pn,y.ratio,y.middle,?_,?_,y.gap⟩
  · change Red O (7*p^5*δ/p^19) 0
    rw [show 7*p^5*δ/p^19 = 7/p^14*δ by have := y.pn; field_simp]
    simpa using y.ratio.mul hδ
  · change Red O ((v-8*p)/p) 0
    rw [show (v-8*p)/p = v/p-8 by have := y.pn; field_simp]
    have h₇ : (7 : ResidueField O) = 0 := CharP.cast_eq_zero _ 7
    have he : (1:ResidueField O)-8 = 0 := by linear_combination -h₇
    simpa only [Nat.cast_ofNat,he] using y.velocity.sub (Red.ofNat O 8)

variable (hr : Scaled O h p q v z c ρ b d x)

include hr

omit [CharZero K] [CharP (ResidueField O) 7] in
theorem fixed (hi : 53 ≤ i) (hj : i < 56) : x (fixedIndex i) = 0 := by
  have hf (j : ℕ) (hj : j < 61) (he : errors h p q v z c ρ b j = 0) : x j = 0 :=
    (hr j hj).eq (Red.zero O) (by rw [he,mul_zero])
  have hh : i = 53 ∨ i = 54 ∨ i = 55 := by omega
  rcases hh with rfl|rfl|rfl
  · apply hf 7 (by decide)
    norm_num [errors,reference,Series.coeffs,Series.Point.value,point,y.first]
  · apply hf 13 (by decide)
    norm_num [errors,reference,Series.coeffs,Series.Point.value,point,y.seventh]
  · apply hf 20 (by decide)
    norm_num [errors,reference,Series.coeffs,Series.Point.value,point,y.base]

omit [CharZero K] in
theorem tracks (fr : Series.Frame O (point p q v z ρ) d 61 x) :
    Match (Series.Tracks fr) 55 (seed reference) h.coeff := by
  intro i hi
  unfold seed
  split
  · subst i
    apply Series.fixed
    norm_num [reference,Series.coeffs,Series.Point.value,y.sys.one]
  · have h₁ : 6+i < 61 := by omega
    apply Series.track fr _ (Packs.axis x h₁)
    · simpa only [errors,show ¬6+i < 7 by omega,↓reduceIte,
        Nat.add_sub_cancel_left] using hr _ h₁
    have hh : Series.head (reference i) % 7 = Joint.entry true i := heads ⟨i,hi⟩
    rw [CharP.intCast_eq_intCast_mod _ 7,Nat.cast_ofNat,hh]
    exact y.shape i hi

def image (x : ℕ → K) := action 61 (packed matrix) x

omit y hr [CharZero K] [CharP (ResidueField O) 7] in
theorem bounds (hs : Scaled O h p q v z c ρ b d x) :
    Series.Bounds O (point p q v z ρ) d x :=
  ⟨hs 0 (by decide), hs 2 (by decide), hs 3 (by decide), hs 4 (by decide), hs 6 (by decide)⟩

theorem read (hc : Series.Control O (point p q v z ρ) Y) (hi : i < 104) :
    Red O (d*equations h.coeff p v z ρ (7*(c-6*p^5)) (fun _ => 0) i) (image x i) := by
  have fr := hc.frame (bounds hr)
  have ht : Match (Series.Tracks fr) 104 (table reference)
      (equations h.coeff p v z ρ (7*(c-6*p^5)) (fun _ => 0)) := by
    apply (Series.rules fr).block (tracks y hr fr)
    · apply Series.fixed
      norm_num [Series.coeffs,Series.Point.value,point]
    · apply Series.fixed
      norm_num [Series.coeffs,Series.Point.value,point]
    · apply Series.fixed
      norm_num [Series.coeffs,Series.Point.value,point]
    · apply Series.fixed
      norm_num [Series.coeffs,Series.Point.value,point]
    · apply Series.track fr _ (Packs.axis x (by decide : 1 < 61))
      · simpa only [Series.coeffs,sub_zero] using
          (show Red O (d*(7*(c-6*p^5))) (x 1) from hr 1 (by decide))
      simpa [Series.head] using
        (Red.ofNat O 7).mul (y.left.sub ((Red.ofNat O 6).mul (y.small.pow 5)))
    · intro j hj hk
      apply Series.axis fr _ (fixed y hr hj hk)
      unfold fixedIndex
      split_ifs <;> decide
  exact Series.eval (ht i hi) (M := matrix) (entries ⟨i,hi⟩)

end Block

end Septic

end J2.ThreeNinetyOne.Eleven
