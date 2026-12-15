module

public import J2.LightEight.Force

/-! # Exclude the nonsymmetric centers and determine five residues for the log derivative -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles DoubleSeven
open Residue hiding line

variable {K : Type*} [Field K] {P Q R W U : Plane K} {F G H E Z f : K[X]}
    {a b c d u v w e τ β α J t : K} {j k i r l : ℕ}
open TwoTwentyEight hiding Twin
variable {n : ℕ}
variable {p q ν μ x y z g d₀ d₁ ε : K}
variable {M T A B : K[X]} {m : K}
open Check (value)
variable {o l h' u' v' : K}
variable {r s h j₀ j₁ : K}
open Good IsLocalRing DoubleSeven.Extra
variable {D : ValuationSubring K} [CharP (ResidueField D) 5189] {ι : Fin 5}

def markU : Fin 5 → ℕ
  | 0 => 4871
  | 1 => 3938
  | 2 => 3183
  | 3 => 3521
  | 4 => 1523

def scaled_num {L : Type*} [CommRing L] (x y : L) := 13*numerator x y-7*divisor x y

def Valid (L : Type*) [CommRing L] (i : Fin 5) :=
  let x := ((seed i).r : L)
  let y := ((seed i).s : L)
  obstruction x y ≠ 0 ∧ divisor x y ≠ 0 ∧ divisor x y*markU i = scaled_num x y

local instance : Fact (Nat.Prime 5189) := ⟨ClockSystem.split_prime⟩

private theorem valid (L : Type*) [Field L] [CharP L 5189] (i : Fin 5) : Valid L i := by
  let φ := ZMod.castHom (dvd_refl 5189) L
  have he : ∀ j, Valid Fp j := by unfold Valid; decide +kernel
  obtain ⟨h,g,f⟩ := he i
  have ho := φ.injective.ne h
  have hd := φ.injective.ne g
  have hv := congrArg φ f
  simpa [map_ofNat,Valid,scaled_num,obstruction,numerator,divisor] using And.intro ho (And.intro hd hv)

private theorem specialize (h : Chosen D ι p ν x y) :
    obstruction x y ≠ 0 ∧ divisor x y ≠ 0 ∧
      ∀ a, divisor x y*a = numerator x y → Red D (13*a-7) (markU ι) := by
  obtain ⟨ho,hd,hs⟩ := valid (ResidueField D) ι
  obtain ⟨u,hu,hu'⟩ := h.first
  obtain ⟨v,hv,hv'⟩ := h.second
  have eo : Red D (obstruction x y) (obstruction (seed ι).r (seed ι).s) :=
    ⟨obstruction u v,by
      change D.subtype (obstruction u v) = _
      simp only [obstruction,divisor,map_mul,map_sub,map_add,map_neg,map_pow,map_ofNat,
        show D.subtype u = x from hu,show D.subtype v = y from hv],by simp [map_ofNat,obstruction,divisor,hu',hv']⟩
  have ed : Red D (divisor x y) (divisor (seed ι).r (seed ι).s) :=
    ⟨divisor u v,by
      change D.subtype (divisor u v) = _
      simp only [divisor,map_mul,map_sub,map_pow,map_ofNat,
        show D.subtype u = x from hu,show D.subtype v = y from hv],by simp [map_ofNat,divisor,hu',hv']⟩
  have en : Red D (scaled_num x y) (scaled_num (seed ι).r (seed ι).s) :=
    ⟨scaled_num u v,by
      change D.subtype (scaled_num u v) = _
      simp only [scaled_num,numerator,divisor,map_mul,map_sub,map_pow,map_ofNat,
        show D.subtype u = x from hu,show D.subtype v = y from hv],
      by simp [map_ofNat,scaled_num,numerator,divisor,hu',hv']⟩
  refine ⟨eo.ne ho,ed.ne hd,fun a ha => en.solve ed hd ?_ hs⟩
  unfold scaled_num
  linear_combination 13*ha

theorem lock (h : Chosen D ι p ν x y) (u : Force w x y r (w-1) (-1) a)
    (v : Force w x y r w 1 b) (hs : gap w = 0 ∨ prod w = -1)
    (hl : w-1 ≠ 0) (hr : w ≠ 0) :
    gap w = 0 ∧ a = b ∧ Red D (13*a-7) (markU ι) := by
  obtain ⟨ho,hd,hs'⟩ := specialize h
  have hw := symmetric u v hs ho
  have ha := u.half hw (by unfold gap at hw; linear_combination -hw) hl
  have hb := v.half hw (by unfold gap at hw; linear_combination -hw) hr
  exact ⟨hw,mul_left_cancel₀ hd (ha.trans hb.symm),hs' a ha⟩

end J2.LightEight
