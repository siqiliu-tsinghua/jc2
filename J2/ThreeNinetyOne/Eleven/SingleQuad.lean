module

public import J2.ThreeNinetyOne.Eleven.SingleMatrix
public import J2.ThreeNinetyOne.Eleven.SingleFlat

/-! # A pair of rational matrices for each quadratic direction -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Single

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Check.Packed Check.LinearMod

namespace Quad

def generators : List (ℕ × ℕ) := [(4,1)]

def seed (plain : Bool) (i : ℕ) : Expansion :=
  let c := sample plain i
  ⟨c,Check.emit 1 c (Flat.tail plain i),if i < 2 then lit 0 else Tangent.axis i⟩

def vel : Expansion := ⟨0,[(2,1)],Tangent.axis 49⟩

def table (plain : Bool) (k i : ℕ) : Expansion :=
  if i = 47 then ⟨0,[],Tangent.axis 2⟩
  else if i < 65 then compact generators (seed plain) ((1:ℕ):Expansion) vel (k:Expansion) i
  else ⟨0,[],Tangent.axis 7⟩

def test (plain : Bool) (sel data : ℕ → ℕ) (k i : ℕ) : Prop :=
  (table plain k (sel i)).checked generators ∧
    ∀ j : Fin 50,
      (matrix generators (table plain k ∘ sel) i j-packed data i j) % 7 = 0

instance (plain : Bool) (sel data : ℕ → ℕ) (k i : ℕ) :
    Decidable (test plain sel data k i) := by unfold test; infer_instance

variable {plain : Bool} {x : ℕ → ResidueField O}
    {σ : ℕ → K} {sel left right : ℕ → ℕ}

def Vanish (fr : Scale O σ d 50 x generators) (plain : Bool) (Z : ResidueField O) :=
  ∀ i < 66, ∃ a b, Follows fr (table plain 0 i) a ∧
    Follows fr (table plain 1 i) b ∧
    ∀ A B, Red O (d*a) A → Red O (d*b) B → A + Z*(B-A) = 0

theorem verify [CharP (ResidueField O) 7] {fr : Scale O σ d 50 x generators}
    (hv : Vanish fr plain Z) (hz : 3+Z-Z^2 = 0)
    (hi : ∀ i : Fin 50, sel i < 66)
    (he : ∀ i : Fin 50, test plain sel left 0 i ∧ test plain sel right 1 i)
    (a b : ℕ → ℕ)
    (ha : ∀ i j : Fin 50,
      (constPart 50 (packed a) (packed b) (packed left) (packed right) i j-identity i j)%7 = 0)
    (hb : ∀ i j : Fin 50,
      linearPart 50 (packed a) (packed b) (packed left) (packed right) i j%7 = 0) :
    ∀ i < 50, x i = 0 := by
  refine injective_pair hz ha hb ?_
  intro i h
  obtain ⟨u,v,hu,hv',hc⟩ := hv _ (hi ⟨i,h⟩)
  have l := (he ⟨i,h⟩).1.1
  have r := (he ⟨i,h⟩).2.1
  have hd := hu.read (f:=table plain 0 ∘ sel) (i:=i) l
  have hf := hv'.read (f:=table plain 1 ∘ sel) (i:=i) r
  have h₀ : ∀ i j : Fin 50, (matrix generators (table plain 0 ∘ sel) i j-
      packed left i j)%7 = 0 := fun i => (he i).1.2
  have h₁ : ∀ i j : Fin 50, (matrix generators (table plain 1 ∘ sel) i j-
      packed right i j)%7 = 0 := fun i => (he i).2.2
  rw [Check.LinearMod.change h₀ h] at hd
  rw [Check.LinearMod.change h₁ h] at hf
  exact hc _ _ hd hf

end Quad

end Single

end J2.ThreeNinetyOne.Eleven
