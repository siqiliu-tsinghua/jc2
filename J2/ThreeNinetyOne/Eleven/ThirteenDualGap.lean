module

public import J2.ThreeNinetyOne.Eleven.ThirteenDualJac

/-! # The linear terms of the root and mean comparisons -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Seven Check.Packed Check.LinearMod
namespace Dual

variable {ξ : Point K}

variable {r s : ℕ → K} {x : ℕ → ResidueField O}

def gapIndex (r s : ℕ → K) (i : ℕ) :=
  if i = 0 then r 6-s 6 else r (7+i)-s (7+i)

structure Scaled (O : ValuationSubring K) (d : K) (r s : ℕ → K)
    (x : ℕ → ResidueField O) : Prop where
  actual : Match (Red O) 49 r (shape (ResidueField O))
  approx : Match (Red O) 49 s (shape (ResidueField O))
  fixed : ∀ i, i ≤ 5 ∨ i = 7 → Red O (d*(r i-s i)) 0
  delta : ∀ i < 42, Red O (d*gapIndex r s i) (x i)

variable (sc : Scaled O d r s x)
include sc

theorem Scaled.pair : Match (Delta O d 42 x) 49 seed (fun i => (r i,s i)) := by
  intro i hi
  refine ⟨sc.actual i hi,sc.approx i hi,?_⟩
  change ∃ A, Packs 42 x (seed i).lin A ∧ Red O (d*(r i-s i)) A
  simp only [seed]
  split
  next h =>
    subst i
    exact ⟨_,Packs.axis _ (by decide : 0 < 42),sc.delta 0 (by decide)⟩
  split
  next h =>
    refine ⟨_,Packs.axis _ (show i-7 < 42 by omega),?_⟩
    simpa only [gapIndex,ite_eq_right (show i-7 ≠ 0 by omega),show 7+(i-7)=i by omega] using
      sc.delta (i-7) (by omega)
  exact ⟨_,Packs.zero _ _,sc.fixed i (by omega)⟩

theorem Scaled.low (hp : Red O p 0) : Match (Close O (d*p)) 49 r s := by
  intro i hi
  obtain ⟨_,_,_,_,hr⟩ := sc.pair i hi
  refine ⟨_,_,sc.actual _ hi,sc.approx _ hi,?_⟩
  convert hr.mul hp using 1
  · dsimp
    ring
  rw [mul_zero]

variable [CharP (ResidueField O) 7]

theorem Scaled.mean (hp : Red O p 0) (hv : Red O v 1) (hu : Red O u 1) (hz : Red O z 0)
    (hz' : Red O (d*p*z) 0) (hd : Red O (d*p*(v-u)) A)
    (he : Red O (d*p*(meanSlot r 1 v z-meanSlot s 1 u 0)) 0) : A = 0 := by
  let y : ℕ → ResidueField O := fun _ => A
  have hr : Match (Delta O (d*p) 1 y) 49 flat (fun i => (r i,s i)) :=
    fun i hi => ⟨sc.actual i hi,sc.approx i hi,_,Packs.zero _ _,(sc.low hp i hi).red⟩
  have h₁ : Delta O (d*p) 1 y speedStep (v,u) := by
    exact ⟨by simpa [speedStep] using hv,by simpa [speedStep] using hu,
      _,Packs.axis y (by decide : 0 < 1),hd⟩
  have h₀ : Delta O (d*p) 1 y ((0:ℕ):Step) (z,0) := by
    change Red O z ((0:ℤ):ResidueField O) ∧ Red O (0:K) ((0:ℤ):ResidueField O) ∧
      ∃ B, Packs 1 y (lit 0) B ∧ Red O (d*p*(z-0)) B
    rw [Int.cast_zero,sub_zero]
    exact ⟨hz,Red.zero O,_,Packs.zero _ _,hz'⟩
  have T := delta_rules (d*p) 1 y
  obtain ⟨_,_,b,hb,ht⟩ := T.mean hr (T.num 1) h₁ h₀
  have hfst := (projection (K:=K) Prod.fst (.inl rfl)).mean (r:=fun i => (r i,s i))
    (s:=r) (fun _ _ => rfl) (a:=((1:ℕ):K × K)) (b:=(v,u)) (c:=(z,0))
    (A:=1) (B:=v) (C:=z) (by simp) rfl rfl
  have hsnd := (projection (K:=K) Prod.snd (.inr rfl)).mean (r:=fun i => (r i,s i))
    (s:=s) (fun _ _ => rfl) (a:=((1:ℕ):K × K)) (b:=(v,u)) (c:=(z,0))
    (A:=1) (B:=u) (C:=0) (by simp) rfl rfl
  rw [hfst,hsnd] at ht
  have ht' := Septic.Cut.read (r:=fun _ => 1) (i:=0) degree_one hb
  simpa [action,packed,y,ht.unique he] using ht'

def core (r : ℕ → K) (i : ℕ) := main r 1 0 0 0 i

theorem Scaled.high (hi : i < 42) :
    Red O (d*(core r i-core s i)) (action 42 (packed jac) x i) := by
  have T := delta_rules d 42 x
  obtain ⟨_,_,b,hb,ht⟩ := (twice T).pivots sc.pair (T.num 1) (T.num 0) (T.num 0) (T.num 0) hi
  have hfst := (twice (projection (K:=K) Prod.fst (.inl rfl))).pivots
    (r:=fun i => (r i,s i)) (s:=r) (fun _ _ => rfl)
    (v:=((1:ℕ):K × K)) (z:=((0:ℕ):K × K)) (a:=((0:ℕ):K × K)) (b:=((0:ℕ):K × K))
    (V:=1) (Z:=0) (A:=0) (B:=0) (by simp) (by simp) (by simp) (by simp) hi
  have hsnd := (twice (projection (K:=K) Prod.snd (.inr rfl))).pivots
    (r:=fun i => (r i,s i)) (s:=s) (fun _ _ => rfl)
    (v:=((1:ℕ):K × K)) (z:=((0:ℕ):K × K)) (a:=((0:ℕ):K × K)) (b:=((0:ℕ):K × K))
    (V:=1) (Z:=0) (A:=0) (B:=0) (by simp) (by simp) (by simp) (by simp) hi
  rw [hfst,hsnd] at ht
  rw [Septic.Cut.read (aligned ⟨i,hi⟩) hb]
  exact ht

end Dual

end Thirteen

end J2.ThreeNinetyOne.Eleven
