module

public import J2.ThreeNinetyOne.Eleven.ThirteenChordData
public import J2.ThreeNinetyOne.Eleven.ThirteenSyncSplit

/-! # Removing the quadratic term from both higher responses -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent
namespace Chord

variable {R S : Type*} [NatCast R] [Add R] [Sub R] [Mul R]
    [NatCast S] [Add S] [Sub S] [Mul S]
    {P : R → S → Prop} {r : ℕ → R} {s : ℕ → S}
    {x y a b d : R} {X Y A B D : S}

theorem compatible (T : Rules P) (six : Bool) (hh : Match P 55 r s)
    (hw : P x X) (hz : P y Y) (hq : P d D) (ha : P a A) (hb : P b B) :
    Match P 19 (lower six r x y d) (lower six s X Y D) ∧
    Match P 19 (high six r x y d a b) (high six s X Y D A B) := by
  have h₁ : P (theta six d) (theta six D) := by
    cases six <;> simp only [theta,↓reduceIte,Bool.false_eq_true] <;>
      repeat' first | exact hq | apply T.add | apply T.mul | apply T.num
  have h₂ (i : ℕ) : P (lead six d i) (lead six D i) :=
    T.add (T.num _) (T.mul hq (T.num _))
  have hl : Match P 19 (Sync.lhs r (((1:ℕ):R)+x) y) (Sync.lhs s (((1:ℕ):S)+X) Y) := by
    intro i hi
    unfold Sync.lhs
    dsimp only
    simp only [ite_eq_left (by omega : i < 20)]
    split
    · exact T.mul (T.num _) (T.second (by decide) hh (T.num 1) (T.add (T.num 1) hw) hz _ (by omega))
    exact T.mul (T.num _) (T.third (by decide) hh (T.num 1) (T.add (T.num 1) hw) hz _ (by omega))
  refine ⟨fun i hi => T.sub (hl i hi) (T.mul (T.mul hw hw) (h₂ i)),?_⟩
  intro i hi
  unfold high
  split
  next h =>
    simp only [Sync.colL,ite_eq_left h]
    exact T.sub (T.mul (T.num _) (T.extra2 hh i (by omega))) (T.mul ha (h₂ _))
  next h =>
    simp only [Sync.colR,ite_eq_right h]
    exact T.sub (T.sub (T.mul (T.num _) (T.extra3 hh (i-10) (by omega)))
      (T.mul h₁ (hl _ hi))) (T.mul hb (h₂ _))

variable {w t : K} {six : Bool}

def offset (six : Bool) (q c e : K) (i : ℕ) :=
  if i < 10 then c⁻¹ else e⁻¹-theta six q

theorem factor [CharZero K] (y : Sync.Base O h w z c e q t)
    (hc : c ≠ 0) (he : e ≠ 0) (hi : i < 19) :
    high six h.coeff w z q (c⁻¹*w^2) ((e⁻¹-theta six q)*w^2) i =
      offset six q c e i * lower six h.coeff w z q i := by
  rw [high,lower,offset,Nat.cast_one,Sync.eqn y.sys y.first (by omega : i < 21)]
  norm_num
  split
  next h₁ =>
    rw [Sync.colR,ite_eq_left h₁]
    field_simp
    ring
  next h₁ =>
    rw [Sync.colL,ite_eq_right h₁,ite_eq_left (by omega : i < 20)]
    field_simp
    ring

theorem close [CharP (ResidueField O) 7] (hq : Red O q 0) (hc : c ∉ O)
    (he : Red O e (if six then 6 else 3)) (i : ℕ) : Red O (offset six q c e i) 0 := by
  unfold offset
  split
  · exact Red.reciprocal hc
  have ht : Red O (theta six q) (theta six (0:ResidueField O)) := by
    have T := residue_rules O
    cases six <;> simp only [theta,↓reduceIte,Bool.false_eq_true] <;>
      repeat' first | exact hq | apply T.add | apply T.mul | apply T.num
  have hn : (if six then 6 else 3 : ResidueField O) ≠ 0 := by
    cases six
    · exact char_ne 3 (by decide)
    exact char_ne 6 (by decide)
  have hi : (if six then 6 else 3 : ResidueField O)⁻¹ = theta six (0:ResidueField O) := by
    apply inv_eq_of_mul_eq_one_right
    have h₇ : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
    cases six <;> norm_num [theta]
    · linear_combination 2*h₇
    linear_combination 5*h₇
  simpa only [hi,sub_self] using (he.inv hn).sub ht

end Chord

end Thirteen

end J2.ThreeNinetyOne.Eleven
