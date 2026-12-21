module

public import J2.ThreeNinetyOne.Eleven.ThirteenSyncData
public import J2.ThreeNinetyOne.Eleven.SepticJointRules

/-! # Two extra coefficient equations along the equal-velocity tangent -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic Tangent
namespace Sync

variable {R S : Type*} [NatCast R] [Add R] [Sub R] [Mul R]
    [NatCast S] [Add S] [Sub S] [Mul S]
    {P : R → S → Prop} {r : ℕ → R} {s : ℕ → S}
    {a b d : R} {A B D : S}

theorem compatible (T : Rules P) (hh : Match P 55 r s)
    (hv : P a A) (hz : P b B) (ht : P d D) :
    Match P 63 (adjusted r a b d) (adjusted s A B D) := by
  have h₂ := T.second (n:=55) (by decide) hh (T.num 1) hv hz
  have h₃ := T.third (n:=55) (by decide) hh (T.num 1) hv hz
  intro i hi
  unfold adjusted
  split
  · refine T.sub ?_ (T.mul (T.num _) ht)
    unfold lhs
    dsimp only
    split
    · exact T.mul (T.num _) (h₂ _ (by omega))
    split
    · exact T.mul (T.num _) (h₃ _ (by omega))
    exact T.add (T.mul (T.num _) (T.add (T.mul (T.num _) (h₂ _ (by decide)))
      (T.mul (T.num _) (T.mul (T.num _) (h₂ _ (by decide))))))
      (T.mul (T.num _) (h₃ _ (by decide)))
  split
  · refine T.sub ?_ (T.mul (T.num _) ht)
    unfold colL
    split
    · exact T.extra2 hh _ (by omega)
    split
    · exact T.num 0
    exact T.mul (T.num 72) (T.add (T.extra2 hh 11 (by decide))
      (T.mul (T.num 5) (T.extra2 hh 10 (by decide))))
  refine T.sub ?_ (T.mul (T.num _) ht)
  unfold colR
  split
  · exact T.num 0
  exact T.extra3 hh _ (by omega)

variable {a b d : K}

theorem last (y : Simultaneous h v z c e) (h₁ : h.coeff 1 = 5) :
    row3 h.coeff 1 v z e 9 = 0 ∧
    72*(row2 h.coeff 1 v z c 11+5*row2 h.coeff 1 v z c 10) + row3 h.coeff 1 v z e 10 = 0 := by
  have s₀ := y.six 0 (by decide)
  have s₁ := y.six 1 (by decide)
  norm_num [combine,conv,acc,y.one] at s₀ s₁
  refine ⟨s₀,?_⟩
  rw [s₀,h₁] at s₁
  linear_combination s₁

variable [CharZero K]

theorem eqn (y : Simultaneous h v z c e) (h₁ : h.coeff 1 = 5) (hi : i < 21) :
    lhs h.coeff v z i =
      230134080*(c*colL h.coeff i+e*colR h.coeff i) := by
  have l (j : ℕ) (hj : j < 10) := y.two j hj
  have r (j : ℕ) (hj : j < 10) : row3 h.coeff 1 v z e j = 0 := by
    by_cases h₉ : j = 9
    · subst j; exact (last y h₁).1
    exact y.three _ (by omega)
  unfold lhs colL colR
  dsimp only
  split
  next hi' =>
    have he := l i hi'
    unfold row2 at he
    norm_num
    linear_combination 230134080*he
  split
  · have he := r (i-10) (by omega)
    unfold row3 at he
    norm_num
    linear_combination 230134080*he
  have he := (last y h₁).2
  unfold row2 row3 at he
  rw [show i-10 = 10 by omega]
  norm_num
  linear_combination 230134080*he

theorem linearized (y : Simultaneous h v z c e) (h₁ : h.coeff 1 = 5) (t : K) (hi : i < 21) :
    adjusted h.coeff v z t i =
      230134080*(c*adjusted h.coeff v z t (21+i)+e*adjusted h.coeff v z t (42+i)+
        (c-3)*t*leadL i+(e-2)*t*leadR i) := by
  simp only [adjusted,ite_eq_left hi,ite_eq_right (by omega : ¬21+i < 21),
    ite_eq_left (by omega : 21+i < 42),ite_eq_right (by omega : ¬42+i < 21),
    ite_eq_right (by omega : ¬42+i < 42),Nat.add_sub_cancel_left,eqn y h₁ hi]
  push_cast
  ring

end Sync

end Thirteen

end J2.ThreeNinetyOne.Eleven
