module

public import J2.ThreeNinetyOne.Eleven.ThirteenSevenQuiet

/-! # Projected high columns and six samples of the cubic response -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Single Tangent Check.Packed
namespace Seven

structure Form where
  plan : Plan
  w : ℕ
  far : Terms
  lead : ℕ → ℕ
  near : ℕ → Terms

def node : ℕ → ℕ × ℕ × ℕ
  | 0 => (1,0,0)
  | 1 => (0,1,0)
  | 2 => (1,1,0)
  | 3 => (1,2,0)
  | 4 => (1,0,1)
  | _ => (0,1,1)

def col (R : Type*) [NatCast R] [Add R] [Sub R] [Mul R] (h : ℕ → R) (i : ℕ) :=
  if i < 9 then high3 h i else high2 h 7 + ((2:ℕ):R)*high2 h 0

def sample (R : Type*) [NatCast R] [Add R] [Sub R] [Mul R] (h : ℕ → R)
    (u v z : R) (i : ℕ) :=
  if i < 9 then low3 h u v z (3+i) else ((0:ℕ):R)

def linear (i : ℕ) : Terms := [((1,0,0,0,0,0,0),i)]

def Form.high (l : Form) :=
  0 < l.w ∧ l.w ≤ 6 ∧ (∀ j ∈ l.plan, j.1 ≤ 9) ∧
    Reports (l.w+6) (combine (col _ compact) l.plan) l.far

def Form.low (l : Form) (i : ℕ) :=
  let w := node i
  Reports l.w (combine (sample _ compact (↑w.1) (↑w.2.1) (↑w.2.2)) l.plan -
    input (linear (l.lead i)) (lit 0)) (l.near i)

instance (l : Form) : Decidable l.high := by unfold Form.high; infer_instance

instance (l : Form) (i : ℕ) : Decidable (l.low i) := by unfold Form.low; infer_instance

structure Form.Verified (l : Form) : Prop where
  up : l.high
  down : ∀ j : Fin 6, l.low j

def Form.topValue (l : Form) (h : K[X]) :=
  expression (point h) (col K h.coeff) l.plan

def Form.botValue (l : Form) (h : K[X]) (u v z : K) :=
  expression (point h) (sample K h.coeff u v z) l.plan

variable {δ : K} {x : ℕ → ResidueField O} [CharP (ResidueField O) 7] [CharZero K]
    (y : Window O h p q d z a b A B D Z)
    (hs : Scaled O h (point h) a⁻¹ b⁻¹ δ x) {l' : Form}

include y hs

theorem read_high (hl : l'.Verified) :
    Red O (δ^(l'.w+6)*l'.topValue h) (coeffs (tuple x) l'.far) := by
  have hi : l'.w+6 < 21 := by have hw := hl.up.2.1; omega
  let fr := hs.inner hi
  have hh := compact_root y hs hi fr
  refine reported (fr:=fr) hs.control (express ?_) hl.up.2.2.2
  intro j _
  simp only [col]
  split
  · exact (rules fr).far3 hh _ (by assumption)
  exact ((rules fr).far2 hh 7 (by decide)).add
    ((num fr 2).mul ((rules fr).far2 hh 0 (by decide)))

theorem read_low (hl : l'.Verified) (hi : i < 6) :
    let w := node i
    Red O (δ^l'.w*(l'.botValue h w.1 w.2.1 w.2.2 - (l'.lead i:K)*(point h).s))
        (coeffs (tuple x) (l'.near i)) := by
  have hd : l'.w < 21 := by have hw := hl.up.2.1; omega
  let fr := hs.inner hd
  have hh := compact_root y hs hd fr
  let w := node i
  have he : Tracks fr (input (linear (l'.lead i)) (lit 0)) ((l'.lead i:K)*(point h).s) := by
    apply fixed
    simp [linear,coeffs,Point.value]
  refine reported (fr:=fr) hs.control ((express ?_).sub he) (hl.down ⟨i,hi⟩)
  intro j _
  simp only [sample]
  split
  · exact (rules fr).third (by decide) hh (num fr _) (num fr _) (num fr _) _ (by omega)
  simpa only [Nat.cast_zero] using num fr 0

end Seven

end Thirteen

end J2.ThreeNinetyOne.Eleven
