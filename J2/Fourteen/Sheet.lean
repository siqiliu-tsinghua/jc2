module

public import J2.Fourteen.Powers
public import J2.Fourteen.Band
public import J2.Check.Filtered.Chain

/-! # Reading the five responses from checked finite power tables -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] {f g w U V : R[X]} {i j n : ℕ}

open Check.Filtered

/-- A short table for the root itself, and a longer one for its seventh power. -/
structure Sheet where
  low : Code
  lowSteps : List Code
  high : Code
  highSteps : List Code

namespace Sheet
variable {q : Point R} {p d l h : ℕ} {s : Sheet} {F : Form}

def valid (p d l h : ℕ) (F : Form) (s : Sheet) : Bool :=
  Form.chain p d 5 F l (s.low::s.lowSteps) && Form.chain p d 24 F h (s.high::s.highSteps)

structure Fits (q : Point R) (w : R[X]) (s : Sheet) : Prop where
  low : GD.Agree 6 w (Check.Filtered.row q 5 s.low)
  high : GD.Agree 25 (w^7) (Check.Filtered.row q 24 s.high)

theorem fits [CharP R p] (hp : 0 < p) (hq : p ≤ 64) (hz : q.z^d = 0)
    (hf : Form.run q F = f) (ha : GD.Agree 25 w (f^l)) (hb : GD.Agree 25 (w^7) (f^h))
    (hc : valid p d l h F s = true) : Fits q w s := by
  rw [valid,Bool.and_eq_true] at hc
  have ht := Form.chain_sound hp hq hz hc.1
  have hu := Form.chain_sound hp hq hz hc.2
  rw [hf] at ht hu
  exact ⟨(ha.lower (by decide)).trans ht,hb.trans hu⟩

theorem fits5 [CharP R 5] (hz : q.z^d = 0) (hf : Form.run q F = f) (hs : Stem f g w)
    (hc : valid 5 d 19 8 F s = true) : Fits q w s :=
  fits (by decide) (by decide) hz hf hs.powers5.1 hs.powers5.2 hc

theorem fits25 [CharP R 25] (hz : q.z^d = 0) (hf : Form.run q F = f) (hs : Stem f g w)
    (hc : valid 25 d 94 33 F s = true) : Fits q w s :=
  fits (by decide) (by decide) hz hf hs.powers25.1 hs.powers25.2 hc

def k (s : Sheet) (i : ℕ) : Form := Form.pick i s.low
def c (s : Sheet) (i : ℕ) : Form := Form.pick i s.high

def blend (s : Sheet) (i : ℕ) : ℕ → Form
  | 0 => .num 0
  | j+1 => blend s i j +
    (Form.num (7*i)-Form.num (8*(j+1))-Form.num 19)*s.c (20+j)*s.k (i-(j+1))

def r (s : Sheet) (i : ℕ) := blend s i i

theorem Fits.k (hs : Fits q w s) (hi : i ≤ 5) :
    Form.run q (s.k i) = C (w.coeff i) := by
  rw [Sheet.k,Form.run_pick _ _ hi,hs.low.coeff (i := i) (by omega)]

theorem Fits.c (hs : Fits q w s) (hi : i ≤ 24) :
    Form.run q (s.c i) = C ((w^7).coeff i) := by
  rw [Sheet.c,Form.run_pick _ _ hi,hs.high.coeff (i := i) (by omega)]

theorem Fits.r (hs : Fits q w s) (hi : i ≤ 5) :
    Form.run q (s.r i) = C (response w i) := by
  unfold Sheet.r response
  suffices h : ∀ m ≤ i, Form.run q (s.blend i m) = C
      (∑ j ∈ Finset.range m, (7*i-8*(j+1)-19:R)*(w^7).coeff (20+j)*w.coeff (i-(j+1)))
      from h i le_rfl
  intro m hm
  induction m with
  | zero => simp [blend]
  | succ m ih =>
    rw [blend,Finset.sum_range_succ,Form.run_add,ih (by omega)]
    simp only [Form.run_mul,Form.run_sub,Form.run_num,map_one,
      hs.c (show 20+m ≤ 24 by omega),hs.k (show i-(m+1) ≤ 5 by omega),map_add,map_mul,
      map_sub,map_natCast,map_ofNat,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]

end Sheet

end J2.Fourteen
