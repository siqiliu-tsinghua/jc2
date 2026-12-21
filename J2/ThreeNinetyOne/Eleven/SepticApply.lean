module

public import J2.ThreeNinetyOne.Eleven.SepticEntries
public import J2.ThreeNinetyOne.Eleven.SepticSlice
public import J2.ThreeNinetyOne.Eleven.SepticFourthOrder

/-! # Reduction of the scaled data for arbitrary choices of denominators -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent
namespace Slice

variable {x : ℕ → ResidueField O} {C E W : ResidueField O} {s t : K}

structure Setup (O : ValuationSubring K) (h : K[X]) (p q v z c e d : K)
    (x : ℕ → ResidueField O) : Prop where
  sys : Simultaneous h v z c e
  root : Match (Red O) 6 h.coeff (Joint.delta (ResidueField O))
  hp : Red O p 0
  hq : Red O q 0
  hv : Red O v 0
  hz : Red O z 0
  nonzero : ∃ i < 14, x i ≠ 0
  proj : ∀ i < 66, Red O (d*vector h p q v z i) (obsAt x i)

namespace Setup
variable (y : Setup O h p q v z c e d x)

include y

theorem power : Red O (d*p^14) (5*x 12) := by
  rw [← value62]
  exact y.proj 62 (by decide)

theorem mixed : Red O (d*(q*p^7)) (3*x 12+5*x 13) := by
  rw [← value63]
  exact y.proj 63 (by decide)

theorem seven : Red O (d*7) (x 12) := by
  rw [← value64 (x:=x)]
  exact y.proj 64 (by decide)

theorem square : Red O (d*q^2) (x 13) := by
  rw [← value65 (x:=x)]
  exact y.proj 65 (by decide)

variable [CharP (ResidueField O) 7]

theorem active : Active x := by
  by_contra! hn
  unfold Active at hn
  push Not at hn
  have h₀ := hn 12 (by decide)
  have hr := (y.mixed.pow 2).eq (y.power.mul y.square) (by ring)
  simp [h₀] at hr
  have h₅ : (5:ResidueField O) ≠ 0 := by
    intro he
    have h₇ : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
    exact one_ne_zero (α:=ResidueField O) (by linear_combination 3*he-2*h₇)
  obtain ⟨i,hi,hu⟩ := y.nonzero
  by_cases hl : i < 13
  · exact hu (hn i hl)
  have : i = 13 := by omega
  subst i
  exact hu (hr.resolve_left h₅)

variable [CharZero K]

theorem first (ha : Red O a A) (hc : Red O (a*c) C) :
    (∀ i < 3, Red O (d*a*Joint.lead2 p v z i) (-left x A C i)) ∧
    ∀ i < 16, Red O (d*a*row2 h.coeff 1 v z c i) (Joint.strip (left x A C) i) := by
  apply Joint.project2 (R:=fun i => obsAt x (31+i)) (S:=obsAt x) y.sys y.hq ha hc
  · intro i hi
    have ht := y.proj (31+i) (by omega)
    simp only [vector,show ¬31+i < 31 by omega,show 31+i < 62 by omega,
      Nat.add_sub_cancel_left,lows,hi,↓reduceIte] at ht
    exact ht
  intro i hi
  simpa only [vector,show i < 31 by omega,heights,hi,↓reduceIte] using y.proj i (by omega)

theorem second (hb : Red O b B) (he : Red O (b*e) E) :
    (∀ i < 3, Red O (d*b*Joint.lead3 p v z i) (-right x B E i)) ∧
    ∀ i < 15, Red O (d*b*row3 h.coeff 1 v z e i) (Joint.strip (right x B E) i) := by
  apply Joint.project3 (R:=fun i => obsAt x (47+i)) (S:=fun i => obsAt x (16+i))
    y.sys y.hq hb he
  · intro i hi
    have ht := y.proj (47+i) (by omega)
    simp only [vector,show ¬47+i < 31 by omega,show 47+i < 62 by omega,
      show 47+i-31 = 16+i by omega,lows,show ¬16+i < 16 by omega,Nat.add_sub_cancel_left,
      ↓reduceIte] at ht
    exact ht
  intro i hi
  simpa only [vector,show 16+i < 31 by omega,heights,show ¬16+i < 16 by omega,
    Nat.add_sub_cancel_left,↓reduceIte] using y.proj (16+i) (by omega)

theorem relations (ha : Red O a A) (hc : Red O (a*c) C) (hb : Red O b B) (he : Red O (b*e) E)
    (hs : Red O s U) (ht : Red O t W) (hst : s*a = t*b) :
    Relations x A C B E U W := by
  have h₂ := (y.first ha hc).2
  have h₃ := (y.second hb he).2
  refine ⟨fun i hi => (h₂ i (by omega)).of_eq_zero ?_,
    fun i hi => (h₃ i (by omega)).of_eq_zero ?_,fun i hi => ?_⟩
  · rw [y.sys.two i hi,mul_zero]
  · rw [y.sys.three i hi,mul_zero]
  exact Joint.joint y.sys y.root y.hv h₂ h₃ hs ht
    (by rw [mul_left_comm s,mul_left_comm t,hst]) hi

theorem extra (hc : Red O c C) (he : Red O e E) :
    Extra x 1 C 1 E := by
  have h₂ := (y.first (Red.one O) (by rwa [one_mul] : Red O (1*c) C)).1
  have h₃ := (y.second (Red.one O) (by rwa [one_mul] : Red O (1*e) E)).1
  simp only [mul_one] at h₂ h₃
  obtain ⟨h₁,h₄,h₅⟩ := Joint.fourth_order y.hp y.hv y.hz y.seven
    (h₂ 0 (by decide)) (h₂ 1 (by decide)) (h₃ 0 (by decide))
  exact ⟨neg_eq_zero.mp ((h₂ 2 (by decide)).unique h₁),
    neg_eq_zero.mp ((h₃ 1 (by decide)).unique h₄),
    neg_eq_zero.mp ((h₃ 2 (by decide)).unique h₅)⟩

end Setup

end Slice

end Septic

end J2.ThreeNinetyOne.Eleven
