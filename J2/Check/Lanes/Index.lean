module

public import J2.Check.Lanes.Mask

/-! # Two exponents encoded by a single carry-free index -/

@[expose] public section
noncomputable section
namespace J2.Check.Lanes
open Polynomial Packed

variable {K : Type*} [Field K] {x y u v : K} {d e i j n p : ℕ} {f g : Polynomial ℕ}

theorem zero_map [CharP K p] (h : f.eval 1 < base) (hd : divisible p n (f.eval base) = true) :
    f.map (Nat.castRingHom K) = 0 := by
  induction n generalizing f with
  | zero =>
    rw [divisible,beq_iff_eq] at hd
    rw [base_zero f hd,Polynomial.map_zero]
  | succ n ih =>
    rw [divisible,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,beq_iff_eq] at hd
    rcases hd with hd|⟨hr,hd⟩
    · rw [base_zero f hd,Polynomial.map_zero]
    obtain ⟨i,g,rfl⟩ := Packed.split f
    rw [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,one_mul] at h
    have hi : i < base := by omega
    rw [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hi] at hr
    rw [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt hi,zero_add] at hd
    have hv : (i:K) = 0 := (CharP.cast_eq_zero_iff K p _).mpr (Nat.dvd_of_mod_eq_zero hr)
    rw [Polynomial.map_add,Polynomial.map_mul,map_C,ih (by omega) hd,mul_zero,add_zero]
    exact (congrArg C hv).trans (map_zero C)

def width : ℕ := 40

def atIndex (x y : K) (i : ℕ) := x^(i%width)*y^(i/width)

theorem atIndex_add (hi : i%width ≤ d) (hj : j%width ≤ e) (he : d+e < width) :
    (i+j)%width ≤ d+e ∧ atIndex x y (i+j) = atIndex x y i*atIndex x y j := by
  have h : i%width+j%width < width := by omega
  have h₁ : (i+j)%width = i%width+j%width :=
    (Nat.add_mod _ _ _).trans (Nat.mod_eq_of_lt h)
  have h₂ : (i+j)/width = i/width+j/width := by
    have hh : i+j = (i%width+j%width)+width*(i/width+j/width) := by
      rw [mul_add,add_add_add_comm,Nat.mod_add_div,Nat.mod_add_div]
    rw [hh,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt h,zero_add]
  refine ⟨by omega,?_⟩
  rw [atIndex,atIndex,atIndex,h₁,h₂,pow_add,pow_add]
  ring

inductive Represents (x y : K) (d : ℕ) : Polynomial ℕ → K → Prop
  | atom (i a : ℕ) (h : i%width ≤ d) :
      Represents x y d (monomial i a) (a*atIndex x y i)
  | plus {f g : Polynomial ℕ} {u v : K} : Represents x y d f u → Represents x y d g v →
      Represents x y d (f+g) (u+v)

namespace Represents

theorem mono (h : Represents x y d f u) (he : d ≤ e) : Represents x y e f u := by
  induction h with
  | atom i a hi => exact .atom _ _ (hi.trans he)
  | plus _ _ h₁ h₂ => exact .plus h₁ h₂

theorem left (h : Represents x y e g v) (hi : i%width ≤ d) (he : d+e < width) (a : ℕ) :
    Represents x y (d+e) (monomial i a*g) (a*atIndex x y i*v) := by
  induction h with
  | atom j b hj =>
    obtain ⟨h₁,h₂⟩ := atIndex_add (x := x) (y := y) hi hj he
    rw [monomial_mul_monomial,mul_mul_mul_comm,← h₂,← Nat.cast_mul]
    exact .atom _ _ h₁
  | plus _ _ h₁ h₂ =>
    rw [mul_add,mul_add]
    exact .plus h₁ h₂

theorem mul (h : Represents x y d f u) (hg : Represents x y e g v) (he : d+e < width) :
    Represents x y (d+e) (f*g) (u*v) := by
  induction h with
  | atom i a hi => exact hg.left hi he a
  | plus _ _ h₁ h₂ =>
    rw [add_mul,add_mul]
    exact .plus h₁ h₂

theorem value_eq (h : Represents x y d f u) :
    (f.map (Nat.castRingHom K)).sum (fun i a => a*atIndex x y i) = u := by
  induction h with
  | atom i a hi =>
    rw [map_monomial,sum_monomial_index _ _ (by simp)]
    rfl
  | plus _ _ h₁ h₂ =>
    rw [Polynomial.map_add,sum_add_index _ _ _ (by simp) (by intros; rw [add_mul]),h₁,h₂]

end Represents

end J2.Check.Lanes
