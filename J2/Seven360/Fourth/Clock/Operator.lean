module

public import J2.Seven360.Fourth.Clock.Span

/-! # Bilinear coefficients in powers of the two-point polynomial -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial
open scoped Classical

namespace Fourth
namespace Clock

open Check Check.Packed

variable {K : Type*} [Field K] {t u v : K} {n w : ℕ}


open TwoTwentyEight

def operator (k : ℤ) (P Q : K[X]) :=
  C (k:K)*derivative (span K)*P*Q-span K*(derivative P*Q+4*P*derivative Q)

theorem op_left (k : ℤ) (M N G : K[X]) :
    operator k (M+span K*N) G = operator k M G+span K*operator (k-1) N G := by
  simp only [operator,derivative_add,derivative_mul,Int.cast_sub,Int.cast_one,map_sub,map_one]
  ring

theorem op_right (k : ℤ) (M N G : K[X]) :
    operator k M (N+span K*G) = operator k M N+span K*operator (k-4) M G := by
  simp only [operator,derivative_add,derivative_mul,Int.cast_sub,Int.cast_ofNat,map_sub,map_ofNat]
  ring

abbrev Vector := ℤ × ℤ × ℤ × ℤ

def weights (k : ℤ) (high right : Bool) : Vector :=
  if high then
    if right then (-k,1-k,4-k,3*k-5) else (5-3*k,k-4,k-1,k)
  else if right then (0,0,0,k) else (-k,0,0,0)

def form (p : Vector) (a b : K × K) : K :=
  (p.1:K)*a.1*b.1+p.2.1*a.1*b.2+p.2.2.1*a.2*b.1+p.2.2.2*a.2*b.2

def layer (k : ℤ) (high : Bool) (a b : K × K) : K × K :=
  (form (weights k high false) a b,form (weights k high true) a b)

theorem op_layer (k : ℤ) (a b : K × K) :
    operator k (ends a) (ends b) =
      ends (layer k false a b)+span K*ends (layer k true a b) := by
  simp [operator,ends,span,derivative_mul,layer,form,weights,map_ofNat]
  ring

abbrev Address := Bool × ℕ × ℕ

def entries : ℕ → List Address
  | 0 => [(false,0,0)]
  | 1 => [(true,0,0),(false,0,1),(false,1,0)]
  | 2 => [(true,0,1),(false,0,2),(true,1,0),(false,1,1),(false,2,0)]
  | 3 => [(true,0,2),(false,0,3),(true,1,1),(false,1,2),(true,2,0),(false,2,1),(false,3,0)]
  | 4 => [(true,0,3),(true,1,2),(false,1,3),(true,2,1),(false,2,2),(true,3,0),(false,3,1)]
  | 5 => [(true,1,3),(true,2,2),(false,2,3),(true,3,1),(false,3,2)]
  | 6 => [(true,2,3),(true,3,2),(false,3,3)]
  | 7 => [(true,3,3)]
  | _ => []

def factor (p : Address) : ℤ := 17-p.2.1-4*p.2.2

def combine (m g : Layers K) (n : ℕ) : K × K :=
  ((entries n).map fun p => layer (factor p) p.1 (m p.2.1) (g p.2.2)).sum

theorem ends_add (a b : K × K) : ends (a+b) = ends a+ends b := by
  simp [ends]; ring


theorem expansion (m g : Layers K) :
    operator 17 (expression m) (expression g) =
      ends (combine m g 0)+span K*(
      ends (combine m g 1)+span K*(
      ends (combine m g 2)+span K*(
      ends (combine m g 3)+span K*(
      ends (combine m g 4)+span K*(
      ends (combine m g 5)+span K*(
      ends (combine m g 6)+span K*(
      ends (combine m g 7)))))))) := by
  simp only [expression,op_left,op_right,op_layer,combine,entries,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero,factor,ends_add]
  norm_num
  ring

theorem equations {m g : Layers K}
    (he : operator 17 (expression m) (expression g) = -17) :
    combine m g 0+((17,17) : K × K) = 0 ∧ ∀ n : ℕ, 1 ≤ n → n ≤ 6 → combine m g n = 0 := by
  rw [expansion,← add_eq_zero_iff_eq_neg,add_right_comm,← show ends ((17,17):K × K) = 17 by
    simp [ends,map_ofNat],← ends_add] at he
  obtain ⟨h₀,he⟩ := ends_mul _ he
  obtain ⟨h₁,he⟩ := ends_mul _ he
  obtain ⟨h₂,he⟩ := ends_mul _ he
  obtain ⟨h₃,he⟩ := ends_mul _ he
  obtain ⟨h₄,he⟩ := ends_mul _ he
  obtain ⟨h₅,he⟩ := ends_mul _ he
  obtain ⟨h₆,_⟩ := ends_mul _ he
  refine ⟨h₀,fun n h k => ?_⟩
  interval_cases n <;> assumption

end Clock

end Fourth

end J2.Seven360
