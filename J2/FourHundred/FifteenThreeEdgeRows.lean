module

public import J2.FourHundred.FifteenThreeEdge

/-! # Fifteen scalar equations at gaps 0, 1, 2, 4 and 7 -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

theorem System.row_4_10 (h : System P Q J) :
    9*entry Q 4 5-15*entry P 4 1 = 0 := by
  have hs : Spot 4 10 {(0,6),(4,1)} := by
    intro u v
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    omega
  have he := h.rhs.missing (i:=4) (j:=10) (by decide) (by decide)
  rw [h.read hs] at he
  norm_num [bracketTerm,h.first_top,h.second_top] at he
  linear_combination he

theorem System.row_8_5 (h : System P Q J) :
    18*entry Q 8 0-6*entry P 4 1*entry Q 4 5 = 0 := by
  have hs : Spot 8 5 {(0,6),(4,1)} := by
    intro u v
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    omega
  have he := h.rhs.missing (i:=8) (j:=5) (by decide) (by decide)
  rw [h.read hs] at he
  norm_num [bracketTerm,h.first_top,h.second_top] at he
  linear_combination he

theorem System.row_12_0 (h : System P Q J) :
    3*entry P 4 1*entry Q 8 0 ≠ 0 := by
  have hs : Spot 12 0 {(4,1)} := by
    intro u v
    simp only [Finset.mem_singleton,Prod.mk.injEq]
    omega
  have he := h.rhs.extreme
  rw [h.read hs] at he
  norm_num [bracketTerm,h.first_top,h.second_top] at he
  simpa using he

theorem System.row_3_11 (h : System P Q J) :
    6*entry Q 3 6-10*entry P 3 2 = 0 := by
  have hs : Spot 3 11 {(0,6),(3,2)} := by
    intro u v
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    by_cases hu : u ≤ 3
    · interval_cases u <;> omega
    · omega
  have he := h.rhs.missing (i:=3) (j:=11) (by decide) (by decide)
  rw [h.read hs] at he
  norm_num [bracketTerm,h.first_top,h.second_top] at he
  linear_combination he

theorem System.row_7_6 (h : System P Q J) :
    15*entry Q 7 1-2*entry P 3 2*entry Q 4 5-8*entry P 4 1*entry Q 3 6 = 0 := by
  have hs : Spot 7 6 {(0,6),(3,2),(4,1)} := by
    intro u v
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    by_cases hu : u ≤ 7
    · interval_cases u <;> omega
    · omega
  have he := h.rhs.missing (i:=7) (j:=6) (by decide) (by decide)
  rw [h.read hs] at he
  norm_num [bracketTerm,h.first_top,h.second_top] at he
  linear_combination he

theorem System.row_11_1 (h : System P Q J) :
    6*entry P 3 2*entry Q 8 0+entry P 4 1*entry Q 7 1 = 0 := by
  have hs : Spot 11 1 {(3,2),(4,1)} := by
    intro u v
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    omega
  have he := h.rhs.missing (i:=11) (j:=1) (by decide) (by decide)
  rw [h.read hs] at he
  norm_num [bracketTerm,h.first_top,h.second_top] at he
  linear_combination he

theorem System.row_2_12 (h : System P Q J) :
    3*entry Q 2 7-5*entry P 2 3 = 0 := by
  have hs : Spot 2 12 {(0,6),(2,3)} := by
    intro u v
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    omega
  have he := h.rhs.missing (i:=2) (j:=12) (by decide) (by decide)
  rw [h.read hs] at he
  norm_num [bracketTerm,h.first_top,h.second_top] at he
  linear_combination he

theorem System.row_6_7 (h : System P Q J) :
    12*entry Q 6 2+2*entry P 2 3*entry Q 4 5-4*entry P 3 2*entry Q 3 6-10*entry P 4 1*entry Q 2 7 = 0 := by
  have hs : Spot 6 7 {(0,6),(2,3),(3,2),(4,1)} := by
    intro u v
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    omega
  have he := h.rhs.missing (i:=6) (j:=7) (by decide) (by decide)
  rw [h.read hs] at he
  norm_num [bracketTerm,h.first_top,h.second_top] at he
  linear_combination he

theorem System.row_10_2 (h : System P Q J) :
    9*entry P 2 3*entry Q 8 0+4*entry P 3 2*entry Q 7 1-entry P 4 1*entry Q 6 2 = 0 := by
  have hs : Spot 10 2 {(2,3),(3,2),(4,1)} := by
    intro u v
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    omega
  have he := h.rhs.missing (i:=10) (j:=2) (by decide) (by decide)
  rw [h.read hs] at he
  norm_num [bracketTerm,h.first_top,h.second_top] at he
  linear_combination he

theorem System.row_0_14 (h : System P Q J) :
    -3*entry Q 0 9 = 0 := by
  have hs : Spot 0 14 {(0,6)} := by
    intro u v
    simp only [Finset.mem_singleton,Prod.mk.injEq]
    omega
  have he := h.rhs.missing (i:=0) (j:=14) (by decide) (by decide)
  rw [h.read hs] at he
  norm_num [bracketTerm,h.first_top,h.second_top] at he
  simpa using he

theorem System.row_4_9 (h : System P Q J) :
    6*entry Q 4 4+4*entry P 1 4*entry Q 3 6-2*entry P 2 3*entry Q 2 7-8*entry P 3 2*entry Q 1 8-10*entry P 4 0-14*entry P 4 1*entry Q 0 9 = 0 := by
  have hs : Spot 4 9 {(0,6),(1,4),(2,3),(3,2),(4,0),(4,1)} := by
    intro u v
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    omega
  have he := h.rhs.missing (i:=4) (j:=9) (by decide) (by decide)
  rw [h.read hs] at he
  norm_num [bracketTerm,h.first_top,h.second_top] at he
  linear_combination he

theorem System.row_8_4 (h : System P Q J) :
    10*entry P 1 4*entry Q 7 1+5*entry P 2 3*entry Q 6 2-5*entry P 4 0*entry Q 4 5-5*entry P 4 1*entry Q 4 4 = 0 := by
  have hs : Spot 8 4 {(1,4),(2,3),(3,2),(4,0),(4,1)} := by
    intro u v
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    omega
  have he := h.rhs.missing (i:=8) (j:=4) (by decide) (by decide)
  rw [h.read hs] at he
  norm_num [bracketTerm,h.first_top,h.second_top] at he
  linear_combination he

theorem System.row_1_12 (h : System P Q J) :
    -3*entry Q 1 7+5*entry P 1 3-2*entry P 1 4*entry Q 0 9 = 0 := by
  have hs : Spot 1 12 {(0,6),(1,3),(1,4)} := by
    intro u v
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    omega
  have he := h.rhs.missing (i:=1) (j:=12) (by decide) (by decide)
  rw [h.read hs] at he
  norm_num [bracketTerm,h.first_top,h.second_top] at he
  linear_combination he

theorem System.row_5_7 (h : System P Q J) :
    6*entry Q 5 2+7*entry P 1 3*entry Q 4 5+4*entry P 1 4*entry Q 4 4+2*entry P 2 2*entry Q 3 6-entry P 2 3*entry Q 3 5-3*entry P 3 1*entry Q 2 7-6*entry P 3 2*entry Q 2 6-8*entry P 4 0*entry Q 1 8-11*entry P 4 1*entry Q 1 7 = 0 := by
  have hs : Spot 5 7 {(0,6),(1,3),(1,4),(2,2),(2,3),(3,1),(3,2),(4,0),(4,1)} := by
    intro u v
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    omega
  have he := h.rhs.missing (i:=5) (j:=7) (by decide) (by decide)
  rw [h.read hs] at he
  norm_num [bracketTerm,h.first_top,h.second_top] at he
  linear_combination he

theorem System.row_9_2 (h : System P Q J) :
    9*entry P 1 3*entry Q 8 0+5*entry P 2 2*entry Q 7 1+6*entry P 2 3*entry Q 7 0+entry P 3 1*entry Q 6 2+2*entry P 3 2*entry Q 6 1-3*entry P 4 0*entry Q 5 3-2*entry P 4 1*entry Q 5 2 = 0 := by
  have hs : Spot 9 2 {(1,3),(2,2),(2,3),(3,1),(3,2),(4,0),(4,1)} := by
    intro u v
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    omega
  have he := h.rhs.missing (i:=9) (j:=2) (by decide) (by decide)
  rw [h.read hs] at he
  norm_num [bracketTerm,h.first_top,h.second_top] at he
  linear_combination he

end J2.FourHundred.FifteenThree
