module

public import J2.Sixfold392.Read

/-! # Coefficient comparisons 1 to 8 -/

@[expose] public section
noncomputable section
namespace J2.Sixfold392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α β : K} {e i j k l m n r : ℕ}

variable {p q : Cell → K}

def m0 : Mask := []

theorem Equations.collect {s : Cell} {L : List Shot} {l₀ : Mask}
    (h : Equations a b c d t J p q) (hl : Killed l₀ p q) (he : survivors s l₀ = L)
    (hs : Ask s) : count a b c d t p q s L =
      if s = ⟨38,0,true⟩ then J else 0 := by
  rw [← he,survivors,hl.filter,h.cell s hs]

set_option maxHeartbeats 1100000 in
theorem cell1 (h : Equations a b c d t J p q) (hl : Killed m0 p q) :
    -24*a*q ⟨10,4,true⟩ = 0 := by
  have he : survivors ⟨10,9,true⟩ m0 =
      [⟨false,⟨⟨0,6,false⟩,false⟩,⟨⟨10,4,true⟩,false⟩⟩] := by decide +kernel
  have hh := h.collect hl he (by decide)
  norm_num [Cell.mk.injEq] at hh
  rw [← hh]
  norm_num [count,Shot.pay,Node.co,shot,mark,Node.bin,Cell.bin,Bin.join,Mark.read,ink,
    pick,Cell.offset,Cell.mk.injEq]
  ring

def m1 : Mask := ⟨false,⟨10,4,true⟩⟩ :: m0

set_option maxHeartbeats 1100000 in
theorem cell2 (h : Equations a b c d t J p q) (hl : Killed m1 p q) :
    -24*q ⟨13,3,true⟩ = 0 := by
  have he : survivors ⟨13,9,false⟩ m1 =
      [⟨false,⟨⟨0,6,false⟩,false⟩,⟨⟨12,4,false⟩,false⟩⟩,
       ⟨false,⟨⟨0,6,false⟩,false⟩,⟨⟨13,3,true⟩,false⟩⟩] := by decide +kernel
  have hh := h.collect hl he (by decide)
  norm_num [Cell.mk.injEq] at hh
  rw [← hh]
  norm_num [count,Shot.pay,Node.co,shot,mark,Node.bin,Cell.bin,Bin.join,Mark.read,ink,
    pick,Cell.offset,Cell.mk.injEq]
  ring

def m2 : Mask := ⟨false,⟨13,3,true⟩⟩ :: m1

set_option maxHeartbeats 1100000 in
theorem cell3 (h : Equations a b c d t J p q) (hl : Killed m2 p q) :
    -24*a*q ⟨14,3,true⟩ = 0 := by
  have he : survivors ⟨14,8,true⟩ m2 =
      [⟨false,⟨⟨0,6,false⟩,false⟩,⟨⟨14,3,true⟩,false⟩⟩] := by decide +kernel
  have hh := h.collect hl he (by decide)
  norm_num [Cell.mk.injEq] at hh
  rw [← hh]
  norm_num [count,Shot.pay,Node.co,shot,mark,Node.bin,Cell.bin,Bin.join,Mark.read,ink,
    pick,Cell.offset,Cell.mk.injEq]
  ring

def m3 : Mask := ⟨false,⟨14,3,true⟩⟩ :: m2

set_option maxHeartbeats 1100000 in
theorem cell4 (h : Equations a b c d t J p q) (hl : Killed m3 p q) :
    -48*q ⟨16,2,true⟩ = 0 := by
  have he : survivors ⟨16,8,false⟩ m3 =
      [⟨false,⟨⟨0,6,false⟩,false⟩,⟨⟨16,2,true⟩,false⟩⟩,
       ⟨false,⟨⟨0,6,false⟩,false⟩,⟨⟨16,3,false⟩,false⟩⟩,
       ⟨false,⟨⟨8,4,false⟩,false⟩,⟨⟨8,5,false⟩,false⟩⟩,
       ⟨true,⟨⟨8,4,false⟩,false⟩,⟨⟨8,4,false⟩,false⟩⟩] := by decide +kernel
  have hh := h.collect hl he (by decide)
  norm_num [Cell.mk.injEq] at hh
  rw [← hh]
  norm_num [count,Shot.pay,Node.co,shot,mark,Node.bin,Cell.bin,Bin.join,Mark.read,ink,
    pick,Cell.offset,Cell.mk.injEq]
  ring

def m4 : Mask := ⟨false,⟨16,2,true⟩⟩ :: m3

set_option maxHeartbeats 1100000 in
theorem cell5 (h : Equations a b c d t J p q) (hl : Killed m4 p q) :
    -24*q ⟨17,2,true⟩ = 0 := by
  have he : survivors ⟨17,8,false⟩ m4 =
      [⟨false,⟨⟨0,6,false⟩,false⟩,⟨⟨16,3,false⟩,false⟩⟩,
       ⟨false,⟨⟨0,6,false⟩,false⟩,⟨⟨17,2,true⟩,false⟩⟩,
       ⟨false,⟨⟨8,4,false⟩,false⟩,⟨⟨8,5,false⟩,false⟩⟩,
       ⟨true,⟨⟨8,4,false⟩,false⟩,⟨⟨8,4,false⟩,false⟩⟩] := by decide +kernel
  have hh := h.collect hl he (by decide)
  norm_num [Cell.mk.injEq] at hh
  rw [← hh]
  norm_num [count,Shot.pay,Node.co,shot,mark,Node.bin,Cell.bin,Bin.join,Mark.read,ink,
    pick,Cell.offset,Cell.mk.injEq]
  ring

def m5 : Mask := ⟨false,⟨17,2,true⟩⟩ :: m4

set_option maxHeartbeats 1100000 in
theorem cell6 (h : Equations a b c d t J p q) (hl : Killed m5 p q) :
    4*a*(7*p ⟨8,4,false⟩*p ⟨10,3,true⟩+5*p ⟨10,3,true⟩*q ⟨8,5,false⟩-6*q ⟨18,2,true⟩) = 0 := by
  have he : survivors ⟨18,7,true⟩ m5 =
      [⟨false,⟨⟨0,6,false⟩,false⟩,⟨⟨18,2,true⟩,false⟩⟩,
       ⟨false,⟨⟨10,3,true⟩,false⟩,⟨⟨8,5,false⟩,false⟩⟩,
       ⟨true,⟨⟨8,4,false⟩,false⟩,⟨⟨10,3,true⟩,false⟩⟩,
       ⟨true,⟨⟨10,3,true⟩,false⟩,⟨⟨8,4,false⟩,false⟩⟩] := by decide +kernel
  have hh := h.collect hl he (by decide)
  norm_num [Cell.mk.injEq] at hh
  rw [← hh]
  norm_num [count,Shot.pay,Node.co,shot,mark,Node.bin,Cell.bin,Bin.join,Mark.read,ink,
    pick,Cell.offset,Cell.mk.injEq]
  ring

set_option maxHeartbeats 1100000 in
theorem cell7 (h : Equations a b c d t J p q) (hl : Killed m5 p q) :
    2*b*(7*p ⟨8,4,false⟩*p ⟨10,3,true⟩+5*p ⟨10,3,true⟩*q ⟨8,5,false⟩-6*q ⟨18,2,true⟩)-24*q ⟨19,2,false⟩ = 0 := by
  have he : survivors ⟨19,7,true⟩ m5 =
      [⟨false,⟨⟨0,6,false⟩,false⟩,⟨⟨18,2,true⟩,false⟩⟩,
       ⟨false,⟨⟨0,6,false⟩,false⟩,⟨⟨19,1,true⟩,false⟩⟩,
       ⟨false,⟨⟨0,6,false⟩,false⟩,⟨⟨19,2,false⟩,false⟩⟩,
       ⟨false,⟨⟨10,3,true⟩,false⟩,⟨⟨8,5,false⟩,false⟩⟩,
       ⟨true,⟨⟨8,4,false⟩,false⟩,⟨⟨10,3,true⟩,false⟩⟩,
       ⟨true,⟨⟨10,3,true⟩,false⟩,⟨⟨8,4,false⟩,false⟩⟩] := by decide +kernel
  have hh := h.collect hl he (by decide)
  norm_num [Cell.mk.injEq] at hh
  rw [← hh]
  norm_num [count,Shot.pay,Node.co,shot,mark,Node.bin,Cell.bin,Bin.join,Mark.read,ink,
    pick,Cell.offset,Cell.mk.injEq]
  ring

def m6 : Mask := ⟨false,⟨19,2,false⟩⟩ :: m5

set_option maxHeartbeats 1100000 in
theorem cell8 (h : Equations a b c d t J p q) (hl : Killed m6 p q) :
    -72*q ⟨19,1,true⟩ = 0 := by
  have he : survivors ⟨19,7,false⟩ m6 =
      [⟨false,⟨⟨0,6,false⟩,false⟩,⟨⟨18,2,true⟩,false⟩⟩,
       ⟨false,⟨⟨0,6,false⟩,false⟩,⟨⟨19,1,true⟩,false⟩⟩,
       ⟨false,⟨⟨10,3,true⟩,false⟩,⟨⟨8,5,false⟩,false⟩⟩,
       ⟨true,⟨⟨8,4,false⟩,false⟩,⟨⟨10,3,true⟩,false⟩⟩,
       ⟨true,⟨⟨10,3,true⟩,false⟩,⟨⟨8,4,false⟩,false⟩⟩] := by decide +kernel
  have hh := h.collect hl he (by decide)
  norm_num [Cell.mk.injEq] at hh
  rw [← hh]
  norm_num [count,Shot.pay,Node.co,shot,mark,Node.bin,Cell.bin,Bin.join,Mark.read,ink,
    pick,Cell.offset,Cell.mk.injEq]
  ring

def m7 : Mask := ⟨false,⟨19,1,true⟩⟩ :: m6


end J2.Sixfold392
