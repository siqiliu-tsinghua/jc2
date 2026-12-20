module

public import J2.Sixfold392.Odd

/-! # Coefficient comparisons 17 to 27 -/

@[expose] public section
noncomputable section
namespace J2.Sixfold392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α β : K} {e i j k l m n r : ℕ}

variable {p q : Cell → K}

set_option maxHeartbeats 1100000 in
theorem cell17 (h : Equations a b c d t J p q) (hl : Killed m14 p q) :
    -48*q ⟨20,1,true⟩ = 0 := by
  have he : survivors ⟨20,7,false⟩ m14 =
      [⟨false,⟨⟨0,6,false⟩,false⟩,⟨⟨20,1,true⟩,false⟩⟩,
       ⟨false,⟨⟨0,6,false⟩,false⟩,⟨⟨20,2,false⟩,false⟩⟩,
       ⟨false,⟨⟨8,4,false⟩,false⟩,⟨⟨12,4,false⟩,false⟩⟩,
       ⟨false,⟨⟨12,3,false⟩,false⟩,⟨⟨8,5,false⟩,false⟩⟩,
       ⟨true,⟨⟨8,4,false⟩,false⟩,⟨⟨12,3,false⟩,false⟩⟩,
       ⟨true,⟨⟨12,3,false⟩,false⟩,⟨⟨8,4,false⟩,false⟩⟩] := by decide +kernel
  have hh := h.collect hl he (by decide)
  norm_num [Cell.mk.injEq] at hh
  rw [← hh]
  norm_num [count,Shot.pay,Node.co,shot,mark,Node.bin,Cell.bin,Bin.join,Mark.read,ink,
    pick,Cell.offset,Cell.mk.injEq]
  ring

def m15 : Mask := ⟨false,⟨20,1,true⟩⟩ :: m14

set_option maxHeartbeats 1100000 in
theorem cell18 (h : Equations a b c d t J p q) (hl : Killed m15 p q) :
    -24*q ⟨21,1,true⟩ = 0 := by
  have he : survivors ⟨21,7,false⟩ m15 =
      [⟨false,⟨⟨0,6,false⟩,false⟩,⟨⟨20,2,false⟩,false⟩⟩,
       ⟨false,⟨⟨0,6,false⟩,false⟩,⟨⟨21,1,true⟩,false⟩⟩,
       ⟨false,⟨⟨8,4,false⟩,false⟩,⟨⟨12,4,false⟩,false⟩⟩,
       ⟨false,⟨⟨12,3,false⟩,false⟩,⟨⟨8,5,false⟩,false⟩⟩,
       ⟨true,⟨⟨8,4,false⟩,false⟩,⟨⟨12,3,false⟩,false⟩⟩,
       ⟨true,⟨⟨12,3,false⟩,false⟩,⟨⟨8,4,false⟩,false⟩⟩] := by decide +kernel
  have hh := h.collect hl he (by decide)
  norm_num [Cell.mk.injEq] at hh
  rw [← hh]
  norm_num [count,Shot.pay,Node.co,shot,mark,Node.bin,Cell.bin,Bin.join,Mark.read,ink,
    pick,Cell.offset,Cell.mk.injEq]
  ring

def m16 : Mask := ⟨false,⟨21,1,true⟩⟩ :: m15

set_option maxHeartbeats 1100000 in
theorem cell19 (h : Equations a b c d t J p q) (hl : Killed m16 p q) :
    -24*a*q ⟨22,1,true⟩ = 0 := by
  have he : survivors ⟨22,6,true⟩ m16 =
      [⟨false,⟨⟨0,6,false⟩,false⟩,⟨⟨22,1,true⟩,false⟩⟩] := by decide +kernel
  have hh := h.collect hl he (by decide)
  norm_num [Cell.mk.injEq] at hh
  rw [← hh]
  norm_num [count,Shot.pay,Node.co,shot,mark,Node.bin,Cell.bin,Bin.join,Mark.read,ink,
    pick,Cell.offset,Cell.mk.injEq]
  ring

def m17 : Mask := ⟨false,⟨22,1,true⟩⟩ :: m16

set_option maxHeartbeats 1100000 in
theorem cell20 (h : Equations a b c d t J p q) (hl : Killed m17 p q) :
    -24*q ⟨23,1,false⟩ = 0 := by
  have he : survivors ⟨23,6,true⟩ m17 =
      [⟨false,⟨⟨0,6,false⟩,false⟩,⟨⟨23,0,true⟩,false⟩⟩,
       ⟨false,⟨⟨0,6,false⟩,false⟩,⟨⟨23,1,false⟩,false⟩⟩] := by decide +kernel
  have hh := h.collect hl he (by decide)
  norm_num [Cell.mk.injEq] at hh
  rw [← hh]
  norm_num [count,Shot.pay,Node.co,shot,mark,Node.bin,Cell.bin,Bin.join,Mark.read,ink,
    pick,Cell.offset,Cell.mk.injEq]
  ring

def m18 : Mask := ⟨false,⟨23,1,false⟩⟩ :: m17

set_option maxHeartbeats 1100000 in
theorem cell21 (h : Equations a b c d t J p q) (hl : Killed m18 p q) :
    -72*q ⟨23,0,true⟩ = 0 := by
  have he : survivors ⟨23,6,false⟩ m18 =
      [⟨false,⟨⟨0,6,false⟩,false⟩,⟨⟨23,0,true⟩,false⟩⟩] := by decide +kernel
  have hh := h.collect hl he (by decide)
  norm_num [Cell.mk.injEq] at hh
  rw [← hh]
  norm_num [count,Shot.pay,Node.co,shot,mark,Node.bin,Cell.bin,Bin.join,Mark.read,ink,
    pick,Cell.offset,Cell.mk.injEq]
  ring

def m19 : Mask := ⟨false,⟨23,0,true⟩⟩ :: m18

set_option maxHeartbeats 1100000 in
theorem cell22 (h : Equations a b c d t J p q) (hl : Killed m19 p q) :
    -48*q ⟨24,0,true⟩ = 0 := by
  have he : survivors ⟨24,6,false⟩ m19 =
      [⟨false,⟨⟨0,6,false⟩,false⟩,⟨⟨24,0,true⟩,false⟩⟩,
       ⟨false,⟨⟨0,6,false⟩,false⟩,⟨⟨24,1,false⟩,false⟩⟩,
       ⟨false,⟨⟨8,4,false⟩,false⟩,⟨⟨16,3,false⟩,false⟩⟩,
       ⟨false,⟨⟨12,3,false⟩,false⟩,⟨⟨12,4,false⟩,false⟩⟩,
       ⟨false,⟨⟨16,2,false⟩,false⟩,⟨⟨8,5,false⟩,false⟩⟩,
       ⟨true,⟨⟨8,4,false⟩,false⟩,⟨⟨16,2,false⟩,false⟩⟩,
       ⟨true,⟨⟨12,3,false⟩,false⟩,⟨⟨12,3,false⟩,false⟩⟩,
       ⟨true,⟨⟨16,2,false⟩,false⟩,⟨⟨8,4,false⟩,false⟩⟩] := by decide +kernel
  have hh := h.collect hl he (by decide)
  norm_num [Cell.mk.injEq] at hh
  rw [← hh]
  norm_num [count,Shot.pay,Node.co,shot,mark,Node.bin,Cell.bin,Bin.join,Mark.read,ink,
    pick,Cell.offset,Cell.mk.injEq]
  ring

def m20 : Mask := ⟨false,⟨24,0,true⟩⟩ :: m19

set_option maxHeartbeats 1100000 in
theorem cell23 (h : Equations a b c d t J p q) (hl : Killed m20 p q) :
    -24*q ⟨25,0,true⟩ = 0 := by
  have he : survivors ⟨25,6,false⟩ m20 =
      [⟨false,⟨⟨0,6,false⟩,false⟩,⟨⟨24,1,false⟩,false⟩⟩,
       ⟨false,⟨⟨0,6,false⟩,false⟩,⟨⟨25,0,true⟩,false⟩⟩,
       ⟨false,⟨⟨8,4,false⟩,false⟩,⟨⟨16,3,false⟩,false⟩⟩,
       ⟨false,⟨⟨12,3,false⟩,false⟩,⟨⟨12,4,false⟩,false⟩⟩,
       ⟨false,⟨⟨16,2,false⟩,false⟩,⟨⟨8,5,false⟩,false⟩⟩,
       ⟨true,⟨⟨8,4,false⟩,false⟩,⟨⟨16,2,false⟩,false⟩⟩,
       ⟨true,⟨⟨12,3,false⟩,false⟩,⟨⟨12,3,false⟩,false⟩⟩,
       ⟨true,⟨⟨16,2,false⟩,false⟩,⟨⟨8,4,false⟩,false⟩⟩] := by decide +kernel
  have hh := h.collect hl he (by decide)
  norm_num [Cell.mk.injEq] at hh
  rw [← hh]
  norm_num [count,Shot.pay,Node.co,shot,mark,Node.bin,Cell.bin,Bin.join,Mark.read,ink,
    pick,Cell.offset,Cell.mk.injEq]
  ring

def m21 : Mask := ⟨false,⟨25,0,true⟩⟩ :: m20

set_option maxHeartbeats 1100000 in
theorem cell24 (h : Equations a b c d t J p q) (hl : Killed m21 p q) :
    -24*a*q ⟨26,0,true⟩ = 0 := by
  have he : survivors ⟨26,5,true⟩ m21 =
      [⟨false,⟨⟨0,6,false⟩,false⟩,⟨⟨26,0,true⟩,false⟩⟩] := by decide +kernel
  have hh := h.collect hl he (by decide)
  norm_num [Cell.mk.injEq] at hh
  rw [← hh]
  norm_num [count,Shot.pay,Node.co,shot,mark,Node.bin,Cell.bin,Bin.join,Mark.read,ink,
    pick,Cell.offset,Cell.mk.injEq]
  ring

def m22 : Mask := ⟨false,⟨26,0,true⟩⟩ :: m21

set_option maxHeartbeats 1100000 in
theorem cell25 (h : Equations a b c d t J p q) (hl : Killed m22 p q) :
    10*a*p ⟨19,0,true⟩*(7*p ⟨16,2,false⟩+3*q ⟨16,3,false⟩) = 0 := by
  have he : survivors ⟨35,2,true⟩ m22 =
      [⟨false,⟨⟨19,0,true⟩,false⟩,⟨⟨16,3,false⟩,false⟩⟩,
       ⟨true,⟨⟨16,2,false⟩,false⟩,⟨⟨19,0,true⟩,false⟩⟩,
       ⟨true,⟨⟨19,0,true⟩,false⟩,⟨⟨16,2,false⟩,false⟩⟩] := by decide +kernel
  have hh := h.collect hl he (by decide)
  norm_num [Cell.mk.injEq] at hh
  rw [← hh]
  norm_num [count,Shot.pay,Node.co,shot,mark,Node.bin,Cell.bin,Bin.join,Mark.read,ink,
    pick,Cell.offset,Cell.mk.injEq]
  ring

set_option maxHeartbeats 1100000 in
theorem cell26 (h : Equations a b c d t J p q) (hl : Killed m22 p q) :
    84*p ⟨19,0,true⟩*(a*p ⟨19,1,false⟩+p ⟨19,0,true⟩) = 0 := by
  have he : survivors ⟨38,1,true⟩ m22 =
      [⟨true,⟨⟨19,0,true⟩,false⟩,⟨⟨19,0,true⟩,false⟩⟩,
       ⟨true,⟨⟨19,0,true⟩,false⟩,⟨⟨19,1,false⟩,false⟩⟩,
       ⟨true,⟨⟨19,1,false⟩,false⟩,⟨⟨19,0,true⟩,false⟩⟩] := by decide +kernel
  have hh := h.collect hl he (by decide)
  norm_num [Cell.mk.injEq] at hh
  rw [← hh]
  norm_num [count,Shot.pay,Node.co,shot,mark,Node.bin,Cell.bin,Bin.join,Mark.read,ink,
    pick,Cell.offset,Cell.mk.injEq]
  ring

set_option maxHeartbeats 3500000 in
theorem cell27 (h : Equations a b c d t J p q) (hl : Killed m22 p q) :
    10*a*d*p ⟨19,0,true⟩*(7*p ⟨16,2,false⟩+3*q ⟨16,3,false⟩)-14*p ⟨19,1,false⟩*(a*p ⟨19,1,false⟩-8*p ⟨19,0,true⟩) = 0 := by
  have he : survivors ⟨38,2,false⟩ m22 =
      [⟨false,⟨⟨19,0,true⟩,false⟩,⟨⟨16,3,false⟩,false⟩⟩,
       ⟨false,⟨⟨19,0,true⟩,true⟩,⟨⟨16,3,false⟩,false⟩⟩,
       ⟨false,⟨⟨20,0,true⟩,false⟩,⟨⟨16,3,false⟩,false⟩⟩,
       ⟨false,⟨⟨21,0,true⟩,false⟩,⟨⟨16,3,false⟩,false⟩⟩,
       ⟨false,⟨⟨22,0,true⟩,false⟩,⟨⟨16,3,false⟩,false⟩⟩,
       ⟨true,⟨⟨16,2,false⟩,false⟩,⟨⟨19,0,true⟩,false⟩⟩,
       ⟨true,⟨⟨16,2,false⟩,false⟩,⟨⟨19,0,true⟩,true⟩⟩,
       ⟨true,⟨⟨16,2,false⟩,false⟩,⟨⟨20,0,true⟩,false⟩⟩,
       ⟨true,⟨⟨16,2,false⟩,false⟩,⟨⟨21,0,true⟩,false⟩⟩,
       ⟨true,⟨⟨16,2,false⟩,false⟩,⟨⟨22,0,true⟩,false⟩⟩,
       ⟨true,⟨⟨19,0,true⟩,false⟩,⟨⟨16,2,false⟩,false⟩⟩,
       ⟨true,⟨⟨19,0,true⟩,false⟩,⟨⟨19,1,false⟩,false⟩⟩,
       ⟨true,⟨⟨19,0,true⟩,true⟩,⟨⟨16,2,false⟩,false⟩⟩,
       ⟨true,⟨⟨19,1,false⟩,false⟩,⟨⟨19,0,true⟩,false⟩⟩,
       ⟨true,⟨⟨19,1,false⟩,false⟩,⟨⟨19,1,false⟩,false⟩⟩,
       ⟨true,⟨⟨20,0,true⟩,false⟩,⟨⟨16,2,false⟩,false⟩⟩,
       ⟨true,⟨⟨21,0,true⟩,false⟩,⟨⟨16,2,false⟩,false⟩⟩,
       ⟨true,⟨⟨22,0,true⟩,false⟩,⟨⟨16,2,false⟩,false⟩⟩] := by decide +kernel
  have hh := h.collect hl he (by decide)
  norm_num [Cell.mk.injEq] at hh
  rw [← hh]
  norm_num [count,Shot.pay,Node.co,shot,mark,Node.bin,Cell.bin,Bin.join,Mark.read,ink,
    pick,Cell.offset,Cell.mk.injEq]
  ring


end J2.Sixfold392
