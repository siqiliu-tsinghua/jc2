module

public import J2.Sixfold392.Lead

/-! # Coefficient comparisons 9 to 16 -/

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
theorem cell9 (h : Equations a b c d t J p q) (hl : Killed m7 p q) :
    70*a^2*p ⟨19,0,true⟩^2 = J := by
  have he : survivors ⟨38,0,true⟩ m7 =
      [⟨true,⟨⟨19,0,true⟩,false⟩,⟨⟨19,0,true⟩,false⟩⟩] := by decide +kernel
  have hh := h.collect hl he (by decide)
  norm_num [Cell.mk.injEq] at hh
  rw [← hh]
  norm_num [count,Shot.pay,Node.co,shot,mark,Node.bin,Cell.bin,Bin.join,Mark.read,ink,
    pick,Cell.offset,Cell.mk.injEq]
  ring

set_option maxHeartbeats 1100000 in
theorem cell10 (h : Equations a b c d t J p q) (hl : Killed m7 p q) :
    126*a^2*p ⟨19,0,true⟩*p ⟨16,1,true⟩ = 0 := by
  have he : survivors ⟨35,1,true⟩ m7 =
      [⟨true,⟨⟨16,1,true⟩,false⟩,⟨⟨19,0,true⟩,false⟩⟩,
       ⟨true,⟨⟨19,0,true⟩,false⟩,⟨⟨16,1,true⟩,false⟩⟩] := by decide +kernel
  have hh := h.collect hl he (by decide)
  norm_num [Cell.mk.injEq] at hh
  rw [← hh]
  norm_num [count,Shot.pay,Node.co,shot,mark,Node.bin,Cell.bin,Bin.join,Mark.read,ink,
    pick,Cell.offset,Cell.mk.injEq]
  ring

def m8 : Mask := ⟨true,⟨16,1,true⟩⟩ :: m7

set_option maxHeartbeats 1100000 in
theorem cell11 (h : Equations a b c d t J p q) (hl : Killed m8 p q) :
    112*a^2*p ⟨19,0,true⟩*p ⟨13,2,true⟩ = 0 := by
  have he : survivors ⟨32,2,true⟩ m8 =
      [⟨true,⟨⟨13,2,true⟩,false⟩,⟨⟨19,0,true⟩,false⟩⟩,
       ⟨true,⟨⟨19,0,true⟩,false⟩,⟨⟨13,2,true⟩,false⟩⟩] := by decide +kernel
  have hh := h.collect hl he (by decide)
  norm_num [Cell.mk.injEq] at hh
  rw [← hh]
  norm_num [count,Shot.pay,Node.co,shot,mark,Node.bin,Cell.bin,Bin.join,Mark.read,ink,
    pick,Cell.offset,Cell.mk.injEq]
  ring

def m9 : Mask := ⟨true,⟨13,2,true⟩⟩ :: m8

set_option maxHeartbeats 1100000 in
theorem cell12 (h : Equations a b c d t J p q) (hl : Killed m9 p q) :
    98*a^2*p ⟨19,0,true⟩*p ⟨10,3,true⟩ = 0 := by
  have he : survivors ⟨29,3,true⟩ m9 =
      [⟨true,⟨⟨10,3,true⟩,false⟩,⟨⟨19,0,true⟩,false⟩⟩,
       ⟨true,⟨⟨19,0,true⟩,false⟩,⟨⟨10,3,true⟩,false⟩⟩] := by decide +kernel
  have hh := h.collect hl he (by decide)
  norm_num [Cell.mk.injEq] at hh
  rw [← hh]
  norm_num [count,Shot.pay,Node.co,shot,mark,Node.bin,Cell.bin,Bin.join,Mark.read,ink,
    pick,Cell.offset,Cell.mk.injEq]
  ring

def m10 : Mask := ⟨true,⟨10,3,true⟩⟩ :: m9

set_option maxHeartbeats 1100000 in
theorem cell13 (h : Equations a b c d t J p q) (hl : Killed m10 p q) :
    98*a^2*p ⟨19,0,true⟩*p ⟨14,2,true⟩ = 0 := by
  have he : survivors ⟨33,2,true⟩ m10 =
      [⟨true,⟨⟨14,2,true⟩,false⟩,⟨⟨19,0,true⟩,false⟩⟩,
       ⟨true,⟨⟨19,0,true⟩,false⟩,⟨⟨14,2,true⟩,false⟩⟩] := by decide +kernel
  have hh := h.collect hl he (by decide)
  norm_num [Cell.mk.injEq] at hh
  rw [← hh]
  norm_num [count,Shot.pay,Node.co,shot,mark,Node.bin,Cell.bin,Bin.join,Mark.read,ink,
    pick,Cell.offset,Cell.mk.injEq]
  ring

def m11 : Mask := ⟨true,⟨14,2,true⟩⟩ :: m10

set_option maxHeartbeats 1100000 in
theorem cell14 (h : Equations a b c d t J p q) (hl : Killed m11 p q) :
    112*a^2*p ⟨19,0,true⟩*p ⟨17,1,true⟩ = 0 := by
  have he : survivors ⟨36,1,true⟩ m11 =
      [⟨true,⟨⟨17,1,true⟩,false⟩,⟨⟨19,0,true⟩,false⟩⟩,
       ⟨true,⟨⟨19,0,true⟩,false⟩,⟨⟨17,1,true⟩,false⟩⟩] := by decide +kernel
  have hh := h.collect hl he (by decide)
  norm_num [Cell.mk.injEq] at hh
  rw [← hh]
  norm_num [count,Shot.pay,Node.co,shot,mark,Node.bin,Cell.bin,Bin.join,Mark.read,ink,
    pick,Cell.offset,Cell.mk.injEq]
  ring

def m12 : Mask := ⟨true,⟨17,1,true⟩⟩ :: m11

set_option maxHeartbeats 1100000 in
theorem cell15 (h : Equations a b c d t J p q) (hl : Killed m12 p q) :
    -24*a*q ⟨18,2,true⟩ = 0 := by
  have he : survivors ⟨18,7,true⟩ m12 =
      [⟨false,⟨⟨0,6,false⟩,false⟩,⟨⟨18,2,true⟩,false⟩⟩] := by decide +kernel
  have hh := h.collect hl he (by decide)
  norm_num [Cell.mk.injEq] at hh
  rw [← hh]
  norm_num [count,Shot.pay,Node.co,shot,mark,Node.bin,Cell.bin,Bin.join,Mark.read,ink,
    pick,Cell.offset,Cell.mk.injEq]
  ring

def m13 : Mask := ⟨false,⟨18,2,true⟩⟩ :: m12

set_option maxHeartbeats 1100000 in
theorem cell16 (h : Equations a b c d t J p q) (hl : Killed m13 p q) :
    98*a^2*p ⟨19,0,true⟩*p ⟨18,1,true⟩ = 0 := by
  have he : survivors ⟨37,1,true⟩ m13 =
      [⟨true,⟨⟨18,1,true⟩,false⟩,⟨⟨19,0,true⟩,false⟩⟩,
       ⟨true,⟨⟨19,0,true⟩,false⟩,⟨⟨18,1,true⟩,false⟩⟩] := by decide +kernel
  have hh := h.collect hl he (by decide)
  norm_num [Cell.mk.injEq] at hh
  rw [← hh]
  norm_num [count,Shot.pay,Node.co,shot,mark,Node.bin,Cell.bin,Bin.join,Mark.read,ink,
    pick,Cell.offset,Cell.mk.injEq]
  ring

def m14 : Mask := ⟨true,⟨18,1,true⟩⟩ :: m13


end J2.Sixfold392
