module

public import J2.TriplePair392.Cells

/-! # First coefficient equations -/

@[expose] public section
noncomputable section
namespace J2.TriplePair392
open scoped Classical

variable {K : Type*} [Field K] {x y z u v w r s a b c d t κ η : K}

variable {p q : Row K}

set_option maxHeartbeats 1000000 in
theorem Edge.eq18_1 (h : Edge p q κ η) :
    10*q 9 1 + 8*p 8 0*q 11 1 - 12*p 7 1*q 12 0 - 14*p 5 1 = 0 := by
  have he : pick 18 1 =
    [((10,0),(9,1)), ((8,0),(11,1)), ((7,1),(12,0)), ((5,1),(14,0))] := by decide +kernel
  have hh := h.high 18 1 (by decide)
  rw [← hh,bracket,he]
  norm_num [pay,det,h.left,h.right]
  ring

set_option maxHeartbeats 1000000 in
theorem Edge.eq15_2 (h : Edge p q κ η) :
    20*q 6 2 + 16*p 8 0*q 8 2 - 2*p 7 1*q 9 1 - 6*p 5 1*q 11 1 - 24*p 4 2*q 12 0
        - 28*p 2 2 = 0 := by
  have he : pick 15 2 =
    [((10,0),(6,2)), ((8,0),(8,2)), ((7,1),(9,1)), ((5,1),(11,1)), ((4,2),(12,0)),
     ((2,2),(14,0))] := by decide +kernel
  have hh := h.high 15 2 (by decide)
  rw [← hh,bracket,he]
  norm_num [pay,det,h.left,h.right]
  ring

set_option maxHeartbeats 1000000 in
theorem Edge.eq12_3 (h : Edge p q κ η) :
    30*q 3 3 + 24*p 8 0*q 5 3 + 8*p 7 1*q 6 2 + 2*p 5 1*q 8 2 - 14*p 4 2*q 9 1
        - 20*p 2 2*q 11 1 - 36*p 1 3*q 12 0 = 0 := by
  have he : pick 12 3 =
    [((10,0),(3,3)), ((8,0),(5,3)), ((7,1),(6,2)), ((5,1),(8,2)), ((4,2),(9,1)),
     ((2,2),(11,1)), ((1,3),(12,0))] := by decide +kernel
  have hh := h.high 12 3 (by decide)
  rw [← hh,bracket,he]
  norm_num [pay,det,h.left,h.right]
  ring

set_option maxHeartbeats 1000000 in
theorem Edge.eq9_4 (h : Edge p q κ η) :
    40*q 0 4 + 32*p 8 0*q 2 4 + 18*p 7 1*q 3 3 + 10*p 5 1*q 5 3 - 4*p 4 2*q 6 2
        - 12*p 2 2*q 8 2 - 26*p 1 3*q 9 1 = 0 := by
  have he : pick 9 4 =
    [((10,0),(0,4)), ((8,0),(2,4)), ((7,1),(3,3)), ((5,1),(5,3)), ((4,2),(6,2)),
     ((2,2),(8,2)), ((1,3),(9,1))] := by decide +kernel
  have hh := h.high 9 4 (by decide)
  rw [← hh,bracket,he]
  norm_num [pay,det,h.left,h.right]
  ring

set_option maxHeartbeats 1000000 in
theorem Edge.eq6_5 (h : Edge p q κ η) :
    28*p 7 1*q 0 4 + 18*p 5 1*q 2 4 + 6*p 4 2*q 3 3 - 4*p 2 2*q 5 3 - 16*p 1 3*q 6 2 = 0 := by
  have he : pick 6 5 =
    [((7,1),(0,4)), ((5,1),(2,4)), ((4,2),(3,3)), ((2,2),(5,3)), ((1,3),(6,2))] := by decide +kernel
  have hh := h.high 6 5 (by decide)
  rw [← hh,bracket,he]
  norm_num [pay,det,h.left,h.right]
  ring

set_option maxHeartbeats 1000000 in
theorem Edge.eq3_6 (h : Edge p q κ η) :
    16*p 4 2*q 0 4 + 4*p 2 2*q 2 4 - 6*p 1 3*q 3 3 = 0 := by
  have he : pick 3 6 =
    [((4,2),(0,4)), ((2,2),(2,4)), ((1,3),(3,3))] := by decide +kernel
  have hh := h.high 3 6 (by decide)
  rw [← hh,bracket,he]
  norm_num [pay,det,h.left,h.right]
  ring

set_option maxHeartbeats 1000000 in
theorem Edge.eq0_7 (h : Edge p q κ η) :
    4*p 1 3*q 0 4 = 0 := by
  have he : pick 0 7 =
    [((1,3),(0,4))] := by decide +kernel
  have hh := h.base
  rw [← hh,bracket,he]
  norm_num [pay,det,h.left,h.right]

end J2.TriplePair392
