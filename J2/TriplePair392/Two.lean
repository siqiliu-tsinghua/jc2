module

public import J2.TriplePair392.Cells

/-! # Second coefficient equations -/

@[expose] public section
noncomputable section
namespace J2.TriplePair392
open scoped Classical

variable {K : Type*} [Field K] {x y z u v w r s a b c d t κ η : K}

variable {p q : Row K}

set_option maxHeartbeats 1000000 in
theorem Edge.eq16_1 (h : Edge p q κ η) :
    10*q 7 1 + 8*p 8 0*q 9 1 - 10*p 7 1*q 10 0 + 6*p 6 0*q 11 1 - 12*p 5 1*q 12 0
        - 14*p 3 1 = 0 := by
  have he : pick 16 1 =
    [((10,0),(7,1)), ((8,0),(9,1)), ((7,1),(10,0)), ((6,0),(11,1)), ((5,1),(12,0)),
     ((3,1),(14,0))] := by decide +kernel
  have hh := h.high 16 1 (by decide)
  rw [← hh,bracket,he]
  norm_num [pay,det,h.left,h.right]
  ring

set_option maxHeartbeats 1000000 in
theorem Edge.eq13_2 (h : Edge p q κ η) :
    20*q 4 2 + 16*p 8 0*q 6 2 + 12*p 6 0*q 8 2 - 4*p 5 1*q 9 1 - 20*p 4 2*q 10 0
        - 8*p 3 1*q 11 1 - 24*p 2 2*q 12 0 - 28*p 0 2 = 0 := by
  have he : pick 13 2 =
    [((10,0),(4,2)), ((8,0),(6,2)), ((7,1),(7,1)), ((6,0),(8,2)), ((5,1),(9,1)),
     ((4,2),(10,0)), ((3,1),(11,1)), ((2,2),(12,0)), ((0,2),(14,0))] := by decide +kernel
  have hh := h.high 13 2 (by decide)
  rw [← hh,bracket,he]
  norm_num [pay,det,h.left,h.right]
  ring

set_option maxHeartbeats 1000000 in
theorem Edge.eq10_3 (h : Edge p q κ η) :
    30*q 1 3 + 24*p 8 0*q 3 3 + 10*p 7 1*q 4 2 + 18*p 6 0*q 5 3 + 4*p 5 1*q 6 2
        - 10*p 4 2*q 7 1 - 2*p 3 1*q 8 2 - 16*p 2 2*q 9 1 - 30*p 1 3*q 10 0
        - 22*p 0 2*q 11 1 = 0 := by
  have he : pick 10 3 =
    [((10,0),(1,3)), ((8,0),(3,3)), ((7,1),(4,2)), ((6,0),(5,3)), ((5,1),(6,2)),
     ((4,2),(7,1)), ((3,1),(8,2)), ((2,2),(9,1)), ((1,3),(10,0)), ((0,2),(11,1))] := by decide +kernel
  have hh := h.high 10 3 (by decide)
  rw [← hh,bracket,he]
  norm_num [pay,det,h.left,h.right]
  ring

set_option maxHeartbeats 1000000 in
theorem Edge.eq7_4 (h : Edge p q κ η) :
    32*p 8 0*q 0 4 + 20*p 7 1*q 1 3 + 24*p 6 0*q 2 4 + 12*p 5 1*q 3 3 + 4*p 3 1*q 5 3
        - 8*p 2 2*q 6 2 - 20*p 1 3*q 7 1 - 16*p 0 2*q 8 2 = 0 := by
  have he : pick 7 4 =
    [((8,0),(0,4)), ((7,1),(1,3)), ((6,0),(2,4)), ((5,1),(3,3)), ((4,2),(4,2)),
     ((3,1),(5,3)), ((2,2),(6,2)), ((1,3),(7,1)), ((0,2),(8,2))] := by decide +kernel
  have hh := h.high 7 4 (by decide)
  rw [← hh,bracket,he]
  norm_num [pay,det,h.left,h.right]
  ring

set_option maxHeartbeats 1000000 in
theorem Edge.eq4_5 (h : Edge p q κ η) :
    20*p 5 1*q 0 4 + 10*p 4 2*q 1 3 + 10*p 3 1*q 2 4 - 10*p 1 3*q 4 2 - 10*p 0 2*q 5 3 = 0 := by
  have he : pick 4 5 =
    [((5,1),(0,4)), ((4,2),(1,3)), ((3,1),(2,4)), ((2,2),(3,3)), ((1,3),(4,2)),
     ((0,2),(5,3))] := by decide +kernel
  have hh := h.high 4 5 (by decide)
  rw [← hh,bracket,he]
  norm_num [pay,det,h.left,h.right]
  ring

end J2.TriplePair392
