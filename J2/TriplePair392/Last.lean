module

public import J2.TriplePair392.Cells

/-! # Remaining coefficient equations -/

@[expose] public section
noncomputable section
namespace J2.TriplePair392
open scoped Classical

variable {K : Type*} [Field K] {x y z u v w r s a b c d t κ η : K}

variable {p q : Row K}

set_option maxHeartbeats 1000000 in
theorem Edge.eq12_1 (h : Edge p q κ η) :
    10*q 3 1 + 8*p 8 0*q 5 1 + 20*p 7 (-1)*q 6 2 - 6*p 7 1*q 6 0 + 6*p 6 0*q 7 1
        + 18*p 5 (-1)*q 8 2 - 8*p 5 1*q 8 0 + 4*p 4 0*q 9 1 - 22*p 4 2*q 9 (-1)
        - 10*p 3 1*q 10 0 + 2*p 2 0*q 11 1 - 24*p 2 2*q 11 (-1) - 12*p 1 1*q 12 0 = 0 := by
  have he : pick 12 1 =
    [((10,0),(3,1)), ((8,0),(5,1)), ((7,-1),(6,2)), ((7,1),(6,0)), ((6,0),(7,1)),
     ((5,-1),(8,2)), ((5,1),(8,0)), ((4,0),(9,1)), ((4,2),(9,-1)), ((3,1),(10,0)),
     ((2,0),(11,1)), ((2,2),(11,-1)), ((1,1),(12,0))] := by decide +kernel
  have hh := h.high 12 1 (by decide)
  rw [← hh,bracket,he]
  norm_num [pay,det,h.left,h.right]
  ring

set_option maxHeartbeats 1000000 in
theorem Edge.eq10_1 (h : Edge p q κ η) :
    10*q 1 1 + 8*p 8 0*q 3 1 + 18*p 7 (-1)*q 4 2 - 4*p 7 1*q 4 0 + 6*p 6 0*q 5 1
        + 16*p 5 (-1)*q 6 2 - 6*p 5 1*q 6 0 + 4*p 4 0*q 7 1 - 18*p 4 2*q 7 (-1)
        + 14*p 3 (-1)*q 8 2 - 8*p 3 1*q 8 0 + 2*p 2 0*q 9 1 - 20*p 2 2*q 9 (-1)
        - 10*p 1 1*q 10 0 - 22*p 0 2*q 11 (-1) = 0 := by
  have he : pick 10 1 =
    [((10,0),(1,1)), ((8,0),(3,1)), ((7,-1),(4,2)), ((7,1),(4,0)), ((6,0),(5,1)),
     ((5,-1),(6,2)), ((5,1),(6,0)), ((4,0),(7,1)), ((4,2),(7,-1)), ((3,-1),(8,2)),
     ((3,1),(8,0)), ((2,0),(9,1)), ((2,2),(9,-1)), ((1,1),(10,0)), ((0,0),(11,1)),
     ((0,2),(11,-1))] := by decide +kernel
  have hh := h.high 10 1 (by decide)
  rw [← hh,bracket,he]
  norm_num [pay,det,h.left,h.right]
  ring

set_option maxHeartbeats 1000000 in
theorem Edge.eq9_2 (h : Edge p q κ η) :
    20*q 0 2 + 16*p 8 0*q 2 2 + 24*p 7 (-1)*q 3 3 + 4*p 7 1*q 3 1 + 12*p 6 0*q 4 2
        + 20*p 5 (-1)*q 5 3 + 8*p 4 0*q 6 2 - 12*p 4 2*q 6 0 - 4*p 3 1*q 7 1
        + 4*p 2 0*q 8 2 - 16*p 2 2*q 8 0 - 8*p 1 1*q 9 1 - 28*p 1 3*q 9 (-1)
        - 20*p 0 2*q 10 0 = 0 := by
  have he : pick 9 2 =
    [((10,0),(0,2)), ((8,0),(2,2)), ((7,-1),(3,3)), ((7,1),(3,1)), ((6,0),(4,2)),
     ((5,-1),(5,3)), ((5,1),(5,1)), ((4,0),(6,2)), ((4,2),(6,0)), ((3,1),(7,1)),
     ((2,0),(8,2)), ((2,2),(8,0)), ((1,1),(9,1)), ((1,3),(9,-1)), ((0,2),(10,0))] := by decide +kernel
  have hh := h.high 9 2 (by decide)
  rw [← hh,bracket,he]
  norm_num [pay,det,h.left,h.right]
  ring

end J2.TriplePair392
