module

public import J2.TriplePair392.Cells

/-! # Third coefficient equations -/

@[expose] public section
noncomputable section
namespace J2.TriplePair392
open scoped Classical

variable {K : Type*} [Field K] {x y z u v w r s a b c d t κ η : K}

variable {p q : Row K}

set_option maxHeartbeats 1000000 in
theorem Edge.eq14_1 (h : Edge p q κ η) :
    10*q 5 1 + 8*p 8 0*q 7 1 + 22*p 7 (-1)*q 8 2 - 8*p 7 1*q 8 0 + 6*p 6 0*q 9 1
        - 10*p 5 1*q 10 0 + 4*p 4 0*q 11 1 - 26*p 4 2*q 11 (-1) - 12*p 3 1*q 12 0
        - 14*p 1 1 = 0 := by
  have he : pick 14 1 =
    [((10,0),(5,1)), ((8,0),(7,1)), ((7,-1),(8,2)), ((7,1),(8,0)), ((6,0),(9,1)),
     ((5,1),(10,0)), ((4,0),(11,1)), ((4,2),(11,-1)), ((3,1),(12,0)), ((1,1),(14,0))] := by decide +kernel
  have hh := h.high 14 1 (by decide)
  rw [← hh,bracket,he]
  norm_num [pay,det,h.left,h.right]
  ring

set_option maxHeartbeats 1000000 in
theorem Edge.eq11_2 (h : Edge p q κ η) :
    20*q 2 2 + 16*p 8 0*q 4 2 + 26*p 7 (-1)*q 5 3 + 2*p 7 1*q 5 1 + 12*p 6 0*q 6 2
        - 2*p 5 1*q 7 1 + 8*p 4 0*q 8 2 - 16*p 4 2*q 8 0 - 6*p 3 1*q 9 1
        - 20*p 2 2*q 10 0 - 10*p 1 1*q 11 1 - 34*p 1 3*q 11 (-1) - 24*p 0 2*q 12 0 = 0 := by
  have he : pick 11 2 =
    [((10,0),(2,2)), ((8,0),(4,2)), ((7,-1),(5,3)), ((7,1),(5,1)), ((6,0),(6,2)),
     ((5,1),(7,1)), ((4,0),(8,2)), ((4,2),(8,0)), ((3,1),(9,1)), ((2,2),(10,0)),
     ((1,1),(11,1)), ((1,3),(11,-1)), ((0,2),(12,0))] := by decide +kernel
  have hh := h.high 11 2 (by decide)
  rw [← hh,bracket,he]
  norm_num [pay,det,h.left,h.right]
  ring

set_option maxHeartbeats 1000000 in
theorem Edge.eq8_3 (h : Edge p q κ η) :
    24*p 8 0*q 1 3 + 30*p 7 (-1)*q 2 4 + 12*p 7 1*q 2 2 + 18*p 6 0*q 3 3 + 6*p 5 1*q 4 2
        + 12*p 4 0*q 5 3 - 6*p 4 2*q 5 1 - 12*p 2 2*q 7 1 - 6*p 1 1*q 8 2
        - 24*p 1 3*q 8 0 - 18*p 0 2*q 9 1 = 0 := by
  have he : pick 8 3 =
    [((8,0),(1,3)), ((7,-1),(2,4)), ((7,1),(2,2)), ((6,0),(3,3)), ((5,1),(4,2)),
     ((4,0),(5,3)), ((4,2),(5,1)), ((3,1),(6,2)), ((2,2),(7,1)), ((1,1),(8,2)),
     ((1,3),(8,0)), ((0,2),(9,1))] := by decide +kernel
  have hh := h.high 8 3 (by decide)
  rw [← hh,bracket,he]
  norm_num [pay,det,h.left,h.right]
  ring

set_option maxHeartbeats 1000000 in
theorem Edge.eq5_4 (h : Edge p q κ η) :
    24*p 6 0*q 0 4 + 14*p 5 1*q 1 3 + 16*p 4 0*q 2 4 + 4*p 4 2*q 2 2 + 6*p 3 1*q 3 3
        - 4*p 2 2*q 4 2 - 2*p 1 1*q 5 3 - 14*p 1 3*q 5 1 - 12*p 0 2*q 6 2 = 0 := by
  have he : pick 5 4 =
    [((6,0),(0,4)), ((5,1),(1,3)), ((4,0),(2,4)), ((4,2),(2,2)), ((3,1),(3,3)),
     ((2,2),(4,2)), ((1,1),(5,3)), ((1,3),(5,1)), ((0,2),(6,2))] := by decide +kernel
  have hh := h.high 5 4 (by decide)
  rw [← hh,bracket,he]
  norm_num [pay,det,h.left,h.right]
  ring

set_option maxHeartbeats 1000000 in
theorem Edge.eq2_5 (h : Edge p q κ η) :
    12*p 3 1*q 0 4 + 4*p 2 2*q 1 3 + 2*p 1 1*q 2 4 - 4*p 1 3*q 2 2 - 6*p 0 2*q 3 3 = η := by
  have he : pick 2 5 =
    [((3,1),(0,4)), ((2,2),(1,3)), ((1,1),(2,4)), ((1,3),(2,2)), ((0,2),(3,3))] := by decide +kernel
  have hh := h.third
  rw [← hh,bracket,he]
  norm_num [pay,det,h.left,h.right]
  ring

end J2.TriplePair392
