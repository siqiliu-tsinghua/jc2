module

public import J2.TriplePair392.Cells

/-! # Leading coefficient equations -/

@[expose] public section
noncomputable section
namespace J2.TriplePair392
open scoped Classical

variable {K : Type*} [Field K] {x y z u v w r s a b c d t κ η : K}

variable {p q : Row K}

set_option maxHeartbeats 1000000 in
theorem Edge.eq20_1 (h : Edge p q κ η) :
    10*q 11 1 - 14*p 7 1 = 0 := by
  have he : pick 20 1 =
    [((10,0),(11,1)), ((7,1),(14,0))] := by decide +kernel
  have hh := h.high 20 1 (by decide)
  rw [← hh,bracket,he]
  norm_num [pay,det,h.left,h.right]
  ring

set_option maxHeartbeats 1000000 in
theorem Edge.eq17_2 (h : Edge p q κ η) :
    20*q 8 2 - 4*p 7 1*q 11 1 - 28*p 4 2 = 0 := by
  have he : pick 17 2 =
    [((10,0),(8,2)), ((7,1),(11,1)), ((4,2),(14,0))] := by decide +kernel
  have hh := h.high 17 2 (by decide)
  rw [← hh,bracket,he]
  norm_num [pay,det,h.left,h.right]
  ring

set_option maxHeartbeats 1000000 in
theorem Edge.eq14_3 (h : Edge p q κ η) :
    30*q 5 3 + 6*p 7 1*q 8 2 - 18*p 4 2*q 11 1 - 42*p 1 3 = 0 := by
  have he : pick 14 3 =
    [((10,0),(5,3)), ((7,1),(8,2)), ((4,2),(11,1)), ((1,3),(14,0))] := by decide +kernel
  have hh := h.high 14 3 (by decide)
  rw [← hh,bracket,he]
  norm_num [pay,det,h.left,h.right]
  ring

set_option maxHeartbeats 1000000 in
theorem Edge.eq11_4 (h : Edge p q κ η) :
    40*q 2 4 + 16*p 7 1*q 5 3 - 8*p 4 2*q 8 2 - 32*p 1 3*q 11 1 = 0 := by
  have he : pick 11 4 =
    [((10,0),(2,4)), ((7,1),(5,3)), ((4,2),(8,2)), ((1,3),(11,1))] := by decide +kernel
  have hh := h.high 11 4 (by decide)
  rw [← hh,bracket,he]
  norm_num [pay,det,h.left,h.right]
  ring

set_option maxHeartbeats 1000000 in
theorem Edge.eq8_5 (h : Edge p q κ η) :
    26*p 7 1*q 2 4 + 2*p 4 2*q 5 3 - 22*p 1 3*q 8 2 = 0 := by
  have he : pick 8 5 =
    [((7,1),(2,4)), ((4,2),(5,3)), ((1,3),(8,2))] := by decide +kernel
  have hh := h.high 8 5 (by decide)
  rw [← hh,bracket,he]
  norm_num [pay,det,h.left,h.right]
  ring

set_option maxHeartbeats 1000000 in
theorem Edge.eq5_6 (h : Edge p q κ η) :
    12*p 4 2*q 2 4 - 12*p 1 3*q 5 3 = 0 := by
  have he : pick 5 6 =
    [((4,2),(2,4)), ((1,3),(5,3))] := by decide +kernel
  have hh := h.high 5 6 (by decide)
  rw [← hh,bracket,he]
  norm_num [pay,det,h.left,h.right]
  ring

set_option maxHeartbeats 1000000 in
theorem Edge.eq2_7 (h : Edge p q κ η) :
    -2*p 1 3*q 2 4 = κ := by
  have he : pick 2 7 =
    [((1,3),(2,4))] := by decide +kernel
  have hh := h.top
  rw [← hh,bracket,he]
  norm_num [pay,det,h.left,h.right]

variable [CharZero K]

theorem Edge.axis (h : Edge p q κ η) :
    ∃ u : K, u ≠ 0 ∧ p 7 1 = 5*u ∧ q 11 1 = 7*u := by
  have hn : p 1 3 ≠ 0 := by
    intro he
    exact h.nonzero (by rw [← h.eq2_7,he]; ring)
  refine ⟨p 7 1 / 5, div_ne_zero ?_ (by norm_num), by ring, ?_⟩
  · intro he
    have h1 := h.eq20_1
    have h2 := h.eq17_2
    have h3 := h.eq14_3
    have h4 := h.eq11_4
    have h5 := h.eq8_5
    rw [he] at h1 h2 h3 h4 h5
    have z : q 11 1 = 0 := by linear_combination h1 / 10
    rw [z] at h3 h4
    have e : p 1 3 * p 4 2 = 0 := by
      linear_combination -5/140 * h5 + p 4 2 / 420 * h3 - 11*p 1 3 / 280 * h2
    have hh := (mul_eq_zero.mp e).resolve_left hn
    rw [hh] at h4
    exact h.nonzero (by rw [← h.eq2_7]; linear_combination -p 1 3 / 20 * h4)
  · linear_combination h.eq20_1 / 10

end J2.TriplePair392
