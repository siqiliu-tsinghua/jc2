module

public import J2.Broad.Turn

/-! # The common power difference starts at index at least twenty on the outer face -/

@[expose] public section
noncomputable section
namespace J2.Broad
open Polynomial Residue CommonRow TwoRoots

variable {K : Type*} [Field K] {P Q U V T W H : Plane K}
    {f g p q : K[X]} {z J u L v c : K} {i j k d e n a b m : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

structure Outer (P Q : Plane K) : Prop where
  left : Starts P 6
  right : Starts Q 9
  degree : (border P).natDegree = 12
  source : ∃ J : K, J ≠ 0 ∧ First (localJac 12 18 P Q) 23 (C J*X)

theorem outer {s : Coords K} (h : Eighteen.Wide P Q s J) {t : K} (ht : t ≠ 0) :
    Outer (MvPolynomial.C t*turn 6 P) (MvPolynomial.C t*turn 9 Q) := by
  obtain ⟨hp,hd⟩ := turned h.small (n := 6) rfl
  obtain ⟨hq,_⟩ := turned h.big (n := 9) rfl
  exact ⟨hp.C_mul ht,hq.C_mul ht,by rw [map_mul,border_C,natDegree_C_mul ht,hd],
    _,mul_ne_zero (mul_ne_zero ht ht) h.jn,scaled h ht⟩

theorem back {t : K} (h : Bound (dir (-1) 1) P ↑n) :
    zoom 1 1 (MvPolynomial.C t*turn n P) = x K^n*(MvPolynomial.C t*P) := by
  rw [map_mul,show zoom 1 1 (MvPolynomial.C t) = MvPolynomial.C t by simp [zoom],
    recover h,mul_left_comm]

variable [CharZero K]

/-- The point (0,6) on the outer face constrains the order of every
term strictly below the new source. -/
theorem Outer.order (h : Outer P Q) (e : Expansion 2 3 F) (hr : First (F 6 P Q) i f)
    (hi : i < 23) : 2*f.natTrailingDegree + i = 36 := by
  obtain ⟨J,_,hj⟩ := h.source
  have hs := e.leadingJac (D := 6) (by decide) (by decide) h.right.ne hj
  have hp := layer_border (P := P) rfl h.left.ne 12
  have hh := hp.rel (hr.layer 36) (hs.layer _) (by omega)
  have he := hh.orders (by decide) h.left.ne hr.ne (by rw [h.degree];decide) 0
  rw [row_order_zero,row_order_zero,h.left.ord] at he
  omega

theorem outer_gap {s : Coords K} (h : Eighteen.Wide P Q s J) :
    ∃ (U V : Plane K), ∃ F i f, Outer U V ∧ Expansion 2 3 F ∧ First (F 6 U V) i f ∧ 20 ≤ i := by
  obtain ⟨t,_,F,g,ht,e,hr,_⟩ := select h
  have u := outer h ht
  obtain ⟨J,_,hj⟩ := u.source
  have hs := e.leadingJac (D := 6) (by decide) (by decide) u.right.ne hj
  have hn : F 6 (MvPolynomial.C t*turn 6 P) (MvPolynomial.C t*turn 9 Q) ≠ 0 := by
    intro he
    exact hs.nonzero (by simp [he,localJac,radial])
  obtain ⟨i,f,hi⟩ := First.exists_of_ne hn
  refine ⟨_,_,_,_,_,u,e,hi,?_⟩
  have hv := e.zoom (a := 1) (b := 1) (m := 3) (d := 3) (D := 6) (by decide)
    (back (t := t) (n := 6) h.small.side) (back (t := t) (n := 9) h.big.side)
  have hh := (hi.compare (by decide : 0 < 1) hv hr).2
  by_contra! hl
  have he := u.order e hi (by omega)
  omega

end J2.Broad
