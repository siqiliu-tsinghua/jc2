module

public import J2.DoubleSeven.Reach
public import J2.Poles.TripleFourLevel
public import J2.Approx.Power

/-! # The integral axis and the unsplit groups of size eight and sixteen -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ}

abbrev along (P : Plane K) (l : ℕ) := reindex (dir 1 0) l 1 P

structure Axial (P : Plane K) (k l : ℕ) : Prop where
  sum : l+k = 40
  top : Top (dir 1 0) P l
  degree : (border (along P l)).natDegree = k
  start : Starts (rev P) k
  bound : Bound (inward 1 1) (rev P) (-(k:ℤ))

omit [CharZero K] [IsAlgClosed K] in
theorem to_along (h : Bound (dir 1 1) P 40) (he : l+k = 40) :
    reindex (inward 1 1) (-(k:ℤ)) 1 (rev P) = along P l := by
  rw [rev,along,P.as_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [reindex_monomial,reindex_monomial,reindex_monomial,wt_inward,idx_left,idx_right,
    Int.toNat_of_nonneg (sub_nonneg.mpr (h d hd)),wt_dir,wt_dir]
  simp only [one_mul,mul_one,mul_zero]
  congr 4
  omega

theorem Outer.axis_of (h : Outer P Q R f J) (ho : (rim P).rootMultiplicity 0 = k)
    (hs : l+k = 40) (hc : Bound (axis 0) P l) : Axial P k l := by
  have ht : Starts (rev P) k := by
    constructor
    · rw [h.border_rev]; exact h.top.faceCol_ne (by decide)
    rw [h.border_rev,← row_order_zero]
    exact ho
  have hb : Bound (inward 1 1) (rev P) (-(k:ℤ)) := by
    simpa [invert,rev] using inward_of_cap hc hs
  have hb' : Bound (inward (↑(1:ℕ)) (↑(1:ℕ))) (rev P) (-((↑(1:ℕ):ℤ)*k)) := by simpa
  have hf := (h.boundP.reverse_face (ht.top hb') (by decide)).1
  have hd := ht.column_degree (by decide) (by decide) hb'
  norm_num at hf hd
  rw [to_along h.boundP hs] at hd
  rw [show 40 + -(k:ℤ) = l by omega] at hf
  exact ⟨hs,hf,hd,ht,hb⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Axial.column (h : Axial P k l) : border (along P l) = faceCol (dir 1 0) l P :=
  h.top.bound.border_reindex _

theorem Outer.axis_orders (h : Outer P Q R f J) (t : Axial P k l)
    (hl : 8 < l) (z : K) : 8 ∣ (border (along P l)).rootMultiplicity z := by
  rw [t.column]
  have : 8 ∣ (faceCol (dir 1 0) l P).rootMultiplicity z :=
    (h.toData.toFace.outward (z := 0) (by decide) (by decide) (by decide)
      (by rw [h.leftRoot]; decide) (by rw [h.leftRoot]; decide)).2.orders
        (by decide) (by simp; omega) t.top z
  exact this

theorem Outer.axis_single (h : Outer P Q R f J) (t : Axial P k l) (hk : k = 8 ∨ k = 16) :
    ∃ z : K, (border (along P l)).rootMultiplicity z = k := by
  have hs := t.sum
  have hd := t.degree
  rw [t.column] at hd ⊢
  by_contra! hh
  obtain ⟨z,hz,hv⟩ := outer_face_pole (c := 3) h.equation h.jn rfl (by decide)
    (by decide) (by simp; omega) t.top (by omega) (by rw [hd]; exact hh)
  have hu := h.axis_orders t (by omega) z
  rw [t.column] at hu
  have := order_le_degree (faceCol (dir 1 0) l P) z
  specialize hh z
  norm_num at hv
  rcases hk with rfl|rfl
  · omega
  · have he : (faceCol (dir 1 0) l P).rootMultiplicity z = 8 := by omega
    rw [he,show l = 24 by omega] at hv
    norm_num at hv

end J2.DoubleSeven
