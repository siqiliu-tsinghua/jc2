module

public import J2.Sixteen.Column

/-! # Isolate the first residue and the quadratic test at the sixteenfold center -/

@[expose] public section
noncomputable section
namespace J2.Sixteen
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}
    {b : K} {a d e k n m N : ℕ}

theorem Column.only (h : Column P Q R f J b) (hi : i ≤ 24) (hn : 104 < N)
    (hs : PowerSource P G 40 60 4) (hv : AtIndex P G 40 N i v) :
    Value P G 32 N i v := by
  have hx : border P = C 1*((X-C 0)^32*(X-C b)^8) := by
    simpa only [map_zero,sub_zero,expand_one] using h.rim
  have hh := hv.only (k := 32) (l := 8) (by decide) (by decide)
    (by omega) one_ne_zero (Ne.symm h.other) hx hs (by decide) (by omega)
  simpa [center] using hh

theorem Column.first_value (h : Column P Q R f J b) :
    Value P Q 32 512 21 (entry R 21 39) :=
  h.only (by decide) (by decide) h.source.single ⟨_,_,h.table.forward _,rfl⟩

def weight (a : K) : Plane K := (y K-MvPolynomial.C a*x K)^2

theorem Column.second_value (h : Column P Q R f J b)
    (hu : Level (dir 1 1) P 40) (u : K) :
    Value P (weight u*Q) 32 512 24 0 := by
  have hv := h.parent.second hu
  have hw : Bound (dir 1 1) (weight u) 2 := by
    have hl : Bound (dir 1 1) (y K-MvPolynomial.C u*x K) 1 :=
      (bound_y K _).sub ((bound_x K _).C_mul _)
    exact hl.pow 2
  have hb : Bound (dir 1 1) (weight u*Q) ((62:ℕ)*(↑(1:ℕ):ℤ)) := hw.mul hv
  obtain ⟨T,ht⟩ := table h.table.monic (by decide) (by decide : 0 < 1) hu hb
  refine h.only (by decide) (by decide) (h.source.multiple _) ⟨_,_,ht.forward _,?_⟩
  by_contra hn
  have hh := ht.numerator _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right] at hh
  norm_num at hh

end J2.Sixteen
