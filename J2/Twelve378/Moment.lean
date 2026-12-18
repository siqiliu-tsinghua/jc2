module

public import J2.Twelve378.Lower
public import J2.Residue.Passage
public import J2.Residue.Select
public import J2.Residue.ScaleZero
public import J2.Residue.Shifts

/-! # A missing residue at index 45 -/

@[expose] public section
noncomputable section
namespace J2.Twelve378
open Polynomial Poles Residue
open scoped Classical

open Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H U V R : Plane K} {f g L : K[X]}
    {a b z t u v J α β : K} {i j k l e m n N : ℕ}

theorem Base.missing (h : Base P Q f J) (hp : Level (dir 1 3) P 42) :
    Value P Q 24 384 45 0 := by
  have hq : Level (dir 1 3) Q 63 := by
    obtain ⟨b,hb⟩ := top_exists (dir 1 3)
      (show Q ≠ 0 from fun hz => pow_ne_zero 3 h.monic.ne_zero (by rw [← h.second,hz,map_zero]))
    have ht := top_of_mem hp h.vertex (by simp [wt_idx])
    have he := h.outer.1 (by decide) (by decide) ht hb
    rw [dir_zero,dir_one] at he
    apply hb.bound.mono
    rw [dir_one]
    omega
  have h₁ : Bound (dir 1 (↑(3:ℕ))) P (↑(42:ℕ)*↑(3:ℕ)) := hp
  have hd : (f^2).natDegree = 42 := by rw [natDegree_pow,h.degree]
  obtain ⟨R,ht⟩ := table (n := 63) ⟨h₁.axis_of_level (by decide),
    by rw [h₁.slice_corner,h.first,← hd,coeff_natDegree,(h.monic.pow 2).leadingCoeff,map_one]⟩
    (by decide) (by decide) h₁ hq
  have he : entry R 45 (42-1) = 0 := ht.gap (by decide) h.source (by decide)
    (E' := 42) (F' := 63) (by decide) (by decide) (by decide) (u := 21) rfl (by decide)
  rw [← he]
  apply (ht.forward 384).select_zero (by rw [h.first,order_pow h.monic.ne_zero,h.mark])
    (by decide) (by decide) (by decide) h.source
  intro t hn _
  have := h.light hn
  rw [h.first,order_pow h.monic.ne_zero]
  constructor <;> omega

omit [IsAlgClosed K] in
theorem Opening.child (s : Opening P Q U V H L i j e k) (hv : Value P Q 24 384 45 0)
    (hn : n + i*36 = j*45+i*23) :
    ∃ α β J : K, Face 2 3 6 e 12 (MvPolynomial.C α*focus i j 24 U)
        (MvPolynomial.C β*focus i j 36 V) (GD.unitLeading (col H)) J ∧
      AtIndex (MvPolynomial.C α*focus i j 24 U) (MvPolynomial.C β*focus i j 36 V) 24 160 n 0 := by
  obtain ⟨α,β,J,ha,_,hg⟩ := normalized_child s.chart s.tie s.cut s.split
  have hc := (hv.shifts (by decide) s.path).next (by decide) s.tie.ap s.tie.bp
    s.tie.first s.tie.second hn (M := 160) (by rcases s.options with ho|ho <;> omega)
  exact ⟨α,β,J,hg,hc.scale_zero ha β⟩

end J2.Twelve378
