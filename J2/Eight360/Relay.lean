module

public import J2.Eight360.Pole
public import J2.Poles.SideFace
public import J2.Path.Column
public import J2.Path.Apply
public import J2.OneFortyFour.Column
public import J2.Residue.FirstIndex
public import J2.Residue.LinearWeight

/-! # Coordinate changes on the two adjacent slopes of track 91 -/

@[expose] public section
noncomputable section
namespace J2.Eight360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q H U V T : Plane K} {f g : K[X]} {J z w u a b : K}
    {h i j k l m n d : ℕ} {M L : ℕ → K[X]}
variable {α β c v : K} {B R : Plane K}

abbrev fromP (a : K) (P : Plane K) := MvPolynomial.C a*left P
abbrev fromQ (b : K) (Q : Plane K) := MvPolynomial.C b*right Q

structure Relay (P Q : Plane K) (f : K[X]) (J α β : K) : Prop extends Input P Q where
  fourth : Bound (dir (-1) 4) P 60
  fourth' : Bound (dir (-1) 4) Q 90
  norm : (slice (outerP P) 60).eval 0 = 1
  order : (border (outerP P)).rootMultiplicity 0 = 54
  source : Source (outerP P) (outerQ Q) 60 90 3
  ha : α ≠ 0
  hb : β ≠ 0
  inner : Face 2 3 3 2 27 (fromP α P) (fromQ β Q) f J

theorem mixed_dir (n : ℤ) : mixed n 1 = dir (-1) n := by
  funext i; fin_cases i <;> simp

theorem relay [CharZero K] (g : Routed P Q H z 2 3 90 30 78 27 3 1 3 2 8
    ⟨90,30,[(⟨90,30,4,1,30⟩,[3])]⟩) :
    ∃ U V J α β, Relay U V (GD.unitLeading (col H)) J α β := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  obtain ⟨a,b,J,ha,hb,hf⟩ := s.coordinates
  obtain ⟨c,d,j,hc,hd,ht⟩ := Cover.face_coordinates g.toBranch
  have hw₄ : mixed 4 1 = dir (-1) 4 := mixed_dir 4
  have hw₃ : mixed 3 1 = dir (-1) 3 := mixed_dir 3
  have hv : Face 2 3 30 3 30 (outerP (MvPolynomial.C a*P)) (outerQ (MvPolynomial.C b*Q))
      (GD.unitLeading (col L)) J := by
    unfold outerP outerQ
    rw [reindex_C_mul,reindex_C_mul,← hw₄]
    exact hf
  have h₀ : (GD.unitLeading (col L)).rootMultiplicity 0 = 27 :=
    (GD.unit_order s.col_ne _).trans s.col_zero
  refine ⟨_,_,j,c/a,d/b,input g.centered (by decide) g.leading_left.bound g.leading_right.bound ha hb,
    ?_,?_,unit hv,?_,hv.source,div_ne_zero hc ha,div_ne_zero hd hb,?_⟩
  · rw [← hw₄]; exact s.first.bound.C_mul a
  · rw [← hw₄]; exact s.second.bound.C_mul b
  · rw [hv.first,order_pow hv.monic.ne_zero,h₀]
  unfold fromP fromQ left right
  rw [reindex_C_mul,reindex_C_mul,← mul_assoc,← mul_assoc,← map_mul,← map_mul,
    div_mul_cancel₀ _ ha,div_mul_cancel₀ _ hb,← hw₃]
  exact ht

theorem between (hu : Bound (dir (-1) 4) P m) (hv : Bound (dir (-1) 3) P n)
    (he : (m:ℤ) = n+(↑(1:ℕ):ℤ)*k) :
    Bound (inward 1 1) (reindex (dir (-1) 4) m 1 P) (-(k:ℤ)) ∧
      reindex (inward 1 1) (-(k:ℤ)) 1 (reindex (dir (-1) 4) m 1 P) =
        reindex (dir (-1) 3) n 1 P := by
  have h₁ : Bound (mixed (↑(4:ℕ)) 1) P m := by rw [mixed_dir]; exact hu
  have h₂ : Bound (mixed (↑(3:ℕ)) 1) P n := by rw [mixed_dir]; exact hv
  simpa only [columnAt,mixed_dir,Nat.cast_one,one_mul,Nat.cast_ofNat] using h₁.column_between h₂ rfl he

theorem between_y (h : Relay P Q f J α β) (j : ℕ) :
    Bound (inward 1 1) (y K^j*outerQ Q) (-((81+j:ℕ):ℤ)) ∧
      reindex (inward 1 1) (-((81+j:ℕ):ℤ)) 1 (y K^j*outerQ Q) = y K^j*right Q := by
  obtain ⟨hb,he⟩ := between (m := 90) (n := 9) h.fourth' h.upper' (k := 81) (by decide)
  have ht : -((81+j:ℕ):ℤ) = (j:ℤ)*(inward 1 1) 1+ -(↑(81:ℕ):ℤ) := by
    simp
  rw [ht]
  have hy := (bound_y K (inward 1 1)).pow j
  exact ⟨hy.mul hb,(hy.reindex_mul hb 1).trans (by rw [reindex_ypow,he]; rfl)⟩

end J2.Eight360
