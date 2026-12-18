module

public import J2.Small360.Origin

/-! # Reading the distinguished ray directly from the two adjacent sides -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial Poles Residue
open scoped Classical

open Cluster Opposite
variable {K : Type*} [Field K] {P Q U V H T : Plane K} {z J : K} {f L : K[X]}
    {a b d e k m n i v M B D c r s : ℕ}
variable {u l A : ℕ} {α β : K}

theorem gap (h : Bound (mixed u v) P (↑(r*D:ℕ)))
    (h' : Bound (mixed 5 1) P (↑(r*5:ℕ))) (α : K)
    (hu : u = v*5+a) (hd : D = v*5+a*m) :
    let U := MvPolynomial.C α*reindex (mixed u v) (↑(r*D:ℕ)) 1 P
    Bound (inward a 1) U (-((a:ℤ)*(r*m:ℕ))) ∧
      focus a 1 (r*m) U =
        MvPolynomial.C α*ramify v (reindex (mixed 5 1) (↑(r*5:ℕ)) 1 P) := by
  obtain ⟨h₁,h₂⟩ := Bound.ramified_gap (m := r*m) (d := a) h h'
    (by rw [hd]; ring) hu
  refine ⟨by simpa only [Nat.cast_one] using h₁.C_mul α,?_⟩
  rw [focus,reindex_C_mul]
  simpa only [Nat.cast_one,Nat.cast_ofNat] using congrArg (MvPolynomial.C α * ·) h₂

theorem connect (g : Branch P Q H z n 2 3 M m 5 1 5 4 k)
    (s' : PositiveSide P Q T 2 3 n A B M m u v l D c)
    (p : Face 2 3 D c B
      (MvPolynomial.C α*reindex (mixed u v) (↑(2*D:ℕ)) 1 P)
      (MvPolynomial.C β*reindex (mixed u v) (↑(3*D:ℕ)) 1 Q)
      (GD.unitLeading (col T)) J) (ha : α ≠ 0)
    (hu : u = v*5+a) (hd : Cut 2 3 D c m a 1 (5*v) (4*v))
    (hh : D < c*m) (hm : 3 < m)
    (hz : (GD.unitLeading (col H)).rootMultiplicity 0 = 1)
    (ht : ∀ t : K, (GD.unitLeading (col H)).rootMultiplicity t ≤ 3) :
    Origin (MvPolynomial.C α*reindex (mixed u v) (↑(2*D:ℕ)) 1 P)
      (MvPolynomial.C β*reindex (mixed u v) (↑(3*D:ℕ)) 1 Q) D c m a v := by
  have hw := hd.weight
  have he : D = v*5+a*m := by omega
  obtain ⟨hU,hf⟩ := gap s'.first.bound g.leading_left.bound α hu he
  obtain ⟨hV,_⟩ := gap s'.second.bound g.leading_right.bound β hu he
  obtain ⟨x,_,hx,_,hp,_⟩ := g.powers
  have ho : (GD.unitLeading (col T)).rootMultiplicity 0 = m := by
    rw [GD.unit_order s'.col_ne,s'.col_zero]
  have hn : col H ≠ 0 := fun h => by have := g.col_degree; rw [h,natDegree_zero] at this; omega
  have hh' := congrArg border hf
  rw [focus,Nat.cast_one,hU.border_reindex,map_mul (border : Plane K →ₐ[K] K[X]),border_C,border_ramify s'.vp'] at hh'
  have hp' := g.leading_left.bound.border_reindex 1
  rw [hp] at hp'
  simp only [Nat.cast_ofNat,Nat.cast_one] at hp'
  rw [hp'] at hh'
  change col (front (MvPolynomial.C α*reindex (mixed u v) (↑(2*D:ℕ)) 1 P) (2*m) a 1) =
    C α*col (MvPolynomial.C x*H^2) at hh'
  rw [map_mul,col_C,map_pow,← mul_assoc,← map_mul] at hh'
  refine ⟨p.at_zero ho hh,hd,hU,hV,?_,?_,?_⟩
  · rw [hh',order_square (mul_ne_zero ha hx) hn,← GD.unit_order hn,hz]
  · rw [hh',natDegree_C_mul (mul_ne_zero ha hx),natDegree_pow,g.col_degree,mul_comm]
  · intro t
    rw [hh',order_square (mul_ne_zero ha hx) hn,← GD.unit_order hn]
    have := ht t
    omega

end J2.Small360
