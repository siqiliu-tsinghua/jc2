module

public import J2.Split360.Seven
public import J2.Residue.LinearWeight

/-! # Pole estimates at either of the two order-35 places -/

@[expose] public section
noncomputable section
namespace J2.Split360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w e x₀ y₀ J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}

theorem pole (h : Branch P Q H z 90 3 4 35 15 5 2 5 3 7)
    (hy : Top (axis 1) Q (↑(60:ℕ))) (hr : Fraction Q (y K^j*P^2) 60 A R)
    (hd : A*slice Q 60 ≠ 0) :
    (j = 1 → slice R 59 ≠ 0) ∧
    (slice R 59 ≠ 0 → 2*(A*slice Q 60).rootMultiplicity 0+10 ≤
      2*(slice R 59).rootMultiplicity 0+(j*5+15)) := by
  obtain ⟨p,q,J,hp,hq,hf⟩ := Cover.face_coordinates h
  have ht : (slice (MvPolynomial.C q*reindex (mixed ↑(5:ℕ) ↑(2:ℕ)) (↑(4*5:ℕ)) 1 Q) 60).eval 0 = 1 := by
    rw [slice_border,hf.second,← (show ((GD.unitLeading (col H))^4).natDegree = 60 by
      rw [Polynomial.natDegree_pow,hf.degree]),Polynomial.coeff_natDegree,
        (hf.monic.pow 4).leadingCoeff]
  have hw := (bound_y K (mixed ↑(5:ℕ) ↑(2:ℕ))).pow j
  have hx := h.leading_left.bound.pow 2
  have hw' : Bound (mixed ↑(5:ℕ) ↑(2:ℕ)) (y K^j*P^2) (↑(j*5+30:ℕ)) := by
    rw [Nat.cast_add,Nat.cast_mul]
    exact hw.mul hx
  obtain ⟨T,W,hw₀,hh,he⟩ := hr.cover hy (by decide) (by decide : 0 < 2) h.leading_right.bound
    hw' hq (pow_ne_zero 2 hp) (by omega : j*5+30+5 = 4*5+(j*5+15))
    (by decide : 0 < 100) (ht.trans_ne one_ne_zero)
  rw [ht,map_one,one_mul] at hh
  have hy' := reindex_ypow K (mixed ↑(5:ℕ) ↑(2:ℕ)) j
  have heq : (↑(j*5+30:ℕ):ℤ) = j*mixed ↑(5:ℕ) ↑(2:ℕ) 1 + (↑(2:ℕ):ℤ)*↑(3*5:ℕ) := by
    rw [Nat.cast_add,Nat.cast_mul j]; rfl
  rw [heq,hw.reindex_mul hx,hy',h.leading_left.bound.reindex_pow,
    map_pow,mul_left_comm (MvPolynomial.C p^2),← mul_pow] at hw₀
  obtain ⟨a,ha,ho,hl⟩ := Cover.orbit h
  obtain ⟨h₀,h₁⟩ := Cover.positive_zero h
  have hm (t : K) : (GD.unitLeading (col H)).rootMultiplicity t ≤ 1 ∨
      (GD.unitLeading (col H)).rootMultiplicity t = 7 := by
    by_cases ht : t = 0
    · subst t; omega
    by_cases hh : t^2 = a^2
    · exact .inr (ho t hh)
    have := hl t ht hh
    omega
  have hearly : X^10 ∣ slice W 59 := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [slice_coeff]
    exact weighted hf hm hi ⟨_,_,hw₀,rfl⟩
  refine ⟨?_,fun hn => limit he hd hn hearly⟩
  rintro rfl
  rw [pow_one] at hw₀
  suffices (slice W 59).coeff 10 ≠ 0 from (he.ramified_order (by decide) hd
    (by decide) hearly this).1
  rw [slice_coeff]
  intro hv
  have hs := Cover.from_mixed h.edge.pos h.leading_right.bound q
  have hc := ((Cover.from_mixed h.edge.pos h.leading_left.bound p).pow 2).weight h.edge.pos 1
  rw [pow_one] at hc
  refine TwoForty.two_seven hf border_y hw₀ hh.symm hv hs ?_ ha ho hl h₀ (by omega)
  intro t ht'
  have hv' : t^35 = t^29 := by
    rw [show 35 = 29+2*3 by decide,pow_add,pow_mul,ht',one_pow,mul_one]
  rw [← hv']
  exact hc t ht'

end J2.Split360
