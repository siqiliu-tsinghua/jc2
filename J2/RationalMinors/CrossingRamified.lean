module

public import J2.RationalMinors.Ramified
public import J2.RationalMinors.Crossing
public import J2.Cover.Full
public import J2.Path.Witness
public import J2.Transfer.Infinity
public import J2.Residue.Single

/-! # Principal minor bounds on a ramified crossing with additional light horizontal roots -/

@[expose] public section
noncomputable section
namespace J2.RationalMinors
open Polynomial Residue Minors
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H : Plane K} {z : K} {r s u v j b A q D c M k d N e : ℕ}

/-- The origin contributes horizontal mass q. All the other horizontal roots
are light, so the order of every leading principal minor has a common bound. -/
theorem crossing_ramified {W : Plane K → Plane K → Prop} (h : Branch P Q H z (A+b) r s M b u v D c k)
    (hc : Centered P Q r s A b q) (hv₀ : 0 < v) (hj : 0 < j) (hw : j*b = A) (hq : A < q+b)
    (he : r*D+e = s*D) (hN : 0 < N) (d : ℕ)
    (hW : ∀ a f : K, W (MvPolynomial.C a*reindex (J2.mixed u v) (↑(r*D:ℕ)) 1 P)
      (MvPolynomial.C f*reindex (J2.mixed u v) (↑(s*D:ℕ)) 1 Q)) :
    ∃ (U V : Plane K) (J : K) (B : Plane K) (L : ℕ → K[X]),
      Poles.Face r s D c b U V (GD.unitLeading (col H)) J ∧
      Minors.Table U V B (r*b) N d L ∧ border B = border U ∧
      Cap (r*b) (v*(r*q)) u e N d L ∧ W U V := by
  obtain ⟨a,f,J,ha,hf,hs⟩ := Cover.face_coordinates h
  have hw' : J2.mixed (↑u) v = dir (-(v:ℤ)) u := by funext i; fin_cases i <;> simp
  have hp := h.leading_left.bound.C_mul a
  have hv := h.leading_right.bound.C_mul f
  simp only [hw'] at hp hv hs
  rw [← reindex_C_mul,← reindex_C_mul] at hs
  obtain ⟨T,ht⟩ := hc.toNormal.horizontal_data
  obtain ⟨hn,hd,ho⟩ := ht.top_orders
  have hy := (ht.minimal.horizontal ht.left).bound.C_mul a
  have hm := Nat.mul_pos h.degrees.left_pos ht.pos
  have hu : (slice (reindex (dir (-(v:ℤ)) u) (↑(r*D:ℕ)) 1 (MvPolynomial.C a*P))
      (r*b)).eval 0 = 1 := by
    rw [slice_border,hs.first,← show ((GD.unitLeading (col H))^r).natDegree = r*b by
      rw [natDegree_pow,hs.degree],coeff_natDegree]
    exact (hs.monic.pow _).leadingCoeff
  obtain ⟨B,L,t,hb⟩ := local_table (reindex_y _ hy) hm hu
    (reindex (dir (-(v:ℤ)) u) (↑(s*D:ℕ)) 1 (MvPolynomial.C f*Q)) hN d
  refine ⟨_,_,_,_,_,hs,t,hb,?_,?_⟩
  case refine_2 =>
    rw [reindex_C_mul,reindex_C_mul,← hw']
    exact hW a f
  refine cap_ramified (k := j) hv₀ ?_ hy hm hp hv hu ?_ ?_ hj (total_bound h.degrees.left |>.C_mul a)
    ?_ ?_ ?_ he t hb
  · obtain ⟨v,hv,hj⟩ := h.minimal.keller
    exact ⟨a*(f*v),mul_ne_zero ha (mul_ne_zero hf hv),
      by rw [jac_C_mul_left,jac_C_mul_right,hj,map_mul,map_mul]⟩
  · rw [slice_scale]; exact mul_ne_zero (C_ne_zero.mpr ha) hn
  · rw [slice_scale,natDegree_mul (C_ne_zero.mpr ha) hn,natDegree_C,zero_add,hd,
      mul_left_comm j r b,hw]
  · rw [mul_left_comm j r b,hw,mul_add]
  · intro v hne
    rw [slice_scale,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) hn),
      rootMultiplicity_C,zero_add,ho]
    have hh := Cover.two_orders ht.ne hne
    rw [ht.degree,ht.order_zero hc] at hh
    exact Nat.mul_lt_mul_of_pos_left (by omega) h.degrees.left_pos
  rw [slice_scale,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) hn),
    rootMultiplicity_C,zero_add,ho,ht.order_zero hc]

end J2.RationalMinors
