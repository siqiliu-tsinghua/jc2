module

public import J2.RationalMinors.Profile

/-! # Choosing either order of the two coordinates at a crossing -/

@[expose] public section
noncomputable section
namespace J2.RationalMinors
open Polynomial Residue Minors
open scoped Classical

variable {K : Type*} [Field K] {P Q U V B H : Plane K} {z : K}
  {r s u b A q D c M k d N e m n w t j p i : ℕ}

private theorem profile {f : K[X]} {a : K} (ha : a ≠ 0) (hr : 0 < r) (hb : 0 < b)
    (hu : 0 < u) (hw : u*b = A) (hg : P.totalDegree = r*(A+b))
    (hy : Bound (axis 1) P ↑(r*b:ℕ)) (hp : Bound (dir (-1) u) P ↑(r*D:ℕ))
    (ht : slice P (r*b) ≠ 0 ∧ (slice P (r*b)).natDegree = r*A ∧
      ∀ z, (slice P (r*b)).rootMultiplicity z = r*f.rootMultiplicity z)
    (hf : f.rootMultiplicity 0 = q) (hl : ∀ z, z ≠ 0 → f.rootMultiplicity z < b)
    {g : K[X]} (hm : g.Monic) (hd : g.natDegree = b)
    (he : border (reindex (dir (-1) u) (↑(r*D:ℕ)) 1 (MvPolynomial.C a*P)) = g^r) :
    Profile (MvPolynomial.C a*P) (reindex (dir (-1) u) (↑(r*D:ℕ)) 1 (MvPolynomial.C a*P))
      (r*b) (r*q) u (r*D) := by
  obtain ⟨hn,hg',ho⟩ := ht
  refine ⟨Nat.mul_pos hr hb,hu,hy.C_mul a,hp.C_mul a,rfl,?_,?_,?_,?_,?_,?_⟩
  · rw [slice_border,he,← show (g^r).natDegree = r*b by rw [natDegree_pow,hd],coeff_natDegree]
    exact (hm.pow _).leadingCoeff
  · rw [slice_scale]; exact mul_ne_zero (C_ne_zero.mpr ha) hn
  · rw [slice_scale,natDegree_mul (C_ne_zero.mpr ha) hn,natDegree_C,zero_add,hg',mul_left_comm u r b,hw]
  · rw [mul_left_comm u r b,hw,← mul_add]
    exact (total_bound hg).C_mul a
  · intro v hv
    rw [slice_scale,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) hn),
      rootMultiplicity_C,zero_add,ho]
    exact Nat.mul_lt_mul_of_pos_left (hl v hv) hr
  rw [slice_scale,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) hn),
    rootMultiplicity_C,zero_add,ho,hf]

variable [CharZero K]

theorem profiles_of_le (h : Branch P Q H z (A+b) r s M b u 1 D c k)
    (hc : Centered P Q r s A b q) (hw : u*b = A) (hq : A ≤ q+b) :
    ∃ (U V : Plane K) (J : K) (R S : Plane K),
      Poles.Face r s D c b U V (GD.unitLeading (col H)) J ∧ Keller R S ∧
      Profile R U (r*b) (r*q) u (r*D) ∧ Profile S V (s*b) (s*q) u (s*D) := by
  obtain ⟨a,f,J,ha,hf,hs⟩ := Cover.face_coordinates h
  have hw' : J2.mixed (↑u) 1 = dir (-1) u := by funext i; fin_cases i <;> simp
  have hp := h.leading_left.bound
  have hv := h.leading_right.bound
  simp only [Nat.cast_one,hw'] at hp hv hs
  rw [← reindex_C_mul,← reindex_C_mul] at hs
  obtain ⟨T,ht⟩ := hc.toNormal.horizontal_data
  have hl (x : K) (hx : x ≠ 0) : (J2.row T).rootMultiplicity x < b := by
    have hh := Cover.two_orders ht.ne hx
    rw [ht.degree,ht.order_zero hc] at hh
    obtain ⟨_,hw₀⟩ := ht.clock
    have hz := hw₀.no_resonance x
    rw [one_mul] at hz
    omega
  refine ⟨_,_,_,_,_,hs,?_,
    profile ha h.degrees.left_pos ht.pos h.edge.up hw h.degrees.left
      (ht.minimal.horizontal ht.left).bound hp ht.top_orders (ht.order_zero hc) hl hs.monic hs.degree hs.first,
    profile hf h.degrees.right_pos ht.pos h.edge.up hw h.degrees.right
      (ht.minimal.horizontal_right ht.right).bound hv ht.right_orders (ht.order_zero hc) hl hs.monic hs.degree hs.second⟩
  obtain ⟨v,hv,hj⟩ := h.minimal.keller
  exact ⟨a*(f*v),mul_ne_zero ha (mul_ne_zero hf hv),
    by rw [jac_C_mul_left,jac_C_mul_right,hj,map_mul,map_mul]⟩

theorem profiles (h : Branch P Q H z (A+b) r s M b u 1 D c k)
    (hc : Centered P Q r s A b q) (hw : u*b = A) (hq : A < q+b) :
    ∃ (U V : Plane K) (J : K) (R S : Plane K),
      Poles.Face r s D c b U V (GD.unitLeading (col H)) J ∧ Keller R S ∧
      Profile R U (r*b) (r*q) u (r*D) ∧ Profile S V (s*b) (s*q) u (s*D) :=
  profiles_of_le h hc hw hq.le

end J2.RationalMinors
