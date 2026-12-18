module

public import J2.RationalMinors.Cap
public import J2.Cover.Full
public import J2.Path.Witness
public import J2.Transfer.Infinity
public import J2.Residue.Single

/-! # Principal minor bounds on a crossing with additional light horizontal roots -/

@[expose] public section
noncomputable section
namespace J2.RationalMinors
open Polynomial Residue Minors
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H : Plane K} {z : K} {r s u b A q D c M k d N e : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem local_table {m : ℕ} (hp : Bound (axis 1) P m) (hm : 0 < m)
    (hu : (slice P m).eval 0 = 1) (Q : Plane K) (hN : 0 < N) (d : ℕ) :
    ∃ B L, Minors.Table P Q B m N d L ∧ border B = border P := by
  have hn : slice P m ≠ 0 := by intro h; rw [h,eval_zero] at hu; exact zero_ne_one hu
  obtain ⟨_,_,_,t⟩ := rows (Q := Q) hp hm hn d
  obtain ⟨B,L,h,hb,_⟩ := t.jet hp hm (by rw [hu]; exact one_ne_zero) hN
  exact ⟨B,L,h,by rw [hu,map_one,one_mul] at hb; exact hb.symm⟩

/-- The origin contributes horizontal mass q. All the other horizontal roots
are light, so the order of every leading principal minor has a common bound. -/
theorem crossing_keep {W : Plane K → Plane K → Prop} (h : Branch P Q H z (A+b) r s M b u 1 D c k)
    (hc : Centered P Q r s A b q) (hw : u*b = A) (hq : A < q+b)
    (he : r*D+e = s*D) (hN : 0 < N) (d : ℕ)
    (hW : ∀ a f : K, W (MvPolynomial.C a*reindex (J2.mixed u 1) (↑(r*D:ℕ)) 1 P)
      (MvPolynomial.C f*reindex (J2.mixed u 1) (↑(s*D:ℕ)) 1 Q)) :
    ∃ (U V : Plane K) (J : K) (B : Plane K) (L : ℕ → K[X]),
      Poles.Face r s D c b U V (GD.unitLeading (col H)) J ∧
      Minors.Table U V B (r*b) N d L ∧ border B = border U ∧
      Cap (r*b) (r*q) u e N d L ∧ W U V := by
  obtain ⟨a,f,J,ha,hf,hs⟩ := Cover.face_coordinates h
  have hw' : J2.mixed (↑u) 1 = dir (-1) u := by funext i; fin_cases i <;> simp
  have hp := h.leading_left.bound.C_mul a
  have hv := h.leading_right.bound.C_mul f
  simp only [Nat.cast_one,hw'] at hp hv hs
  rw [← reindex_C_mul,← reindex_C_mul] at hs
  obtain ⟨T,ht⟩ := hc.toNormal.horizontal_data
  obtain ⟨hn,hd,ho⟩ := ht.top_orders
  have hy := (ht.minimal.horizontal ht.left).bound.C_mul a
  have hm := Nat.mul_pos h.degrees.left_pos ht.pos
  have hu : (slice (reindex (dir (-1) u) (↑(r*D:ℕ)) 1 (MvPolynomial.C a*P))
      (r*b)).eval 0 = 1 := by
    rw [slice_border,hs.first,← show ((GD.unitLeading (col H))^r).natDegree = r*b by
      rw [natDegree_pow,hs.degree],coeff_natDegree]
    exact (hs.monic.pow _).leadingCoeff
  obtain ⟨B,L,t,hb⟩ := local_table (reindex_y _ hy) hm hu
    (reindex (dir (-1) u) (↑(s*D:ℕ)) 1 (MvPolynomial.C f*Q)) hN d
  refine ⟨_,_,_,_,_,hs,t,hb,?_,?_⟩
  case refine_2 =>
    rw [reindex_C_mul,reindex_C_mul,← hw']
    exact hW a f
  refine cap ?_ hy hm hp hv hu ?_ ?_ h.edge.up (total_bound h.degrees.left |>.C_mul a)
    ?_ ?_ ?_ he t hb
  · obtain ⟨v,hv,hj⟩ := h.minimal.keller
    exact ⟨a*(f*v),mul_ne_zero ha (mul_ne_zero hf hv),
      by rw [jac_C_mul_left,jac_C_mul_right,hj,map_mul,map_mul]⟩
  · rw [slice_scale]; exact mul_ne_zero (C_ne_zero.mpr ha) hn
  · rw [slice_scale,natDegree_mul (C_ne_zero.mpr ha) hn,natDegree_C,zero_add,hd,
      mul_left_comm u r b,hw]
  · rw [mul_left_comm u r b,hw,mul_add]
  · intro v hne
    rw [slice_scale,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) hn),
      rootMultiplicity_C,zero_add,ho]
    have hh := Cover.two_orders ht.ne hne
    rw [ht.degree,ht.order_zero hc] at hh
    exact Nat.mul_lt_mul_of_pos_left (by omega) h.degrees.left_pos
  rw [slice_scale,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) hn),
    rootMultiplicity_C,zero_add,ho,ht.order_zero hc]

theorem crossing (h : Branch P Q H z (A+b) r s M b u 1 D c k)
    (hc : Centered P Q r s A b q) (hw : u*b = A) (hq : A < q+b)
    (he : r*D+e = s*D) (hN : 0 < N) (d : ℕ) (x : K) :
    ∃ (U V : Plane K) (J : K) (B : Plane K) (L : ℕ → K[X]),
      Poles.Face r s D c b U V ((GD.unitLeading (col H)).comp (X+C x)) J ∧
      Minors.Table U V B (r*b) N d L ∧ border B = border U ∧
      Cap (r*b) (r*q) u e N d L := by
  obtain ⟨U,V,J,B,L,g,t,hb,hcap,_⟩ :=
    crossing_keep (W := fun _ _ => True) h hc hw hq he hN d (fun _ _ => trivial)
  have hm := Nat.mul_pos h.degrees.left_pos hc.toNormal.pos
  have ht := t.centered hm x
  exact ⟨_,_,_,_,_,g.translate x,ht,by rw [border_center,hb,border_center],
    hcap.centered t ht hm⟩

end J2.RationalMinors
