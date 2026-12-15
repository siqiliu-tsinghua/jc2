module

public import J2.CoverTilt.Row
public import J2.Poles.NestedSplit
public import J2.Cover.Full
public import J2.Path.SideOrders

/-! # The horizontal degree cap behind an adjacent positive side -/

@[expose] public section
noncomputable section
namespace J2.Poles
open MvPolynomial Residue

variable {K : Type*} [Field K] [CharZero K] {P Q H L : Plane K} {z : K}
    {g r s m b M B u v l C' w D c k : ℕ}

theorem side_axis (t : PositiveSide P Q L r s g m b M B u v l b C')
    (hb : 0 < B) (hm : B < b) (hc : 1 < C') (hl : C' ≤ r*b+s*b)
    (hd : ∀ i : ℤ, (↑(r*b:ℕ):ℤ) ∣ (↑(s*b:ℕ):ℤ)*i →
      (↑(r*b:ℕ):ℤ) ∣ (C':ℤ)*i → (↑(r*b:ℕ):ℤ) ∣ i) :
    ∃ f g' J, AxisData (r*b) (s*b) C' (r*b+s*b-C')
      (reindex (mixed u v) (↑(r*b:ℕ)) 1 P) (reindex (mixed u v) (↑(s*b:ℕ)) 1 Q) f g' J := by
  obtain ⟨α,β,hα,hβ,hf,hg⟩ := t.powers
  obtain ⟨J,hJ,hj⟩ := t.minimal.keller
  have hp := t.first.bound
  have hq := t.second.bound
  have hv := t.vp'
  have hu := t.slope
  have he := t.source
  refine ⟨Polynomial.C α*col L^r,Polynomial.C β*col L^s,-((v:ℤ):K)*J,?_,?_,
    mul_ne_zero (Polynomial.C_ne_zero.mpr hα) (pow_ne_zero _ t.col_ne),
    mul_ne_zero (Polynomial.C_ne_zero.mpr hβ) (pow_ne_zero _ t.col_ne),
    Nat.mul_pos t.degrees.left_pos t.bp,?_,?_,by omega,by omega,hd,
    mul_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr (by omega))) hJ,?_⟩
  · rw [hp.border_reindex]
    change col _ = _
    rw [hf,map_mul,map_pow,col_C]
  · rw [hq.border_reindex]
    change col _ = _
    rw [hg,map_mul,map_pow,col_C]
  · rw [Polynomial.natDegree_C_mul hα,Polynomial.natDegree_pow,t.col_degree]
  · exact scaled_pow_mixed (z := 0) t.col_ne hα t.degrees.left_pos
      (by rw [t.col_zero]; exact hb) (by rw [t.col_zero,t.col_degree]; exact hm)
  · rw [column_source hp hq hj,show (↑(r*b:ℕ)+↑(s*b:ℕ)-((u:ℤ)-v)).toNat = r*b+s*b-C' by omega]

/-- Keep the two normalized upper edges of the inner cap, also after
translating to an arbitrary inner root. -/
theorem side_rows [IsAlgClosed K] (h : Branch P Q H z g r s M B w 1 D c k)
    (t : PositiveSide P Q L r s g m b M B u v l b C')
    (hu : u = v*w+1) (he : b = v*D+B) (ht : b+v*g = b*(u+v))
    (hb : 0 < B) (hm : B < b) (hc : 1 < C') (hl : C' ≤ r*b+s*b)
    (hd : ∀ i : ℤ, (↑(r*b:ℕ):ℤ) ∣ (↑(s*b:ℕ):ℤ)*i →
      (↑(r*b:ℕ):ℤ) ∣ (C':ℤ)*i → (↑(r*b:ℕ):ℤ) ∣ i) :
    ∃ U V J, Face r s D c B U V (GD.unitLeading (col H)) J ∧
      ∃ α β : K, ∀ t : K,
        CoverTilt.Row v (r*D) (r*B) (center t U) (Polynomial.C α * col L^r) ∧
        CoverTilt.Row v (s*D) (s*B) (center t V) (Polynomial.C β * col L^s) := by
  obtain ⟨α,β,J,_,_,hf⟩ := Cover.face_coordinates h
  obtain ⟨f,g',a,ha⟩ := side_axis t hb hm hc hl hd
  obtain ⟨h₁,h₂⟩ := t.first.bound.ramified_gap (w := w) (d := 1) (m := r*B)
    h.leading_left.bound (by rw [he]; ring) hu
  obtain ⟨h₃,h₄⟩ := t.second.bound.ramified_gap (w := w) (d := 1) (m := s*B)
    h.leading_right.bound (by rw [he]; ring) hu
  let A := fun U V => Face r s D c B U V (GD.unitLeading (col H)) J
  have h' : Covered v (reindex (mixed u v) (↑(r*b:ℕ)) 1 P)
      (reindex (mixed u v) (↑(s*b:ℕ)) 1 Q) (r*B) (s*B) A := by
    simp only [Nat.cast_one] at h₂ h₄ hf
    refine ⟨by simpa using h₁,by simpa using h₃,α,β,_,_,?_,?_,hf⟩
    · simp only [child,center,map_zero,add_zero,subst_id,Cluster.focus,Nat.cast_one,h₂,map_mul,ramify_C]
    · simp only [child,center,map_zero,add_zero,subst_id,Cluster.focus,Nat.cast_one,h₄,map_mul,ramify_C]
  have hp := Cover.high ht t.degrees.left t.first.bound
  have hv := t.vp'
  have hp' := Cover.parity (u := u) (v := v) (by
    rw [hu,add_comm]
    symm
    apply (Nat.modEq_iff_dvd' (by omega : 1 ≤ 1+v*w)).mpr
    simp) t.first.bound
  have hs : Stable A := fun z hi h => Face.shear h z hi
  obtain ⟨F,G,hfg,⟨_,h''⟩,h₅,h₆⟩ := ha.lower_keep (by omega) hp
    (R := fun F G => Congruent F v (r*b) ∧ Covered v F G (r*B) (s*B) A) ⟨hp',h'⟩ (by
      intro F G i y hi g hw
      have hz := g.1.pure_shift hw ha.mp
      exact ⟨g.1.shift hz,g.2.shift hs y hi hz⟩)
  obtain ⟨a',b',U,V,hu',hv',hg⟩ := h''.realize
  obtain ⟨p,q,_,_,hp₀,hq₀⟩ := t.powers
  refine ⟨U,V,J,hg,p,q,fun y => ?_⟩
  have hF : border F = Polynomial.C p * col L^r := by
    rw [hfg.first,← ha.first,t.first.bound.border_reindex]
    change col _ = _
    rw [hp₀,map_mul,map_pow,col_C]
  have hG : border G = Polynomial.C q * col L^s := by
    rw [hfg.second,← ha.second,t.second.bound.border_reindex]
    change col _ = _
    rw [hq₀,map_mul,map_pow,col_C]
  rw [← hF,← hG]
  exact ⟨CoverTilt.row hv h''.left hu' h₅ (by rw [he]; ring) y,
    CoverTilt.row hv h''.right hv' h₆ (by rw [he]; ring) y⟩

theorem side_cap [IsAlgClosed K] (h : Branch P Q H z g r s M B w 1 D c k)
    (t : PositiveSide P Q L r s g m b M B u v l b C')
    (hu : u = v*w+1) (he : b = v*D+B) (ht : b+v*g = b*(u+v))
    (hb : 0 < B) (hm : B < b) (hc : 1 < C') (hl : C' ≤ r*b+s*b)
    (hd : ∀ i : ℤ, (↑(r*b:ℕ):ℤ) ∣ (↑(s*b:ℕ):ℤ)*i →
      (↑(r*b:ℕ):ℤ) ∣ (C':ℤ)*i → (↑(r*b:ℕ):ℤ) ∣ i) :
    ∃ U V J, Face r s D c B U V (GD.unitLeading (col H)) J ∧
      Bound (axis 0) U (↑(r*D:ℕ)) ∧ Bound (axis 0) V (↑(s*D:ℕ)) := by
  obtain ⟨U,V,J,hg,_,_,hw⟩ := side_rows h t hu he ht hb hm hc hl hd
  refine ⟨U,V,J,hg,?_⟩
  simpa only [center,map_zero,add_zero,subst_id] using
    And.intro (hw 0).1.cap.left (hw 0).2.cap.left

end J2.Poles
