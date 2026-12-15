module

public import J2.CoverTilt.Parent
public import J2.Poles.NestedSplit

/-! # A residue criterion for two consecutive integral slopes -/

@[expose] public section
noncomputable section
namespace J2.CoverTilt
open MvPolynomial Poles Residue

variable {K : Type*} [Field K] {P Q H L : Plane K} {a z : K}
  {r s g m b M B u w D c k l C' E F N i j : ℕ}

theorem integral_gap (h : Bound (mixed u 1) P E) (hl : Bound (mixed w 1) P F)
    (hu : u = w+1) (he : E = k+F) (ha : a ≠ 0) (t v : K) :
    Bound (inward 1 1) (C a*reindex (mixed u 1) E 1 P) (-(k:ℤ)) ∧
    child k (v/a) t (C a*reindex (mixed u 1) E 1 P) =
      center t (C v*reindex (mixed w 1) F 1 P) := by
  obtain ⟨hp,hq⟩ := h.ramified_gap (d := 1) (m := k) hl (by simp only [one_mul]; omega) (by simpa using hu)
  refine ⟨(by simpa using hp.C_mul a),?_⟩
  simp only [Nat.cast_one] at hq
  rw [child,Cluster.focus,reindex_C_mul,Nat.cast_one,hq]
  simp only [ramify,zoom,pow_one,pow_zero,one_mul,subst_id]
  rw [center,map_mul,subst_C,map_mul,subst_C,← mul_assoc,← map_mul,div_mul_cancel₀ _ ha]

/-- For slopes differing by one, descend the parent using the nonzero
child residue and keep the full upper edge of the child. -/
theorem integral_rows [CharZero K] [IsAlgClosed K] (h : Branch P Q H z g r s M B w 1 D c k)
    (t : PositiveSide P Q L r s g m b M B u 1 l b C') (x₀ : K)
    (hu : u = w+1) (he : b = D+B) (ht : b+1*g = b*(u+1))
    (hc : 1 < C') (hh : b < C'*B) (hl : C'*l ≤ b)
    (hi : r*b+i = s*b+1) (hj : j+s*B = i+(r*B-1))
    (ha : ∀ {U V J}, Face r s D c B U V
      ((GD.unitLeading (col H)).comp (Polynomial.X+Polynomial.C x₀)) J →
      AtIndex U V (r*B) N j 0 → False) :
    ∃ U V J, Face r s D c B U V
      ((GD.unitLeading (col H)).comp (Polynomial.X+Polynomial.C x₀)) J ∧
      ∃ α β, Row 1 (r*D) (r*B) U (Polynomial.C α*col L^r) ∧
        Row 1 (s*D) (s*B) V (Polynomial.C β*col L^s) := by
  obtain ⟨U,V,a,ha₀,rfl,rfl,w₀,_⟩ := side_parent_at t rfl ht hc hh hl
  obtain ⟨α,β,J,hα,_,f⟩ := Cover.face_coordinates h
  obtain ⟨h₁,h₂⟩ := integral_gap t.first.bound h.leading_left.bound hu
    (k := r*B) (by rw [he]; ring) ha₀ x₀ α
  obtain ⟨h₃,h₄⟩ := integral_gap t.second.bound h.leading_right.bound hu
    (k := s*B) (by rw [he]; ring) (one_ne_zero : (1:K) ≠ 0) x₀ β
  simp only [map_one,one_mul,div_one] at h₃ h₄
  let A := fun U V => Face r s D c B U V
    ((GD.unitLeading (col H)).comp (Polynomial.X+Polynomial.C x₀)) J
  have hn : Nested (C a*reindex (mixed u 1) (↑(r*b:ℕ)) 1 P)
      (reindex (mixed u 1) (↑(s*b:ℕ)) 1 Q) (r*B) (s*B) A := by
    refine ⟨h₁,h₃,α/a,β,x₀,div_ne_zero hα ha₀,?_⟩
    rw [h₂,h₄]
    exact f.translate x₀
  have hs : Stable A := fun z hi h => Face.shear h z hi
  obtain ⟨S,T,hf,hU,hV⟩ := parent_rows w₀ hn hs (N := N) (j := j)
    (fun f => ha f) hi hj (d := r*D) (e := s*D) (by rw [he]; ring) (by rw [he]; ring)
  obtain ⟨p,q,_,_,hp,hq⟩ := t.powers
  rw [map_mul,border_C,t.first.bound.border_reindex] at hU
  rw [t.second.bound.border_reindex] at hV
  change Row _ _ _ _ (Polynomial.C a * col _) at hU
  change Row _ _ _ _ (col _) at hV
  rw [hp,map_mul,col_C,map_pow,← mul_assoc,← map_mul] at hU
  rw [hq,map_mul,col_C,map_pow] at hV
  exact ⟨_,_,_,hf,_,_,hU,hV⟩

end J2.CoverTilt
