module

public import J2.Crossing.Endpoint

/-! # Finding a crossing by descending through the upper boundary -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] [CharZero K] {P Q : Plane K}
  {r s p q M B g : ℕ} {u v a b : ℤ}

theorem blend_mixed (u v a b : ℤ) :
    blend (mixed u v) (-axis 0) a b = mixed (a*u) (a*v+b) := by
  funext i
  simp only [mixed,blend]
  ring

theorem mixed_scaled (r p q : ℕ) (u v : ℤ) :
    u * (↑(r*q : ℕ)) - v * (↑(r*p : ℕ)) = r * (u*q-v*p) := by
  push_cast
  ring

theorem next_height {m : Exponent} (hu : 0 < u) (hv : 0 < v) (ha : 0 < a)
    (hb : 0 < b) (hle : wt (mixed u v) m ≤ r*(u*q-v*p))
    (he : wt (mixed (a*u) (a*v+b)) m = r*(a*u*q-(a*v+b)*p)) :
    wt (axis 1) m ≤ ↑(r*q : ℕ) := by
  rw [wt_mixed,← mixed_scaled] at hle he
  have hx : (m 0:ℤ) ≤ (↑(r*p : ℕ)) := by
    apply le_of_mul_le_mul_left _ hb
    linear_combination a * hle - he
  have hh := mul_le_mul_of_nonneg_left hx hv.le
  rw [wt_axis]
  apply le_of_mul_le_mul_left _ hu
  omega

theorem Rising.prev (h : Rising P r M B u v) (hk : MinBad P Q) (hp : 0 < p)
    (hr : 0 < r) (he : u*q-v*p = u*B-v*M)
    (hl : Top (-axis 0) (face (mixed u v) (r*(u*B-v*M)) P) (-(↑(r*p : ℕ)))) :
    ∃ u' v', Rising P r p q u' v' := by
  have hn : ¬Bound (-axis 0) P (-(↑(r*p : ℕ))) := by
    obtain ⟨n,_,hm⟩ := hk.keller.axis_term hk.bad 1
    intro h'
    have hh := h' _ hm
    rw [wt_neg,wt_axis,Finsupp.single_eq_of_ne (by decide : (0:Fin 2) ≠ 1)] at hh
    have := Nat.mul_pos hr hp
    omega
  have ht := h.top
  rw [← he] at ht hl
  obtain ⟨a,b,ha,hb,hb',m,hm,hlt⟩ := ht.bound.next hl.bound hn
  have htop := hl.to_blend hb'
  have hval : a*(r*(u*q-v*p)) + b*(-(↑(r*p : ℕ))) = r*(a*u*q-(a*v+b)*p) := by
    push_cast
    ring
  rw [blend_mixed,hval] at htop hm
  have hi : idx (r*p) (r*q) ∈ (face (mixed u v) (r*(u*q-v*p)) P).support :=
    mixed_left_mem (homogeneous_face _ _ _) h.up hl (mixed_scaled _ _ _ _ _)
  have hj : idx (r*p) (r*q) ∈ (face (mixed (a*u) (a*v+b)) (r*(a*u*q-(a*v+b)*p)) P).support :=
    mem_face_iff.mpr ⟨(mem_face_iff.mp hi).1,
      by rw [wt_mixed,idx_left,idx_right,mixed_scaled]⟩
  refine ⟨_,_,mul_pos ha h.up,add_pos (mul_pos ha h.vp) hb,htop,?_,m,hm,_,hj,?_⟩
  · apply top_of_mem _ hj (by simp)
    intro n hn
    obtain ⟨hn',he'⟩ := mem_face_iff.mp hn
    exact next_height h.up h.vp ha hb (ht.bound _ hn') he'
  · intro hmn
    rw [hmn,wt_neg,wt_axis,idx_left] at hlt
    exact lt_irrefl _ hlt

/-- The left endpoint lies on or above the diagonal. Equality will be
excluded by the differential equation on this face. -/
structure Crossing (P : Plane K) (r M B : ℕ) (u v : ℤ) : Prop extends Rising P r M B u v where
  above : B < M
  start : ∃ m ∈ (face (mixed u v) (r*(u*B-v*M)) P).support, m 0 ≤ m 1

theorem Rising.crossing (h : Rising P r M B u v) (hk : MinBad P Q)
    (data : DegreeData P.totalDegree Q.totalDegree g r s) (hm : B < M) :
    ∃ M' B' : ℕ, ∃ u' v' : ℤ, Crossing P r M' B' u' v' ∧ M' ≤ M ∧ B' ≤ B := by
  induction B using Nat.strong_induction_on generalizing M u v with
  | h B ih =>
    obtain ⟨p,q,hp,hq,he,hl⟩ := h.lower hk data
    rcases le_or_gt p q with hle|hgt
    · have hmem := mixed_left_mem (homogeneous_face _ _ _) h.up hl
        ((mixed_scaled r p q u v).trans (congrArg ((r:ℤ)*·) he))
      exact ⟨M,B,u,v,⟨h,hm,_,hmem,by simpa using Nat.mul_le_mul_left r hle⟩,le_rfl,le_rfl⟩
    · obtain ⟨u',v',h'⟩ := h.prev hk (Nat.zero_lt_of_lt hgt) data.left_pos he hl
      obtain ⟨M',B',u'',v'',hc,hM,hB⟩ := ih q hq h' hgt
      exact ⟨M',B',u'',v'',hc,hM.trans hp.le,hB.trans hq.le⟩

theorem Centered.crossing {A : ℕ} (h : Centered P Q r s A B M) :
    ∃ M' B' : ℕ, ∃ u' v' : ℤ, Crossing P r M' B' u' v' ∧ M' ≤ M ∧ B' ≤ B := by
  obtain ⟨_,_,he⟩ := h.rising
  exact he.crossing h.minimal h.data h.heavy

end J2
