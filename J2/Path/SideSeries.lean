module

public import J2.Path.SideValues
public import J2.Residue.SingleSeries
public import J2.Residue.Two
public import J2.Cover.Full

/-! # Carrying a vanishing coefficient through an integral intermediate side -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q H L : Plane K} {z : K}
    {u v w d E F m g r s A b M B l D c C' k j i q e h N t : ℕ}

/-- Reindexing below an integral side may lead to a ramified crossing.
The determinant of the two directions is the inward weight. -/
theorem Bound.parent_gap (a : K) (hu : Bound (mixed u 1) P E)
    (hw : Bound (mixed w v) P F) (he : v*E = F+d*m) (hg : v*u = w+d) :
    let U := C a*reindex (mixed u 1) E 1 P
    Bound (inward d v) U (-((d:ℤ)*m)) ∧
    reindex (inward d v) (-((d:ℤ)*m)) 1 U = C a*reindex (mixed w v) F 1 P := by
  have hi (j : Exponent) (hj : j ∈ P.support) :
      -((d:ℤ)*m)-wt (inward d v) (idx (E-wt (mixed u 1) j).toNat (j 1)) =
        F-wt (mixed w v) j := by
    rw [wt_inward,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hu j hj)),
      wt_mixed,wt_mixed]
    have h₁ := congrArg (Nat.cast : ℕ → ℤ) he
    have h₂ := congrArg (Nat.cast : ℕ → ℤ) hg
    push_cast at h₁ h₂
    linear_combination h₁ - (j 1:ℤ)*h₂
  constructor
  · apply Bound.C_mul
    intro x hx
    obtain ⟨j,hj,rfl⟩ := reindex_hit hx
    apply sub_nonneg.mp
    rw [hi j hj]
    exact sub_nonneg.mpr (hw j hj)
  rw [reindex_C_mul]
  congr 1
  rw [P.as_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [reindex_monomial,reindex_monomial,reindex_monomial,idx_right,hi j hj]

/-- The horizontal degree may exceed the mass at the starting point of the side. -/
theorem PositiveSide.next_zero_character [CharZero K] [IsAlgClosed K] {A' : ℕ}
    (p : PositiveSide P Q L r s g A' b M B u 1 l E C')
    (f : Branch P Q H z g r s M B w v D c k)
    (hc : Centered P Q r s A b q) (hq : A ≤ q+b) (hB : 0 < B) (hb : B < b)
    (hd : 0 < d) (hg : v*u = w+d) (he : v*E = D+d*B)
    (hu : s*E+u = r*E+e) (ht : 0 < t) (ht' : t*b ≤ A ∨ (t-1)*b < A ∧ 1 < t)
    (hv : e < t+i) (hw : ((r*E:ℕ)+i-(s*E:ℕ):ℤ)*(r*l:ℕ) < (r*E:ℕ))
    (hs : SideVanish K r s E C' l i) (hi : j+d*(s*B) = v*i+d*(r*B-1)) :
    ∃ U V J, Poles.Face r s D c B U V (GD.unitLeading (col H)) J ∧
      Cover.Character w v (r*D) U ∧ Cover.Character w v (s*D) V ∧
      AtIndex U V (r*B) N j 0 := by
  obtain ⟨T,hT⟩ := hc.toNormal.horizontal_data
  have hp := hT.minimal.horizontal hT.left
  have hQ := hT.minimal.horizontal_right hT.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (Nat.mul_pos p.degrees.left_pos hT.pos) hQ.bound
  have hm := pow_ne_zero n hT.top_orders.1
  obtain ⟨x,hx⟩ := only_denominator hT (hT.only_center hc hq) hr hm
  obtain ⟨a,b',J,ha,ha',hf⟩ := Cover.face_coordinates f
  let l' := i+2*(r*E)+1+(d*(r*B)+(d*(s*B)+N))
  obtain ⟨S,W,hW,h0,_,hsrc,hh⟩ := p.expansion hp hr ha ha' hu (N := l') (by unfold l'; omega)
  have h₁ := p.select ha ha' rfl rfl hW h0 hsrc hB hb le_rfl (by unfold l'; omega) hw hs
  have hz : entry W i (r*b-1) = 0 := by
    rw [← slice_coeff]
    apply hh.vanish (mul_ne_zero hm hT.top_orders.1) hx (by decide)
      (by unfold l'; omega) (w := t) _ (by omega)
    intro hn
    rcases ht' with h|⟨h,ht₁⟩
    · exact hT.infinity hr hm hn ht h
    have := hT.ceiling hr hm hn (by omega : 0 < t-1) h
    omega
  rw [hz] at h₁
  have h₂ := p.first.bound
  have h₃ := p.second.bound
  rw [Nat.cast_one] at h₂ h₃ h₁
  obtain ⟨h₄,h₅⟩ := h₂.parent_gap a (m := r*B) f.leading_left.bound
    (by rw [mul_left_comm v r E,he]; ring) hg
  obtain ⟨h₆,h₇⟩ := h₃.parent_gap b' (m := s*B) f.leading_right.bound
    (by rw [mul_left_comm v s E,he]; ring) hg
  have hn : d*(r*B)+(d*(s*B)+N) ≤ v*l' := le_trans (by unfold l'; omega)
    (Nat.le_mul_of_pos_left _ f.edge.pos)
  have hh' := h₁.next (Nat.mul_pos f.degrees.left_pos hB) hd f.edge.pos h₄ h₆ hi hn
  rw [h₅,h₇] at hh'
  exact ⟨_,_,_,hf,Cover.from_mixed f.edge.pos f.leading_left.bound a,
    Cover.from_mixed f.edge.pos f.leading_right.bound b',hh'⟩

theorem PositiveSide.next_zero [CharZero K] [IsAlgClosed K]
    (p : PositiveSide P Q L r s g A b M B u 1 l E C')
    (f : Branch P Q H z g r s M B w v D c k)
    (hc : Centered P Q r s A b q) (hq : A ≤ q+b) (hB : 0 < B) (hb : B < b)
    (hd : 0 < d) (hg : v*u = w+d) (he : v*E = D+d*B)
    (hu : s*E+u = r*E+e) (ht : 0 < t) (ht' : t*b ≤ A ∨ (t-1)*b < A ∧ 1 < t)
    (hv : e < t+i) (hw : ((r*E:ℕ)+i-(s*E:ℕ):ℤ)*(r*l:ℕ) < (r*E:ℕ))
    (hs : SideVanish K r s E C' l i) (hi : j+d*(s*B) = v*i+d*(r*B-1)) :
    ∃ U V J, Poles.Face r s D c B U V (GD.unitLeading (col H)) J ∧
      AtIndex U V (r*B) N j 0 := by
  obtain ⟨U,V,J,hf,_,_,hz⟩ := p.next_zero_character (N := N) f hc hq hB hb hd hg he hu
    ht ht' hv hw hs hi
  exact ⟨U,V,J,hf,hz⟩

end J2
