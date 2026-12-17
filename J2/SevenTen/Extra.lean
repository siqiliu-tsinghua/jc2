module

public import J2.SevenTen.End
public import J2.Poles.SharpBox
public import J2.Residue.AtFace

/-! # The extra horizontal root gives the same mixed determinant at degree 336 -/

@[expose] public section
noncomputable section
namespace J2.SevenTen
open Polynomial Residue Poles Moment

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R A B U V : Plane K} {J z : K} {f : K[X]}

theorem AtTen.impossible (h : AtTen P Q f J) (s : Rows P Q A B)
    (r : Required A B) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,a,b,c⟩ := Grid.normalize h s r
  exact exclude a b c

theorem AtTen.critical (h : AtTen (center z P) (center z Q) f J)
    (p : Piece P Q U V 60 1200) :
    X^6 ∣ slice V 59 ∧ (slice V 59).coeff 6 ≠ 0 := by
  obtain ⟨A,B,s,read⟩ := h.rows
  have he (i : ℕ) (hi : i < 9) : entry B i 7 = (slice V 59).coeff i := by
    rw [slice_coeff]
    exact read i _ hi ⟨_,_,p.shift z,shift_entry p.low (by decide) _ _⟩
  constructor
  · apply X_pow_dvd_iff.mpr
    intro i hi
    rw [← he _ (by omega)]
    by_contra hn
    have := s.wb _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_inward,idx_left,idx_right] at this
    omega
  intro hx
  exact h.impossible s (.inl ((he 6 (by decide)).trans hx))

theorem AtTen.no_box (h : AtTen P Q f J) (hp : Box P 15 60) (hq : Box Q 21 84) :
    False := by
  obtain ⟨A,B,s,_⟩ := h.rows
  obtain ⟨he,ht⟩ := h.mixed s hp hq
  exact h.impossible s (.inr ⟨he,.inr ht⟩)

omit [CharZero K] [IsAlgClosed K] in
theorem marked (h : Face 5 7 3 2 12 P Q f J) (hp : Bound (axis 1) P 60) (hq : Bound (axis 1) Q 84)
    (hz : f.rootMultiplicity z = 10) (hl : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 1) :
    AtTen (center z P) (center z Q) (f.comp (X+C z)) J := by
  refine ⟨h.translate z,?_,?_,shift_bound hp _,shift_bound hq _⟩
  · rw [order_comp h.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),eval_add,
      eval_X,eval_C,zero_add,hz]
  intro t ht
  rw [order_comp h.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),eval_add,eval_X,eval_C]
  exact hl _ (by simpa using ht)

theorem extra (g : Routed P Q H z 5 7 36 12 33 12 3 1 3 2 10 ⟨33,3,[]⟩) : False := by
  obtain ⟨hz,hl⟩ := g.toBranch.single_orbit (l := 1) (by decide) (by decide +kernel)
  have goal := g.toBranch.sharp_box g.centered (by decide) rfl
  suffices ∀ {R : Plane K} {L : K[X]}, Top (axis 1) P 60 → Fraction P Q 60 L R →
      L*slice P 60 ≠ 0 → slice R 59 ≠ 0 ∧ (L*slice P 60).rootMultiplicity 0 ≤
        (slice R 59).rootMultiplicity 0+3 by
    obtain ⟨U,V,J,h,hp,hq,_,_⟩ := goal this
    exact (marked h hp.right hq.right hz hl).no_box (hp.centered _) (hq.centered _)
  intro R L hp hr hd
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates g.toBranch
  obtain ⟨T,hT⟩ := g.centered.toNormal.horizontal_data
  have hq := hT.minimal.horizontal_right hT.right
  have ht := marked hf ((reindex_y _ hp.bound).C_mul _) ((reindex_y _ hq.bound).C_mul _) hz hl
  have hu : (slice (MvPolynomial.C a*reindex (J2.mixed ↑(3:ℕ) ↑(1:ℕ)) (↑(5*3:ℕ)) 1 P) 60).eval 0 = 1 := by
    rw [slice_border,hf.first,← (show ((GD.unitLeading (col H))^5).natDegree = 60 by
      rw [natDegree_pow,hf.degree]),coeff_natDegree,(hf.monic.pow 5).leadingCoeff]
  obtain ⟨U,V,hv,_,hx⟩ := hr.cover hp (by decide) (by decide : 0 < 1)
    g.toBranch.leading_left.bound g.toBranch.leading_right.bound ha hb
    (e := 9) rfl (by decide : 0 < 1200) (hu.trans_ne one_ne_zero)
  obtain ⟨h₁,h₂⟩ := ht.critical hv
  obtain ⟨h₃,h₄⟩ := hx.ramified_order (by decide) hd (by decide : 6 < 1200) h₁ h₂
  exact ⟨h₃,by norm_num at h₄; omega⟩

end J2.SevenTen
