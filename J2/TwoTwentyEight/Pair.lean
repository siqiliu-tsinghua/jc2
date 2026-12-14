module

public import J2.TwoTwentyEight.Single
public import J2.Transfer.Coefficient
public import J2.Transfer.Regular

/-! # Division by the conjugate quadratic coordinate at height four -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open MvPolynomial Poles Residue QuadraticChart

variable {K : Type*} [Field K] {P Q R T U V Z : Plane K} {c J z : K}
  {f : Polynomial K} {i j : ℕ}

theorem pair_approx (hP : P = lift c U) (hu : Bound (dir 1 1) U 16)
    (hp : (border P).coeff 32 = 1)
    (hQ : Q = lift c V) (hv : Bound (dir 1 1) V 24) :
    ∃ T, Bound (dir 2 1) (delta c*Q-P*T) 40 := by
  subst P Q
  have hV : Bound (dir 1 1) (y K*V) (↑(25:ℕ)) :=
    ((bound_y K _).mul hv).mono (by decide)
  obtain ⟨T,ht⟩ := QuadraticChart.divide (m := 16) hu (by decide) hp hV
  rw [map_mul,show lift c (y K) = delta c from subst_y ..] at ht
  exact ⟨T,ht⟩

/-- In the quadratic chart the last three quotient coefficients form
a geometric progression. -/
theorem pair_step (hp : Bound (dir 2 1) P 32) (he : (border P).coeff 32 = 1)
    (ht : Bound (dir 2 1) (delta c*Q-P*T) 40)
    (hd : x K^8 ∣ y K^7*Q-P*Z) (hi : i+1 < 8) (hj : j+2 < 7) (hw : 2*i+j = 12) :
    entry Z (i+1) j = c*entry Z i (j+2) := by
  obtain ⟨L,M,hL,hb⟩ := cut_x (delta c*Z-y K^7*T) 8
  have hu : Bound (dir 2 1) (y K^7*(delta c*Q-P*T)) 47 :=
    (((bound_y _ _).pow _).mul ht).mono (by decide)
  have hx : x K^8 ∣ y K^7*(delta c*Q-P*T)-P*L := by
    obtain ⟨W,hW⟩ := hd
    refine ⟨delta c*W+P*M,?_⟩
    linear_combination delta c*hW+P*hL
  have hv := Moment.bound hp hu (k := 32) (by rw [wt_dir,idx_left,idx_right]; decide)
    (he.trans_ne one_ne_zero) hb hx
  have hz : entry (delta c*Z-y K^7*T) (i+1) (j+2) = 0 := by
    rw [hL,entry_add,entry_x_pow_mul hi,add_zero]
    by_contra hn
    have := hv _ (mem_support_iff.mpr hn)
    rw [wt_dir,idx_left,idx_right] at this
    omega
  have hy : slice (y K^7*T) (j+2) = 0 := by
    rw [slice_mul]
    apply Finset.sum_eq_zero
    intro k hk
    have := Finset.mem_range.mp hk
    rw [slice_y_pow,ite_eq_right (by omega),zero_mul]
  rwa [delta,sub_mul,entry_sub,entry_sub,mul_assoc,entry_scale,← slice_coeff,
    Moment.slice_y Z 2 j,slice_coeff,← slice_coeff (x K*Z),slice_x_mul,Polynomial.coeff_X_mul,
    slice_coeff,← slice_coeff _ (i+1) (j+2),hy,Polynomial.coeff_zero,sub_zero,sub_eq_zero] at hz

theorem at_two (hp : Bound (dir 2 1) P 32) (hq : Bound (dir 2 1) Q 48) (z : K)
    (hj : localJac 8 12 P Q = C J*x K^17) :
    localJac 16 24 (center z (reindex (dir 2 1) 32 1 P))
      (center z (reindex (dir 2 1) 48 1 Q)) = C (-2*J)*x K^45 := by
  have hw : inward (-1) (-2) = dir 2 1 := by ext i; fin_cases i <;> simp
  have hu : Bound (inward (-1) (-2)) P 32 := hw.symm ▸ hp
  have hv : Bound (inward (-1) (-2)) Q 48 := hw.symm ▸ hq
  have he := inward_source hu hv hj
  rw [hw] at he
  norm_num at he
  rw [center,localJac_subst_y,he]
  simp [y]

variable [CharZero K] [IsAlgClosed K]

theorem quadratic_approx (h : Poles.Data 2 3 4 3 16 5 P Q R f J)
    (hz : f.rootMultiplicity 0 = 7) (hp : QuadraticPair P 32 8) :
    ∃ (c : K) (T : Plane K), c ≠ 0 ∧ Bound (dir 2 1) P 32 ∧
      Bound (dir 2 1) (delta c*Q-P*T) 40 := by
  obtain ⟨hp,z,hn,hr,hd⟩ := hp
  obtain ⟨guide,order⟩ := h.outer_orders (by decide) (by decide) (by decide) (z := 0)
    (by omega) (by omega)
  have hl : Bound (dir 2 1) P 32 := by simpa [Level] using hp
  have ht : Top (dir 2 1) P 32 := top_of_mem hl order.vertex (by simp [wt_idx])
  have hq : Bound (dir 2 1) Q 48 := by
    obtain ⟨b,hb⟩ := top_exists (dir 2 1) (show Q ≠ 0 from fun he =>
      (pow_ne_zero _ h.monic.ne_zero) (by rw [← h.second,he,map_zero]))
    have := guide (by decide) (by decide) ht hb
    exact hb.bound.mono (by omega)
  let v : Arc K := ⟨2,1,1,y K+C z,z,by decide,by decide,by decide,by simp,by simp [y]⟩
  have hv : Starts (center z (reindex (dir 2 1) 32 1 P)) 16 := by
    rw [← show (faceCol (dir 2 1) 32 P).rootMultiplicity z = 16 from hr]
    exact v.starts ht
  have hx := Arc.counterpart hv (by decide) (l := 1) rfl (by decide)
    (at_two hl hq z h.equation) (by decide) (mul_ne_zero (by norm_num) h.jn) hd
  obtain ⟨U,he,hu⟩ := express_lift (m := 16) hn hl hd
  obtain ⟨V,he',hv⟩ := express_lift (m := 24) hn hq hx
  obtain ⟨T,hT⟩ := pair_approx he hu h.table.monic.border_top he' hv
  exact ⟨z^2,T,pow_ne_zero _ hn,hl,hT⟩

theorem Single.pair (h : Single P Q R f J) (hp : QuadraticPair P 32 8) : False := by
  obtain ⟨c,T,_,hl,hT⟩ := quadratic_approx h.toData h.root hp
  obtain ⟨Z,hZ,_⟩ := h.quotient
  have h₁ := pair_step hl h.table.monic.border_top hT hZ.relation
    (i := 5) (j := 2) (by decide) (by decide) rfl
  have h₂ := pair_step hl h.table.monic.border_top hT hZ.relation
    (i := 6) (j := 0) (by decide) (by decide) rfl
  apply (h.data hZ).2.2
  rw [h₂,h₁]
  ring

theorem seven_cases (h : Poles.Data 2 3 4 3 16 5 P Q R f J)
    (hz : f.rootMultiplicity 0 = 7) (hr : entry R 4 31 ≠ 0) :
    ∃ U V W, Poles.Data 2 3 4 3 16 5 U V W f J ∧ entry W 4 31 ≠ 0 ∧
      (Bound (axis 0) U 8 ∨ QuadraticPair U 32 8) := by
  let A : Plane K → Prop := fun U => ∃ V W, Poles.Data 2 3 4 3 16 5 U V W f J ∧
      entry W 4 31 ≠ 0
  have hw : ∀ ⦃U⦄, A U → OuterWitness U 32 8 5 := by
    rintro U ⟨V,W,g,he⟩
    exact g.witness (z := 0) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) he
  obtain ⟨U,⟨V,W,g,he⟩,hp⟩ := OuterWitness.lower (m := 32) (E := 8)
    (by decide) (by decide) A hw (by
      rintro U l b ⟨V,W,r,hW⟩ hl hu
      exact ⟨_,_,r.shear hl hu b,by rw [Low.shear_entry r.table.low (by decide)]; exact hW⟩)
    (show A P from ⟨Q,R,h,hr⟩) (by decide : 1 ≤ 5) le_rfl h.table.first
  have hu := hw (show A U from ⟨V,W,g,he⟩)
  obtain ⟨c,hc,ht⟩ := hu.four_tilt rfl hp
  have h' := g.shear (by decide : 0 < 1) (by decide) c
  have hn : entry (subst (x K) (shiftY 1 c) W) 4 31 ≠ 0 := by
    rw [Low.shear_entry g.table.low (by decide)]; exact he
  have hv := hw (show A _ from ⟨_,_,h',hn⟩)
  exact ⟨_,_,_,h',hn,ht.elim (hv.four_cap rfl hc) Or.inl⟩

theorem Single.impossible (h : Single P Q R f J) : False := by
  obtain ⟨U,V,W,g,_,hc⟩ := seven_cases h.toData h.root h.pole
  have d : Single U V W f J := ⟨g,h.root,h.simple⟩
  exact hc.elim d.regular d.pair

end J2.TwoTwentyEight
