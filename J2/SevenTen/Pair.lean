module

public import J2.SevenTen.Quotients
public import J2.Transfer.Coefficient
public import J2.Transfer.Regular

/-! # The common quadratic coordinate kills the second and sixth moments -/

@[expose] public section
noncomputable section
namespace J2.SevenTen
open MvPolynomial Poles Residue QuadraticChart

variable {K : Type*} [Field K] {P Q R A B U V Z : Plane K}
    {f : Polynomial K} {J a b z w : K} {m n k j i γ : ℕ}

variable {c : K}

/-- On the first three rows multiplying by the quadratic coordinate
has the same effect as multiplying by Y². -/
theorem keep (h : Bound (inward 2 7) A (-34)) (hi : 7*(i+1)+2*j ≤ 36) (n : ℕ) :
    entry (delta c^n*A) (i+1) (j+2*n) = entry A (i+1) j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : Bound (inward 2 7) (delta c) (-4) :=
      ((bound_y _ _).pow 2).sub (((bound_x _ _).C_mul _).mono (by decide))
    have hz : entry (delta c^n*A) i (j+2*n+2) = 0 := by
      by_contra hn
      have := ((hd.pow n).mul h) _ (mem_support_iff.mpr hn)
      rw [wt_inward,idx_left,idx_right] at this
      omega
    rw [delta] at hz
    rw [Nat.mul_succ,← add_assoc,pow_succ',mul_assoc,delta,sub_mul,entry_sub,mul_assoc,
      entry_scale,← slice_coeff,Moment.slice_y _ 2 (j+2*n),slice_coeff,← slice_coeff (x K*_),
      slice_x_mul,Polynomial.coeff_X_mul,slice_coeff,hz,mul_zero,sub_zero]
    exact ih

theorem corner {D T : Plane K} (hp : Bound (dir 2 1) D 240)
    (he : (border D).coeff 240 = 1)
    (ht : Bound (dir 2 1) (delta c^n*Z-D*T) (245+n))
    (hw : Bound (inward 2 7) A (-34))
    (hd : x K^6 ∣ y K^7*Z-D*A)
    (hi : i+1 < 6) (hj : j+2*n < 7) (ha : 7*(i+1)+2*j ≤ 36)
    (hb : 12 < 2*(i+1)+j+n) : entry A (i+1) j = 0 := by
  obtain ⟨L,M,hL,hb'⟩ := cut_x (delta c^n*A-y K^7*T) 6
  have hu : Bound (dir 2 1) (y K^7*(delta c^n*Z-D*T)) (252+n) :=
    (((bound_y _ _).pow _).mul ht).mono (by simp; omega)
  have hx : x K^6 ∣ y K^7*(delta c^n*Z-D*T)-D*L := by
    obtain ⟨W,hW⟩ := hd
    refine ⟨delta c^n*W+D*M,?_⟩
    linear_combination delta c^n*hW+D*hL
  have hv := Moment.bound hp hu (k := 240) (by rw [wt_dir,idx_left,idx_right]; decide)
    (he.trans_ne one_ne_zero) hb' hx
  have hz : entry (delta c^n*A-y K^7*T) (i+1) (j+2*n) = 0 := by
    rw [hL,entry_add,entry_x_pow_mul hi,add_zero]
    by_contra hn
    have := hv _ (mem_support_iff.mpr hn)
    rw [wt_dir,idx_left,idx_right] at this
    omega
  have hy : slice (y K^7*T) (j+2*n) = 0 := by
    rw [slice_mul]
    apply Finset.sum_eq_zero
    intro k hk
    have := Finset.mem_range.mp hk
    rw [slice_y_pow,ite_eq_right (by omega),zero_mul]
  rwa [entry_sub,keep hw ha,← slice_coeff _ (i+1) (j+2*n),hy,
    Polynomial.coeff_zero,sub_zero] at hz

theorem at_two (hp : Bound (dir 2 1) P 60) (hq : Bound (dir 2 1) Q 84) (z : K)
    (hj : localJac 15 21 P Q = C J*x K^34) :
    localJac 30 42 (center z (reindex (dir 2 1) 60 1 P))
      (center z (reindex (dir 2 1) 84 1 Q)) = C (-2*J)*x K^75 := by
  have hw : inward (-1) (-2) = dir 2 1 := by ext i; fin_cases i <;> simp
  rw [← hw] at hp hq
  have he := inward_source hp hq hj
  rw [hw] at he
  norm_num at he
  rw [center,localJac_subst_y,he]
  simp [y]

theorem division (h : P = lift c U) (hu : Bound (dir 1 1) U 30)
    (h' : Q = lift c V) (hv : Bound (dir 1 1) V 42)
    (hp : (border (P^4)).coeff 240 = 1) (n : ℕ) :
    ∃ T, Bound (dir 2 1) (delta c^n*Q^3-P^4*T) (245+n) := by
  subst P Q
  have ht : (border (lift c (U^4))).coeff (2*120) = 1 := by rw [map_pow]; exact hp
  have hw : Bound (dir 1 1) (y K^n*V^3) (↑(n+126:ℕ)) :=
    (((bound_y _ _).pow n).mul (hv.pow 3)).mono (by simp)
  obtain ⟨T,hT⟩ := QuadraticChart.divide (m := 120) ((hu.pow 4).mono (by decide)) (by decide) ht hw
  rw [map_mul,map_pow,map_pow,map_pow,show lift c (y K) = delta c from subst_y ..] at hT
  exact ⟨T,hT.mono (by omega)⟩

theorem Frame.pair [CharZero K] [IsAlgClosed K] (h : Frame P Q R f J γ)
    (s : Rows P Q A B) (hp : QuadraticPair P 60 15) :
    entry A 4 4 = 0 ∧ entry A 5 0 = 0 := by
  obtain ⟨hl,z,hn,hr,hd⟩ := hp
  have hz := h.origin
  obtain ⟨guide,o⟩ := h.outer_orders (by decide) (by decide) (by decide)
    (z := 0) (by omega) (by omega)
  have hb : Bound (dir 2 1) P 60 := hl
  have ht : Top (dir 2 1) P 60 := top_of_mem hb o.vertex (by simp [wt_idx])
  have hq : Bound (dir 2 1) Q 84 := by
    obtain ⟨b,hb⟩ := top_exists (dir 2 1) (show Q ≠ 0 from fun he =>
      (pow_ne_zero _ h.monic.ne_zero) (by rw [← h.second,he,map_zero]))
    have := guide (by decide) (by decide) ht hb
    exact hb.bound.mono (by omega)
  let v : Arc K := ⟨2,1,1,y K+C z,z,by decide,by decide,by decide,by simp,by simp [y]⟩
  have hv : Starts (center z (reindex (dir 2 1) 60 1 P)) 30 := by
    rw [← show (faceCol (dir 2 1) 60 P).rootMultiplicity z = 30 from hr]
    exact v.starts ht
  have hx := Arc.counterpart hv (by decide) (l := 1) rfl (by decide)
    (at_two hb hq z h.equation) (by decide) (mul_ne_zero (by norm_num) h.jn) hd
  obtain ⟨U,he,hu⟩ := express_lift (m := 30) hn hb hd
  obtain ⟨V,he',hv⟩ := express_lift (m := 42) hn hq hx
  have ht₀ : (border (P^4)).coeff 240 = 1 := by
    rw [← slice_border,(h.table.monic.pow 4).top]; simp
  have hh : Bound (dir 2 1) (P^4) 240 := hb.pow 4
  obtain ⟨_,ht₁⟩ := division he hu he' hv ht₀ 1
  obtain ⟨_,ht₃⟩ := division he hu he' hv ht₀ 3
  exact ⟨corner (i := 3) (j := 4) hh ht₀ ht₁ s.wa s.divA
    (by decide) (by decide) (by decide) (by decide),
    corner (i := 4) (j := 0) hh ht₀ ht₃ s.wa s.divA
      (by decide) (by decide) (by decide) (by decide)⟩

end J2.SevenTen
