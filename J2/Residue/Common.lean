module

public import J2.Residue.Sharp
public import J2.Residue.Infinity
public import J2.Light.Inverse

/-! # Equality in the rational residue bound gives a common center

The leading coefficient need only be a unit at the chosen place.
The denominator of the pseudo-division and the precision of the
remainder may be chosen independently.
-/

@[expose] public section
noncomputable section
namespace J2.Residue
open MvPolynomial Light

variable {K : Type*} [Field K] {P Q B R : Plane K} {m N i l E F : ℕ}
  {c : ℤ} {A : Polynomial K}

/-- A regular polynomial chart, with arbitrary center in the base parameter. -/
def RegularAt (P : Plane K) (m l : ℕ) :=
  ∃ p : Polynomial K, x K^(l*m) ∣ subst (x K) (x K^l*y K+along p) P

theorem RegularAt.lift {z : K} (hp : Bound (inward 1 1) (center z P) (-(m:ℤ)))
    (h : RegularAt (reindex (inward 1 1) (-(m:ℤ)) 1 (center z P)) m l) :
    RegularAt P m (l+1) := by
  obtain ⟨p,T,he⟩ := h
  refine ⟨Polynomial.X*p+Polynomial.C z,T,?_⟩
  have hh := congrArg (subst (x K) (x K^l*y K+along p)) (zoom_eq (a := 1) (b := 1) hp)
  rw [map_mul,map_pow,subst_x,Nat.cast_one,he] at hh
  simp only [zoom,center,subst_subst,subst_x,subst_y,subst_C,map_add,map_mul,pow_one] at hh
  rw [map_add,map_mul,along_X,along_C,Nat.succ_mul,pow_add _ (l*m) m,
    mul_comm (x K^(l*m)),mul_assoc,← hh]
  rw [pow_succ',mul_assoc,mul_add,add_assoc]

variable [CharZero K] [IsAlgClosed K]

theorem Piece.common (h : Piece P Q B R m N) (hm : 0 < m)
    (hi : i+2*E < N) (hr : entry R i (m-1) ≠ 0)
    (hj : Source P Q E F c) (hc : c*m ≤ E) (hd : E = l*m)
    (he : (E:ℤ)+i-F ≤ l) : RegularAt P m l := by
  induction l generalizing P Q B R N i E F c with
  | zero => exact ⟨0,by rw [zero_mul,pow_zero]; exact one_dvd _⟩
  | succ l ih =>
    obtain ⟨z,k,U,W,hk,hk',hz,hU,hu,hn⟩ := h.pole hm (by omega) hr
    have hw := hU.weight hk hu hi hn (hj.centered z) (less_count hc hk')
    have h₁ := mul_le_mul_of_nonneg_right he (Int.natCast_nonneg k)
    have he' : ((l.succ:ℕ):ℤ)*m = E := by rw [← Nat.cast_mul,hd]
    have hk'' : m ≤ k := Int.ofNat_le.mp (le_of_mul_le_mul_left
      (he'.le.trans (hw.trans h₁)) (by positivity))
    have : k = m := le_antisymm hk' hk''
    clear hz
    subst k
    have h₂ : ((E:ℤ)+i-F)*m = E := hw.antisymm' (h₁.trans_eq he')
    have ht := hU.sharp hm hu hi hn (hj.centered z) hc (hd.symm ▸ Nat.mul_pos (by omega) hm) h₂
    have hv : Bound (inward ↑(1:ℕ) ↑(1:ℕ)) (center z P) (-((↑(1:ℕ):ℤ)*m)) := by simpa using ht
    have hle : 1*m ≤ 1*E := by rw [hd,Nat.succ_mul l m]; omega
    have hi' := shift_precision hi (by decide : 0 < 1) hle
    have h' := hU.zoom hm hu (by decide : 0 < 1) (by decide : 0 < 1) hv (show 1*m+(1*N-1*m) ≤ 1*N by omega)
    have hj' := (hj.centered z).change (by simpa using less_count hc hm) hle hv
    have hr' : entry (Residue.zoom 1 1 W) (1*i+1*(m-1)) (m-1) ≠ 0 := by
      rw [entry_zoom _ (by decide : 0 < 1)]; exact hn
    apply RegularAt.lift ht
    simp only [Nat.cast_one,one_mul] at hi' h' hj' hr'
    refine ih h' hi' hr' hj' ?_ ?_ ?_
    · rw [sub_mul,one_mul]; omega
    · rw [hd,Nat.succ_mul l m]; omega
    · omega

open Polynomial in
theorem Fraction.common (h : Fraction P Q m A R)
    (hp : Bound (axis 1) P m) (hm : 0 < m) (ht : (slice P m).eval 0 ≠ 0)
    (hr : entry R i (m-1) ≠ 0) (hj : Source P Q E F c) (hc : c*m ≤ E)
    (hd : E = l*m) (he : (E:ℤ)+i-F ≤ l) : RegularAt P m l := by
  let N := i+2*E+1
  obtain ⟨d,hq⟩ := bound_exists Q (axis 1)
  obtain ⟨B,W,hw,_,hW⟩ := h.jet (N := N) hp hm ht hq (Nat.succ_pos _)
  by_contra hn
  have hv : Polynomial.X^(i+1) ∣ slice W (m-1) := by
    apply X_pow_dvd_iff.mpr
    intro j hj'
    rw [slice_coeff]
    by_contra hh
    exact hn (hw.common hm (by unfold N; omega) hh hj hc hd (by omega))
  have hu := (pow_dvd_pow Polynomial.X (by unfold N; omega : i+1 ≤ N)).trans hW
  have hR := (dvd_sub_left (dvd_mul_of_dvd_right hv (A*slice P m))).mp hu
  rw [← slice_coeff] at hr
  exact hr (X_pow_dvd_iff.mp hR i (by omega))

omit [IsAlgClosed K] [CharZero K] in
theorem deep_of_zoom (h : x K^E ∣ zoom l 1 P) : Deep l E P := by
  obtain ⟨U,hU⟩ := h
  intro d hd
  have hx : ¬1*d 0+l*d 1 < E := by
    intro he
    have hh := entry_zoom l (by decide : 0 < 1) P (d 0) (d 1)
    rw [hU,entry_x_pow_mul he] at hh
    rw [entry,idx_eta] at hh
    exact mem_support_iff.mp hd hh.symm
  rw [wt_inward,neg_le_neg_iff]
  exact_mod_cast le_of_not_gt hx

omit [IsAlgClosed K] [CharZero K] in
theorem RegularAt.deep (h : RegularAt P m l) :
    ∃ p : Polynomial K, Deep l (l*m) (subst (x K) (y K+along p) P) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p,deep_of_zoom ?_⟩
  rwa [zoom,pow_one,subst_subst,subst_x,map_add,subst_y,subst_along]

open Polynomial in
/-- Sharp decay of the top residue of Q/P at infinity. The extra unit
of depth is due to replacing Y by Y/X⁻¹ in the total degree chart. -/
theorem Fraction.infinity_common (h : Fraction P Q m A R)
    (hp : Bound (axis 1) P m) (hm : 0 < m) (ha : A ≠ 0) (ht : slice P m ≠ 0)
    (hr : slice R (m-1) ≠ 0) (hj : Keller P Q)
    (hb : Bound (dir 1 1) P E) (hd : (slice P m).natDegree + m = E)
    (hl : 0 < l) (hk : E = (l+1)*m) (hu : (slice R (m-1)).natDegree + l = (A*slice P m).natDegree) :
    RegularAt (reindex (dir 1 1) E 1 P) m (l+1) := by
  obtain ⟨s,U,hs,hq,hR,h'⟩ := h.dir_change (along_degree le_rfl 1) hb 0
  have hs' : Source (reindex (dir 1 1) E 1 P) (reindex (dir 1 1) s 1 Q) E s.toNat 2 := by
    simpa using (jac_source hj).dir_change (by decide) hb hq (by omega) (by omega)
  have hh := hb.dir_top (m := m) (i := (slice P m).natDegree) (by decide) (by omega)
    (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr ht)
  have hh' : entry R (slice R (m-1)).natDegree (m-1) ≠ 0 := by
    rw [← slice_coeff,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hr
  have hw := hR _ (mem_support_iff.mpr hh')
  rw [wt_dir,idx_left,idx_right] at hw
  let i := ((A.natDegree:ℤ)+s-(slice R (m-1)).natDegree-↑(m-1:ℕ)).toNat
  have hi : (i:ℤ) = (A.natDegree:ℤ)+s-(slice R (m-1)).natDegree-↑(m-1:ℕ) :=
    Int.toNat_of_nonneg (by omega)
  have he : entry (reindex (dir 1 1) (A.natDegree+s) 1 R) i (m-1) ≠ 0 := by
    rwa [hR.dir_entry (i := (slice R (m-1)).natDegree) (by decide) (by omega)]
  rw [natDegree_mul ha ht] at hu
  exact h'.common (reindex_y _ hp) hm hh he hs' (by
    have hh := Nat.mul_le_mul_right m (show 2 ≤ l+1 by omega)
    omega) hk (by omega)

end J2.Residue
