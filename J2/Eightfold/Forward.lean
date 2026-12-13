module

public import J2.Eightfold.Rows
public import J2.Eightfold.ReverseMoment

/-! # The weighted residue at the eightfold pole -/

@[expose] public section
noncomputable section
namespace J2.Eightfold

open Residue
variable {K : Type*} [Field K] [CharZero K]
  {P Q R B W : Plane K} {A D r f : Polynomial K} {J z : K}

open Polynomial in
theorem moment (ha : A.natDegree = 16) (hb : D.natDegree = 24) (hg : Thirds A)
    (he : 2*A*derivative D-3*derivative A*D = C J) (hj : J ≠ 0)
    (hr : r.natDegree ≤ 14) (hd : A ∣ X^6*D-r) : False := by
  let a := (A.coeff 16)⁻¹
  let b := (D.coeff 24)⁻¹
  have hn : A.coeff 16 ≠ 0 := by
    rw [← ha,coeff_natDegree,leadingCoeff_ne_zero]
    intro h; rw [h,natDegree_zero] at ha; contradiction
  have hn' : D.coeff 24 ≠ 0 := by
    rw [← hb,coeff_natDegree,leadingCoeff_ne_zero]
    intro h; rw [h,natDegree_zero] at hb; contradiction
  have h₁ : a ≠ 0 := inv_ne_zero hn
  have h₂ : b ≠ 0 := inv_ne_zero hn'
  refine monic_rows (A := C a*A) (B := C b*D) (r := C b*r) (J := a*b*J)
    (by rw [natDegree_C_mul h₁,ha]) (by rw [natDegree_C_mul h₂,hb]) ?_ ?_ ?_ ?_
    (mul_ne_zero (mul_ne_zero h₁ h₂) hj) (by rw [natDegree_C_mul h₂]; exact hr) ?_
  · intro i hi
    rw [coeff_C_mul,hg i hi,mul_zero]
  · rw [coeff_C_mul,inv_mul_cancel₀ hn]
  · rw [coeff_C_mul,inv_mul_cancel₀ hn']
  · rw [derivative_C_mul,derivative_C_mul,map_mul,map_mul]
    linear_combination C a*C b*he
  · rw [C_mul_dvd h₁,mul_left_comm,← mul_sub]
    exact dvd_mul_of_dvd_right hd _

open Polynomial in
theorem forward (hw : Piece P (x K^30*(weight z*Q)) B (zoom 1 3 W) 16 36)
    (ha : (border P).natDegree = 16) (hb : (border Q).natDegree = 24)
    (hg : Thirds (border P))
    (hj : localJac 2 3 P Q = MvPolynomial.C J) (hn : J ≠ 0) :
    entry W 5 15 ≠ 0 := by
  intro hr
  obtain ⟨r,c,_,hd,ht,hdiv⟩ := hw.lead (by decide : 30 < 36) ha (by
    intro hh; rw [hh,natDegree_zero] at ha; contradiction)
    (by rw [mul_zero,sub_zero] : _-_*0 = x K^30*_)
  have hlt : r.natDegree ≤ 14 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_cases hh : 16 ≤ i
    · exact (degree_lt_iff_coeff_zero r 16).mp hd i hh
    rw [show i = 15 by omega,ht,show (30:ℕ) = 3*5+1*15 from rfl,
      entry_zoom 1 (by decide : 0 < 3),hr,zero_mul]
  have he := congrArg border hj
  rw [border_localJac,border_C] at he
  norm_num at he
  apply moment ha hb hg _ hn hlt
  · simpa [weight,← pow_mul] using hdiv
  · linear_combination he

omit [CharZero K] in
theorem weight_zoom (z : K) :
    zoom 1 3 (weight z) = x K^6*weight z := by
  simp [weight,zoom]
  ring

variable [IsAlgClosed K]

theorem Data.no_twin (h : Data P Q R f J) (t : Twin P z) : False := by
  obtain ⟨T,hw,hr⟩ := h.reverse_moment t
  obtain ⟨B,V,hp,hb,hv⟩ := h.focus hw (by decide : 5 ≤ 5) hr
  have hc := h.chart
  have ht := h.eight.1
  have hu := hp.zoom (by decide) hb ht.ap ht.bp ht.first (by decide : 1*(2*8)+36 ≤ 3*30)
  have hq := ht.second
  rw [← Nat.cast_mul] at hq
  rw [map_mul,weight_zoom,zoom_eq hq,mul_mul_mul_comm,← pow_add] at hu
  have he := inward_source ht.first ht.second h.equation
  have hd := hc.first.column_degree ht.ap ht.bp ht.first
  have hd' := hc.second.column_degree ht.ap ht.bp ht.second
  have hg : Thirds (border (reindex (inward 1 3) (-16) 1 P)) := by
    intro i hi
    by_cases hle : i ≤ 16
    · apply ht.first.column_gap
      norm_num; omega
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))
  norm_num at hu he hd hd'
  rw [← map_mul MvPolynomial.C] at he
  exact forward hu hd hd' hg he (mul_ne_zero (by norm_num) h.jn) hv

theorem Data.support (h : Data P Q R f J) :
    ∃ U V R', Data U V R' f J ∧ Box U V := by
  obtain ⟨U,V,R',h',hh⟩ := h.alternatives
  rcases hh with hb|⟨z,hz⟩
  · exact ⟨U,V,R',h',hb⟩
  · exact (h'.no_twin hz).elim

end J2.Eightfold
