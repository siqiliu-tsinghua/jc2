module

public import J2.Moment.FourDegree
public import J2.Moment.TiltReflection
public import J2.Residue.Lead

/-! # Four quotient moments when the degree bound grows along the rows -/

@[expose] public section
noncomputable section
namespace J2.Moment
open Residue

variable {K : Type*} [Field K] {P Q Z : Plane K} {m M n N l d e : ℕ}

/-- Passing to a face preserves vanishing of the first rows. -/
theorem face_dvd {w : Weight} (hd : x K^m ∣ P) (r : ℤ) : x K^m ∣ face w r P := by
  apply x_pow_dvd
  intro t hh
  by_contra! hl
  have he := x_dvd_entry hd hl (t 1)
  rw [entry,idx_eta] at he
  exact MvPolynomial.mem_support_iff.mp hh (by rw [coeff_face,he,ite_self])

/-- A nonzero border term on the bounding line prevents any initial
row of the quotient from crossing the translated line. -/
theorem jet_quotient {w : Weight} {u v : ℤ} (hp : Bound w P u) (hq : Bound w Q (u+v))
    (hs : border (face w u P) ≠ 0) (hb : Bound (axis 0) Z d)
    (he : x K^(d+1) ∣ Q-P*Z) : Bound w Z v := by
  by_cases hz : Z = 0
  · rw [hz]; exact bound_zero _ _
  obtain ⟨r,hr⟩ := top_exists w hz
  apply hr.bound.mono
  by_contra! hl
  have hh := face_dvd (w := w) he (u+r)
  rw [map_sub,hq.face_zero (by omega),zero_sub,dvd_neg,hp.face_mul hr.bound] at hh
  have hd := x_pow_cancel hs hh
  obtain ⟨t,ht⟩ := MvPolynomial.support_nonempty.mpr hr.ne
  have hm := MvPolynomial.mem_support_iff.mp ht
  have hm' : t ∈ Z.support := MvPolynomial.mem_support_iff.mpr (fun hx =>
    hm (by rw [coeff_face,hx,ite_self]))
  have hu := hb t hm'
  rw [wt_axis] at hu
  have hv := x_dvd_entry hd (by omega : t 0 < d+1) (t 1)
  rw [entry,idx_eta] at hv
  exact hm hv

theorem Trapezoid.quotient (hp : Trapezoid P l m M) (hq : Trapezoid Q l n (M+e))
    (hs : (border P).coeff M ≠ 0) (hb : Bound (axis 0) Z d)
    (he : x K^(d+1) ∣ Q-P*Z) : Trapezoid Z l d e := by
  refine ⟨hb,jet_quotient hp.right (by rw [← Nat.cast_add]; exact hq.right) ?_ hb he⟩
  intro h
  have hv := congrArg (fun p : Polynomial K => p.coeff M) h
  rw [border_coeff,coeff_face,ite_eq_left (by simp [wt_dir]),Polynomial.coeff_zero] at hv
  exact hs (by rwa [border_coeff])

theorem tilt_four (hp : Trapezoid P l m M) (hq : Trapezoid Q l n N)
    (hz : Trapezoid Z l d e) (hm : 0 < m)
    (hi : m+d = 4+n) (hj : M+e = N) (he : x K^(d+1) ∣ Q-P*Z) :
    Four (tilt l m M P) (tilt l n N Q) m (slice (tilt l d e Z) 3)
      (slice (tilt l d e Z) 2) (slice (tilt l d e Z) 1) (slice (tilt l d e Z) 0) := by
  have hl := tilt_clear hp hq hz hm hi (k := 0) (by omega) (by simpa)
  rw [show y K^4 = y K*(y K*(y K*y K)) by ring,mul_assoc,mul_assoc,mul_assoc] at hl
  have hu := tilt_height l m M P
  obtain ⟨L,hL,hv,ha⟩ := extract hu hm hl
  obtain ⟨T,hT,ht,hb⟩ := extract hu hm hL
  obtain ⟨W,hW,hw,hc⟩ := extract hu hm hT
  obtain ⟨S,hS,hs,_⟩ := extract hu hm hW
  exact ⟨⟨hu,S,hS,by rw [hs,hc,hb,ha]⟩,⟨hu,W,hW,by rw [hw,hb,ha]⟩,
    ⟨hu,T,hT,by rw [ht,ha]⟩,⟨hu,L,hL,hv⟩⟩

end J2.Moment
