module

public import J2.Light.Strip
public import J2.Poles.Factors

/-! # The centered quadratic and its fourth power -/

@[expose] public section
noncomputable section
namespace J2.Light
open MvPolynomial Residue
variable {K : Type*} [Field K] {P Q S : Plane K} {n : ℕ}
    {d : Duo K} {u : Polynomial K}

def sqY (u : Polynomial K) : Plane K := y K^2+along u

theorem sqY_monic (u : Polynomial K) : MonicY (sqY u) 2 := by
  have h : MonicY (y K^2) 2 := ⟨bound_y_pow _ _,by simp [slice_y_pow]⟩
  exact h.add (along_bound u) (by decide)

theorem sqY_slices (u : Polynomial K) :
    slice (sqY u^4) 7 = 0 ∧ slice (sqY u^4) 6 = 4*u := by
  have he : sqY u^4 = y K^8+along (4*u)*y K^6+along (6*u^2)*y K^4+
      along (4*u^3)*y K^2+along (u^4) := by
    simp only [sqY,map_mul,map_pow,map_ofNat]; ring
  simp only [he,slice_add,slice_along_term,slice_along,slice_y_pow]
  simp

theorem Good.roots (h : Good d n P) (hm : MonicY P (2*n)) :
    Starts (d.v.app P) n ∧ Starts (d.w.app P) n ∧
    border P = (Polynomial.X-Polynomial.C d.v.z)^n*(Polynomial.X-Polynomial.C d.w.z)^n := by
  have hl (v : Probe K) (hv : Deep 6 (6*n) (v.app P)) :
      n ≤ (border P).rootMultiplicity v.z := by
    have := v.order (q := 0) hv (by simp) hm.border_ne
    omega
  have hv := hl _ h.both.1
  have hw := hl _ h.both.2
  have ht := Cover.two_orders hm.border_ne d.ne
  rw [hm.border_degree] at ht
  exact ⟨d.v.starts hm.border_ne (by omega),d.w.starts hm.border_ne (by omega),
    Poles.pair_roots hm.border_monic (m := n) (n := n) (by rw [hm.border_degree];omega)
      (by omega) (by omega) d.ne⟩

variable [CharZero K]

open Polynomial in
theorem Good.symm (h : Good d 4 P) (hm : MonicY P 8) (hc : slice P 7 = 0) :
    d.v.z+d.w.z = 0 := by
  have hn : (border P).nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by rw [hm.border_degree]; decide),
      hm.border_degree,show 8-1 = 7 from rfl,← slice_border,hc,Polynomial.eval_zero]
  have hv := monic_X_sub_C d.v.z
  have hw := monic_X_sub_C d.w.z
  rw [(h.roots hm).2.2,(hv.pow 4).nextCoeff_mul (hw.pow 4),
    hv.nextCoeff_pow,hw.nextCoeff_pow,nextCoeff_X_sub_C,nextCoeff_X_sub_C,
    nsmul_eq_mul,nsmul_eq_mul] at hn
  push_cast at hn
  linear_combination -hn / 4

open Polynomial in
theorem Good.quad (h : Good d 4 P) (hm : MonicY P 8) (hc : slice P 7 = 0) :
    ∃ u : Polynomial K, u.natDegree ≤ 7 ∧ u.eval 0 ≠ 0 ∧
      Low (P-sqY u^4) 6 ∧ border P = (border (sqY u))^4 := by
  have hz := h.symm hm hc
  have hb : border P = (Polynomial.X^2+Polynomial.C (d.v.z*d.w.z))^4 := by
    rw [(h.roots hm).2.2,← mul_pow,map_mul]
    congr 1
    have he := congrArg (Polynomial.C : K →+* Polynomial K) hz
    rw [map_add,map_zero] at he
    linear_combination -Polynomial.X*he
  let u := Polynomial.C (4:K)⁻¹*slice P 6
  have hu : 4*u = slice P 6 := by
    unfold u
    rw [← mul_assoc,← map_ofNat (Polynomial.C : K →+* Polynomial K),← map_mul,
      mul_inv_cancel₀ (by norm_num),map_one,one_mul]
  have hl : Low (P-sqY u^4) 6 := by
    have h₁ := (hm.sub ((sqY_monic u).pow 4)).drop_slice (m := 7)
      (by rw [slice_sub,hc,(sqY_slices u).1,sub_self])
    exact h₁.drop_slice (m := 6) (by rw [slice_sub,(sqY_slices u).2,hu,sub_self])
  have hu₀ : u.eval 0 = d.v.z*d.w.z := by
    let f := Polynomial.C (d.v.z*d.w.z)
    have hv := slice_border (sqY f^4) 6
    rw [map_pow,sqY,map_add,map_pow,border_y,border_along,show f.eval 0 = _ from
      Polynomial.eval_C,← hb,← slice_border,← hu] at hv
    rw [show y K^2+along f = sqY f from rfl,(sqY_slices f).2,Polynomial.eval_mul,
      Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_C] at hv
    exact (mul_left_cancel₀ (by norm_num : (4:K) ≠ 0) hv).symm
  refine ⟨u,?_,?_,hl,by rw [hb,sqY,map_add,map_pow,border_y,border_along,hu₀]⟩
  · exact (natDegree_mul_le.trans (by simpa using
      (slice_bound (m := 7) (i := 6) h.upper (by decide))))
  · rw [hu₀,mul_ne_zero_iff]
    exact ⟨fun he => d.ne (by rw [he,zero_add] at hz; rw [hz,he]),
      fun he => d.ne (by rw [he,add_zero] at hz; rw [hz,he])⟩

theorem Good.square [IsAlgClosed K] (h : Good d 4 P) (hm : MonicY P 8)
    (hc : slice P 7 = 0) :
    ∃ u : Polynomial K, u.natDegree ≤ 7 ∧ u.eval 0 ≠ 0 ∧
      Good d 1 (sqY u) ∧ Low (P-sqY u^4) 6 := by
  obtain ⟨u,hd,hn,hl,hb⟩ := h.quad hm hc
  obtain ⟨hv,hw,_⟩ := h.roots hm
  refine ⟨u,hd,hn,⟨?_,h.both.lift (by decide) (by decide) hv hw hb hl⟩,hl⟩
  exact (((bound_y K (dir 2 7)).pow 2).mono (by decide)).add
    ((along_upper u).mono (by omega))

end J2.Light
