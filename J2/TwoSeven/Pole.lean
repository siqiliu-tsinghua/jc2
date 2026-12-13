module

public import J2.OneNinetyTwo.Satellite
public import J2.Seven.Entry
public import J2.Residue.AtColumn
public import J2.Residue.Infinity
public import J2.Trace.Piece

/-! # Fourth-order poles of the horizontal residue at a sevenfold point -/

@[expose] public section
noncomputable section
namespace J2.TwoSeven
open Polynomial Residue

variable {K : Type*} [Field K] {P Q H R B : Plane K} {z J : K}
  {r d f A : Polynomial K}

structure Pole (r d : Polynomial K) : Prop where
  data : ∃ W, Expansion r d W 8 32 ∧ X^4 ∣ W ∧ W.coeff 4 ≠ 0 ∧ W.coeff 7 = 0

theorem Pole.bound (h : Pole r d) (hd : d ≠ 0) :
    r ≠ 0 ∧ d.rootMultiplicity 0 ≤ r.rootMultiplicity 0 + 4 := by
  obtain ⟨W,hw,h₀,h₄,_⟩ := h.data
  obtain ⟨hr,he⟩ := hw.order hd (by decide) h₀ h₄
  exact ⟨hr,by omega⟩

theorem Pole.strict [CharZero K] (h : Pole r d) (hd : d ≠ 0)
    (t k : K) (ht : t ≠ 0) (hs : r*(X^4*(X-C t)^4) = C k*d) : False := by
  obtain ⟨W,hW,hw,hn,he⟩ := h.data
  obtain ⟨c,hc,hv⟩ := hW.clear hd hs
  have hh : X^32 ∣ C k*X^8-X^4*(C c*((X-C t)*((X-C t)*((X-C t)*((X-C t)*W))))) := by
    convert hv using 1
    ring
  have h₁ := X_pow_dvd_iff.mp hh 9 (by decide)
  have h₂ := X_pow_dvd_iff.mp hh 10 (by decide)
  have h₃ := X_pow_dvd_iff.mp hh 11 (by decide)
  have h₀ := X_pow_dvd_iff.mp hw 3 (by decide)
  have hz := X_pow_dvd_iff.mp hw 2 (by decide)
  have hz' := X_pow_dvd_iff.mp hw 1 (by decide)
  simp only [coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X_pow_mul',sub_mul,coeff_X_mul] at h₁ h₂ h₃
  norm_num [coeff_sub,coeff_X_mul,coeff_C_mul,h₀,hz,hz',he,hc] at h₁ h₂ h₃
  apply mul_ne_zero (mul_ne_zero (by norm_num : (20:K) ≠ 0) (pow_ne_zero 3 ht)) hn
  linear_combination -10*h₁ - 4*t*h₂ - t^2*h₃

theorem column (hm : f.Monic) (hd : f.natDegree = 8) (ho : f.rootMultiplicity 0 = 7)
    (hp : border P = f^2) (hq : border Q = f^3)
    (hj : J ≠ 0) (he : localJac 8 12 P Q = MvPolynomial.C J*x K^17) :
    Double.Column 4 3 8 7 P Q f J := by
  classical
  obtain ⟨b,hb,hf⟩ := last_linear hm hd ho
  refine ⟨hm,hd,ho,⟨b,hb.symm,?_⟩,hp,hq,hj,he,by decide,by decide⟩
  rw [hf,rootMultiplicity_mul (hf ▸ hm.ne_zero),
    rootMultiplicity_eq_zero (by simp [IsRoot,hb.symm]),zero_add,rootMultiplicity_X_sub_C,ite_eq_left rfl]

variable [CharZero K] [IsAlgClosed K]

theorem at_seven (h : Branch P Q H z 64 2 3 28 8 4 1 4 3 7)
    (hp : Top (axis 1) P 16) (hr : Fraction P Q 16 A R) :
    Pole (slice R 15) (A*slice P 16) := by
  obtain ⟨U,V,T,W,f,J,hm,hd,hk,hf,hg,hn,hj,hw,ht,ha⟩ :=
    h.expansion hp (by decide) (by decide : 3*4+4 = 2*4+8) (by decide : 0 < 32) hr
  have hc := column hm hd hk hf hg hn hj
  obtain ⟨b,hb,hb'⟩ := last_linear hm hd hk
  have hx (i : ℕ) (hi : i ≤ 4) : Value U V 14 32 i (entry W i 15) := by
    have hv : AtIndex U V 16 32 i (entry W i 15) := ⟨T,W,hw,rfl⟩
    have hv' := hv.only (k := 14) (l := 2) (by decide) (by decide) (by omega) one_ne_zero hb
      (by rw [hf,hb',mul_pow,← pow_mul,map_one,one_mul]) hc.source.single (by decide) (by omega)
    simpa [center] using hv'
  refine ⟨_,ha,X_pow_dvd_iff.mpr fun i hi => ?_,?_,?_⟩
  · rw [slice_coeff]
    have t := HundredEight.seven hc
    exact (hx i hi.le).early (by decide) t.ap t.bp t.first t.second (by omega) (by decide)
  · rw [slice_coeff]
    intro he
    have hh := hx 4 le_rfl
    rw [he] at hh
    exact Seven.no_vanish hc hh
  · rw [slice_coeff]
    exact hw.resonance (by decide) hj hn (by decide) (by decide)

end J2.TwoSeven
