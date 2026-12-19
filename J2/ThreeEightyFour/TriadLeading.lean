module

public import J2.ThreeEightyFour.TriadUnits

/-! # Leading even and odd coefficients in a six-row block -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial GD Poles Residue LightJet

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

namespace Packet
variable {p q : Place K} {t : Packet K n} {l : K[X]} {hl : l.natDegree ≤ 1} {e r : K}

omit [CharZero K] [IsAlgClosed K] in
theorem height (b u : K) (f g : K[X]) (t : Packet K n) :
    Bound (axis 1) (t.expand b u f g) (6*(n:ℤ)) := by
  induction t with
  | start c => exact (bound_C _ _).mono (by omega)
  | @step n t c e r l hl ih =>
    have hh := cubic_bound b u f g
    have hw := W_bound b f
    have hd := along_bound (base b)
    exact (((((hd.mul ih).mono (by omega)).add ((hh.pow (2*n+2)).C_mul c |>.mono
      (by omega))).add ((((hd.C_mul e).mul hw).mul (hh.pow (2*n+1))).mono (by omega))).add
      (((along_bound l).mul (hh.pow (2*n+1))).mono (by omega))).add
      (((((hd.pow 2).C_mul r).mul (hw.pow 2)).mul (hh.pow (2*n))).mono (by omega))

omit [CharZero K] [IsAlgClosed K] in
theorem leading {t : Packet K 7} (hs : Rows P b a f)
    (ht : along (base b)^8*P = (step t c e r l hl).expand b u f g) : c ≠ 0 := by
  rintro rfl
  simp only [expand,render,map_zero,zero_mul,add_zero] at ht
  have hh := cubic_bound b u f g
  have hw := W_bound b f
  have hd := along_bound (base b)
  have h : Bound (axis 1) (along (base b)^8*P) 47 := by
    rw [ht]
    exact ((((hd.mul (height b u f g t)).mono (by decide)).add
      ((((hd.C_mul e).mul hw).mul (hh.pow (2*7+1))).mono (by decide))).add
      (((along_bound l).mul (hh.pow (2*7+1))).mono (by decide))).add
      (((((hd.pow 2).C_mul r).mul (hw.pow 2)).mul (hh.pow (2*7))).mono (by decide))
  have hv := h.slice_zero (j := 48) (by decide)
  rw [← map_pow,slice_along_mul,hs.top] at hv
  have hb := (base_monic b).ne_zero
  exact mul_ne_zero (pow_ne_zero _ hb) (mul_ne_zero (C_ne_zero.mpr hs.cn) (pow_ne_zero _ hb)) hv

omit [CharZero K] in
theorem linear (h : Chart b u f g p q)
    (ht : along (base b) ∣ (step t c e r l hl).expand b u f g) :
    l = C c * g := by
  have hd : along (base b) ∣ cubic b u f g + along g := by
    rw [cubic,sub_add_cancel]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  apply sub_eq_zero.mp
  apply D_short (b := b) _ ((natDegree_sub_le _ _).trans (max_le hl
    (natDegree_mul_le.trans (by simpa using h.linear))))
  apply (h.coprime.pow_right (n := 2*n+1)).dvd_of_dvd_mul_left
  have he : along (base b) ∣ (step t c e r l hl).expand b u f g -
      cubic b u f g^(2*n+1)*along (l-C c*g) := by
    obtain ⟨V,hv⟩ := hd
    refine ⟨t.expand b u f g + (MvPolynomial.C c*V + MvPolynomial.C e*W b f)*
      cubic b u f g^(2*n+1) + MvPolynomial.C r*along (base b)*W b f^2*cubic b u f g^(2*n),?_⟩
    simp only [expand,render,map_sub,map_mul,along_C,pow_succ]
    linear_combination MvPolynomial.C c*(cubic b u f g^(2*n)*cubic b u f g)*hv
  exact (dvd_sub_right ht).mp he

omit [CharZero K] [IsAlgClosed K] in
theorem peel (b u : K) (f g : K[X]) (t : Packet K n) (c e : K) (hl : l.natDegree ≤ 1)
    (he : l = C c*g) :
    (step t c e 0 l hl).expand b u f g =
      along (base b)*(t.expand b u f g +
        MvPolynomial.C (c*u+e)*cubic b u f g^(2*n+1)*W b f +
        along (base b)*(MvPolynomial.C c*cubic b u f g^(2*n+1))*W b f^3) := by
  subst l
  simp only [expand,render,map_zero,zero_mul,add_zero,map_mul,along_C,map_add,
    pow_succ]
  generalize hc : cubic b u f g = H
  have hh : H = along (base b)^2*W b f^3 + MvPolynomial.C u*along (base b)*W b f - along g :=
    hc.symm
  linear_combination MvPolynomial.C c*H^(2*n)*H*hh

end Packet

end J2.ThreeEightyFour.Triad
