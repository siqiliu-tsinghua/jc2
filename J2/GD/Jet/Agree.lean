module

public import J2.GD.Jet.Theta

/-! # Congruence of polynomial representatives of finite jets -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] {f g h i : Polynomial R} {q m : ℕ}

def Agree (q : ℕ) (f g : Polynomial R) : Prop := X^q ∣ f-g

namespace Agree

theorem coeff (h : Agree q f g) {i : ℕ} (hi : i < q) : f.coeff i = g.coeff i := by
  have he := X_pow_dvd_iff.mp h i hi
  rwa [coeff_sub,sub_eq_zero] at he

theorem of_coeff (h : ∀ i < q, f.coeff i = g.coeff i) : Agree q f g :=
  X_pow_dvd_iff.mpr fun i hi => by rw [coeff_sub,h i hi,sub_self]

theorem refl (f : Polynomial R) : Agree q f f := of_coeff fun _ _ => rfl

theorem symm (h : Agree q f g) : Agree q g f := of_coeff fun _ hi => (h.coeff hi).symm

theorem trans (u : Agree q f g) (v : Agree q g h) : Agree q f h :=
  of_coeff fun _ hi => (u.coeff hi).trans (v.coeff hi)

theorem lower (h : Agree q f g) (hm : m ≤ q) : Agree m f g := (pow_dvd_pow X hm).trans h

theorem dvd (h : Agree q f g) (hg : X^q ∣ g) : X^q ∣ f :=
  X_pow_dvd_iff.mpr fun i hi => (h.coeff hi).trans (X_pow_dvd_iff.mp hg i hi)

theorem add (u : Agree q f g) (v : Agree q h i) : Agree q (f+h) (g+i) :=
  of_coeff fun _ hi => by rw [coeff_add,coeff_add,u.coeff hi,v.coeff hi]

theorem sub (u : Agree q f g) (v : Agree q h i) : Agree q (f-h) (g-i) :=
  of_coeff fun _ hi => by rw [coeff_sub,coeff_sub,u.coeff hi,v.coeff hi]

theorem mul (u : Agree q f g) (v : Agree q h i) : Agree q (f*h) (g*i) := by
  unfold Agree
  rw [show f*h-g*i = (f-g)*h+g*(h-i) by ring]
  exact dvd_add (dvd_mul_of_dvd_left u _) (dvd_mul_of_dvd_right v _)

theorem pow (h : Agree q f g) (n : ℕ) : Agree q (f^n) (g^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact refl _
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem map (h : Agree q f g) (φ : R →+* S) : Agree q (f.map φ) (g.map φ) :=
  of_coeff fun _ hi => by rw [coeff_map,coeff_map,h.coeff hi]

theorem of_map (φ : R →+* S) (hi : Function.Injective φ)
    (h : Agree q (f.map φ) (g.map φ)) : Agree q f g :=
  of_coeff fun i hi' => hi (by rw [← coeff_map,← coeff_map,h.coeff hi'])

theorem radial {K : Type*} [Field K] {f g : Polynomial K} (h : Agree q f g) :
    Agree q (GD.radial f) (GD.radial g) :=
  of_coeff fun _ hi => by rw [radial_coeff,radial_coeff,h.coeff hi]

end Agree

theorem Jet.congr {K : Type*} [Field K] {f g : Polynomial K} {r s : ℕ}
    (h : Jet r s q f g) : Agree q (g^s) (f^r) := h.agree

end J2.GD
