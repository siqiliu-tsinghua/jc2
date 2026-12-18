module

public import J2.Twelve375.Plate

/-! # Scaling the resolved nonzero branch and its source -/

@[expose] public section
noncomputable section
namespace J2.Twelve375
open MvPolynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V H R : Plane K} {z a b c J : K}
  {f : Polynomial K} {i j k m n : ℕ}
variable {t : Jet K} {d p u v : K}

def line (d : K) := 1-y K+C d*x K

structure Scene (P Q : Plane K) (t : Jet K) (d J : K) : Prop where
  left : Sheet P 3 t.a
  right : Sheet Q 5 t.a
  nz : J ≠ 0
  eqn : localJac 9 15 P Q = C J*(x K^10*t.shape (x K) (line d)^2)

def Jet.scaled (t : Jet K) (a c : K) : Jet K :=
  ⟨a^2*t.a/c,a^3*t.b/c^2,a^4*t.c/c^3,a^5*t.d/c^4,a^6*t.e/c^5⟩

def zoomed (P : Plane K) (a c u : K) := dilate a (-c) u (center c P)

theorem Plate.zoomed_sheet (h : Plate P k (-t.a)) (hc : c ≠ 0)
    (hl : Bound (inward 2 3) (center c P) (-↑(4*k:ℕ)))
    (hm : u*((-c)^(2*k)*entry (center c P) 0 (2*k)) = 1) (a : K) (ha : a ≠ 0) :
    Sheet (zoomed P a c u) k (t.scaled a c).a := by
  have ht : Plate (center c P) k (-t.a) :=
    h.translate ((bound_C _ c).mono (by decide)) ((bound_C _ c).mono (by decide))
  refine ⟨ht.scale u ha (by simp [Jet.scaled]; field_simp),hl.dilate _ _ _,?_⟩
  rw [zoomed,entry_dilate,pow_zero,one_mul,mul_assoc,hm]

theorem zoomed_eqn (hp : localJac 9 15 P Q = C J*(x K^10*t.shape (x K) (y K)^2))
    (hc : c ≠ 0) (a u v : K) :
    localJac 9 15 (zoomed P a c u) (zoomed Q a c v) =
      C (u*v*(-c)*J*a^10*c^10)*(x K^10*(t.scaled a c).shape (x K) (line 0)^2) := by
  have hd : localJac 9 15 (zoomed P a c u) (zoomed Q a c v) =
      C (u*v*(-c))*subst (C a*x K) (C (-c)*y K) (localJac 9 15 (center c P) (center c Q)) := by
    rw [zoomed,zoomed,dilate,dilate,localJac_scale]
    simp [localJac,radial,pderiv_subst,x,y,map_ofNat]
    ring
  have hs : subst (C a*x K) (C (-c)*y K) (center c (t.shape (x K) (y K))) =
      C c^5*(t.scaled a c).shape (x K) (line 0) := by
    have seed (b : K) (i j : ℕ) (hij : i+j = 5) :
        (C c : Plane K)^5*C (b/c^i) = C c^j*C b := by
      rw [← map_pow,← map_pow,← map_mul,← map_mul]
      congr 1
      rw [← hij,pow_add]
      field_simp
    have ha := seed (a^2*t.a) 1 4 (by decide)
    have hb := seed (a^3*t.b) 2 3 (by decide)
    have h₁ := seed (a^4*t.c) 3 2 (by decide)
    have h₂ := seed (a^5*t.d) 4 1 (by decide)
    have h₃ := seed (a^6*t.e) 5 0 (by decide)
    simp only [center,Jet.shape,Jet.scaled,line,map_add,map_mul (subst _ _),map_pow (subst _ _),
      subst_C,subst_x,subst_y,map_zero,zero_mul,add_zero,map_neg]
    simp only [map_mul,map_pow,pow_one] at ha hb h₁ h₂ h₃
    linear_combination -(x K)^2*(1-y K)^4*ha - (x K)^3*(1-y K)^3*hb -
      (x K)^4*(1-y K)^2*h₁ - (x K)^5*(1-y K)*h₂ - (x K)^6*h₃
  rw [hd,center,localJac_subst_y,hp,show pderiv 1 (y K+C c) = 1 by simp [y],mul_one]
  simp only [map_mul (subst _ _),map_pow (subst _ _),subst_C,subst_x]
  unfold center at hs
  rw [hs]
  simp only [map_mul,map_pow,mul_pow]
  ring

theorem Input.family [CharZero K] (h : Input P Q f J z) :
    ∃ p : K, ∀ a : K, a ≠ 0 → ∃ U V t, ∃ J' : K, Scene U V t 0 J' ∧ entry U 2 3 = a^2*p := by
  let t := Jet.ofPoly f
  let c := (z^5)⁻¹
  have hn := pow_ne_zero 5 h.nz
  have hc : c ≠ 0 := inv_ne_zero hn
  have hp := h.slopeP.plate (by decide) h.arcP
  have hq := h.slopeQ.plate (by decide) h.arcQ
  have hl := h.slopeP.reduced h.arcP
  have hr := h.slopeQ.reduced h.arcQ
  have hf := turn_away hl hn (h.slopeP.adjusted h.nz t)
  have hg := turn_away hr hn (h.slopeQ.adjusted h.nz t)
  have hs := center_top hp (h.slopeP.nonzero t hl) hf
  have hs' := center_top hq (h.slopeQ.nonzero t hr) hg
  let u := ((-c)^(2*3)*entry (center c (t.out 3 P)) 0 (2*3))⁻¹
  let v := ((-c)^(2*5)*entry (center c (t.out 5 Q)) 0 (2*5))⁻¹
  have hu := mul_ne_zero (pow_ne_zero (2*3) (neg_ne_zero.mpr hc)) hs
  have hv := mul_ne_zero (pow_ne_zero (2*5) (neg_ne_zero.mpr hc)) hs'
  refine ⟨u*((-c)^3*entry (center c (t.out 3 P)) 2 3),?_⟩
  intro a ha
  refine ⟨_,_,_,_,⟨hp.zoomed_sheet hc hf (inv_mul_cancel₀ hu) a ha,
    hq.zoomed_sheet hc hg (inv_mul_cancel₀ hv) a ha,?_,zoomed_eqn h.source hc a u v⟩,?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (inv_ne_zero hu) (inv_ne_zero hv)) (neg_ne_zero.mpr hc)) h.jn)
      (pow_ne_zero _ ha)) (pow_ne_zero _ hc)
  rw [zoomed,entry_dilate]
  change u*(a^2*(-c)^3)*_ = _
  ring

end J2.Twelve375
