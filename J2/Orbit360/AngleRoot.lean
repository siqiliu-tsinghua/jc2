module

public import J2.Orbit360.Principal
public import J2.Orbit360.Rescale

/-! # A quartic equation for the normalized terminal angle -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q E G U L A : Plane K} {F f D : K[X]}
    {J γ δ ρ η a b c s z : K} {u : Finset K} {v : K → K}
    {i j k l m n p q r : ℕ}
open ClockReduction
open scoped Classical

def angle (z : K) := 2*z^4+4*z^3+15*z^2+16*z+8

structure Lead (E G : Plane K) (J z p e : K) : Prop where
  root : angle z = 0
  simple : z*p = z-1
  pair : 2*(z+1)*e = -9
  e1 : entry E 0 1 = 3*p
  e2 : entry E 0 2 = 3*p^2+e
  e3 : entry E 0 3 = p^3+p*e+e
  e4 : entry E 0 4 = (z+2)*e^2/9+p*e
  g1 : entry G 0 1 = 4*p
  g2 : entry G 0 2 = 4*e/3+6*p^2
  g3 : entry G 0 3 = 8*e*p/3+4*e/3+4*p^3
  g4 : entry G 0 4 = 4*entry E 0 4/3+2*e^2/9+4*e*p^2/3+4*e*p/3+p^4
  g5 : entry G 0 5 = 4*entry E 0 4*p/3+4*e^2/9
  last : J = 2*entry E 0 4*entry G 0 5

variable [CharZero K]

set_option maxHeartbeats 1000000 in
theorem angle_root {p e d u v w y t : K}
    (h : TwoHundred.Scalars (3*p) (3*p^2+e) (p^3+p*e+e) d u v w y t)
    (he : e ≠ 0) (hd : d = (z+2)*e^2/9+p*e) :
    angle z = 0 ∧ z*p = z-1 ∧ 2*(z+1)*e = -9 ∧ u = 4*p ∧ v = 4*e/3+6*p^2 ∧
    w = 8*e*p/3+4*e/3+4*p^3 ∧ y = 4*d/3+2*e^2/9+4*e*p^2/3+4*e*p/3+p^4 ∧
    t = 4*d*p/3+4*e^2/9 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,_⟩ := h
  have hu : u = 4*p := by linear_combination -h₁/3
  subst u
  have hv : v = 4*e/3+6*p^2 := by linear_combination -h₂/6
  subst v
  have hw : w = 8*e*p/3+4*e/3+4*p^3 := by linear_combination -h₃/9
  subst w
  have hy : y = 4*d/3+2*e^2/9+4*e*p^2/3+4*e*p/3+p^4 := by linear_combination -h₄/12
  subst y
  have ht : t = 4*d*p/3+4*e^2/9 := by linear_combination -h₅/15
  subst t d
  have h₉ : 2*(z+1)*e = -9 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 he)
    linear_combination 9/4*h₆
  have hp : z*p = z-1 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 he)
    linear_combination e^2*p*h₉-27/4*h₇
  refine ⟨?_,hp,h₉,rfl,rfl,rfl,rfl,rfl⟩
  have hz : z ≠ 0 := by intro hh; rw [hh] at hp; norm_num at hp
  have hz' : z+1 ≠ 0 := by intro hh; rw [hh] at h₉; norm_num at h₉
  have h₈' :
      4*(4*e^2*z^2 + 22*e^2*z + 28*e^2 + 9*e*p^2*z + 18*e*p^2 + 81*e*p*z +
        135*e*p - 81*e + 405*p^2) = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 he)
    linear_combination 243*h₈
  have hc : p = (z-1)/z := (eq_div_iff hz).mpr ((mul_comm _ _).trans hp)
  have hf : e = -9/(2*(z+1)) := (eq_div_iff (by exact mul_ne_zero (by norm_num) hz')).mpr
    ((mul_comm _ _).trans h₉)
  rw [hc,hf] at h₈'
  unfold angle
  field_simp at h₈'
  linear_combination h₈'/648

theorem Profile.normalize (h : Profile E G U L A J F D) (hJ : J ≠ 0) (hf : F.eval 0 ≠ 0) :
    ∃ η : K, η ≠ 0 ∧ ∀ ρ : K, ∃ z p e,
      Lead (dilate ρ η ((F.eval 0)⁻¹^3) E) (dilate ρ η ((F.eval 0)⁻¹^4) G)
        ((F.eval 0)⁻¹^7*η^9*J) z p e := by
  let s := (F.eval 0)⁻¹
  have hs : s ≠ 0 := inv_ne_zero hf
  have hf' (ρ : K) : (C s*Good.dilate ρ F).coeff 0 = 1 := by
    rw [coeff_C_mul,Good.coeff_dilate,pow_zero,mul_one,coeff_zero_eq_eval_zero]
    exact inv_mul_cancel₀ hf
  have h₀ := ((h.scale 1 1 s).top (by simp [hs,hJ]) (hf' _)).1
  obtain ⟨p,e,b,he,hb,h₁,h₂,h₃,_⟩ := TwoHundred.Scalars.read h₀
  let η := e/b
  have hη : η ≠ 0 := div_ne_zero he hb
  refine ⟨η,hη,fun ρ => ?_⟩
  obtain ⟨ht,hj⟩ := (h.scale ρ η s).top (by simp [hs,hη,hJ]) (hf' _)
  let p' := p*η
  let e' := e*η^2
  have he' : e' ≠ 0 := mul_ne_zero he (pow_ne_zero _ hη)
  let E' := dilate ρ η (s^3) E
  have ha : entry E' 0 1 = 3*p' := by
    simp only [E',entry_dilate,pow_zero,one_pow,one_mul,mul_one,p'] at h₁ ⊢
    linear_combination η*h₁
  have hd : entry E' 0 2 = 3*p'^2+e' := by
    simp only [E',entry_dilate,pow_zero,one_pow,one_mul,mul_one,p',e'] at h₂ ⊢
    linear_combination η^2*h₂
  have hc : entry E' 0 3 = p'^3+p'*e'+e' := by
    simp only [E',entry_dilate,pow_zero,one_pow,one_mul,mul_one,p',e'] at h₃ ⊢
    have hy : b*η = e := mul_div_cancel₀ _ hb
    linear_combination η^3*h₃+η^2*hy
  obtain ⟨z,hz⟩ : ∃ z : K, entry E' 0 4 = (z+2)*e'^2/9+p'*e' :=
    ⟨9*(entry E' 0 4-p'*e')/e'^2-2,by field_simp;ring⟩
  unfold Top at ht
  rw [show entry (dilate ρ η (s^3) E) 0 1 = _ from ha,hd,hc] at ht
  obtain ⟨hu,hp,hq,hv,hw,hy,hi,hk⟩ := angle_root ht he' hz
  exact ⟨z,p',e',hu,hp,hq,ha,hd,hc,hz,hv,hw,hy,hi,hk,hj⟩

end J2.Orbit360
