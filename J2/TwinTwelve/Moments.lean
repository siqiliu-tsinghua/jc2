module

public import J2.TwinTwelve.Weight
public import J2.TwinTwelve.Finite

/-! # The first four moments vanish by weighted division on the original table -/

@[expose] public section
noncomputable section
namespace J2.TwinTwelve
open Polynomial Residue Cover Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H : Plane K} {f : K[X]} {a b z J : K}
    {B R G W T : Plane K} {v w α β : K} {i j k l d e n : ℕ}

namespace Frame
variable (h : Frame P Q f a b J)
include h

theorem origin (hr : Low R k) (hq : P ∣ Q-R) (hw : MonicY W l)
    (hd : k+l = 56) (hk : 0 < k) (hi : i ≤ 35) (hs : Quiet P Q W a i) :
    Value P (W*Q) 8 320 i (entry R i (k-1)) := by
  have hh := whole h.monic
    (show Low (R*W) 56 from (hr.mul hw.bound).mono (by omega))
    (show P ∣ W*Q-R*W by rw [mul_comm R,← mul_sub]; exact dvd_mul_of_dvd_right hq _) 320
  obtain ⟨g,U,V,t,hm,hg,_,he,hV,hU,ht,hx⟩ := hh.at_root h.face.first h.face.monic
    h.face.degree h.axis (by decide) (by decide) (by decide) (by omega : i < 320)
  have hg' (z : K) (hz : z^2 = a^2) : g.rootMultiplicity z = 12 := by
    have hn : z ≠ 0 := fun h0 => pow_ne_zero 2 h.ne (by rw [← hz,h0]; simp)
    have ho := h.roots z hz
    rw [he,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hm.ne_zero),
      rootMultiplicity_eq_zero (p := (X-C 0)^4) (by simp [IsRoot,hn]),zero_add] at ho
    exact ho
  have hv : entry V i (2*(28-4)-1) = 0 := by
    by_contra hn
    obtain ⟨z,m,B,G,hm',_,hz,_,hb,he',hh'⟩ :=
      hV.local_pole (by decide) (by omega : i < 320) hn
    rw [hU,order_pow hm.ne_zero] at hz
    have hl := either_root hm hg (hg' a rfl) (hg' (-a) (neg_sq a))
      (fun he => h.ne (by linear_combination he/2)) (v := z) (by omega)
    have ha := sq_eq_sq_iff_eq_or_eq_neg.mpr hl
    rw [hg' z ha] at hz
    subst m
    exact hh' (hs z ha _ ⟨B,G,hb,he',rfl⟩)
  have hc := cross hr hw hk
  rw [hd] at hc
  rw [hv,add_zero,← slice_coeff,hc,slice_coeff] at hx
  rw [hx]
  simpa [center] using ht

theorem trim (hr : Low R k) (hq : P ∣ Q-R) (hl : Level (dir 1 1) R 84)
    (hw : MonicY W l) (hd : k+l = 56) (hk : l ≤ 3)
    (hs : ∀ i ≤ 29+l, Quiet P Q W a i) : Low R (k-1) := by
  apply low_iff.mpr
  intro j hj
  by_cases hj' : k ≤ j
  · exact low_iff.mp hr j hj'
  rw [show j = k-1 by omega]
  ext i
  rw [slice_coeff,coeff_zero]
  by_cases hi : i ≤ 29+l
  · have hv := (h.origin hr hq hw hd (by omega) (by omega) (hs i hi)).shift
      (by decide) (by decide : 0 < 3) (-b)
    rw [map_mul] at hv
    exact hv.early (n := 12) (by decide) (by decide : 0 < 7) (by decide : 0 < 1)
      h.left.low (((nonpos _ 7 1).mul h.right.low).mono (by decide)) (by omega) (by decide)
  by_contra hn
  have hh := hl _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right,dir_one] at hh
  omega

theorem four (h₀ : ∀ i ≤ 31, Absorbs P Q a 1 i)
    (h₁ : ∀ i ≤ 32, Absorbs P Q a (ray a 0 0) i)
    (hw : MonicY W 4) (hs : Quiet P Q W a 35) :
    Value P (W*Q) 8 320 35 0 := by
  obtain ⟨L,R,he,hr,_,hl⟩ := h.monic.divide_level (by decide) h.left.top h.right.top
    le_rfl (h.right.top.axis_of_level (by decide))
  have hq : P ∣ Q-R := ⟨L,by rw [he,add_sub_cancel_right]⟩
  have hy : MonicY (y K) 1 :=
    ⟨by simpa using bound_y_pow K 1,by simpa using slice_y_pow (K := K) 1 1⟩
  have h₅ : Low R 55 := h.trim hr hq hl (hy.pow 0) rfl (by decide)
    (fun i hi => h.quiet (h₀ i (by omega)) (one_dvd _) (one_dvd _))
  have h₄ : Low R 54 := h.trim h₅ hq hl hy rfl (by decide)
    (fun i hi => h.quiet (h₀ i (by omega)) (one_dvd _) (one_dvd _))
  have h₃ : Low R 53 := h.trim h₄ hq hl (hy.pow 2) rfl (by decide)
    (fun i hi => h.quiet (h₀ i (by omega)) (one_dvd _) (one_dvd _))
  have hₖ := (ray_monic a 0 0).mul (ray_monic (-a) 0 0)
  have hf : flipY (ray (-a) 0 0) = -ray a 0 0 := by simpa using ray_flip a 0 0
  have h₂ : Low R 52 := h.trim h₃ hq hl (hₖ.mul hy) rfl (by decide) (by
    intro i hi
    apply h.quiet (h₁ i (by omega))
    · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    rw [map_mul,map_mul,hf]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_neg.mpr (dvd_refl _)) _) _)
  have hv := h.origin h₂ hq hw rfl (by decide) le_rfl hs
  have hz : entry R 35 (52-1) = 0 := by
    by_contra hn
    have hh := hl _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_dir,idx_left,idx_right,dir_one] at hh
    norm_num at hh
  rwa [hz] at hv

end Frame

theorem Halves.exclude (s : Halves (center a P) (center a Q) H z w)
    (h : Frame P Q f a b J) : False := by
  obtain ⟨W,hw,hn,hs,h₀,h₁⟩ := s.weights h
  exact s.impossible h hn (h.four h₀ h₁ hw hs)

end J2.TwinTwelve
