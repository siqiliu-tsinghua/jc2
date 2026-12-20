module

public import J2.ThreeNinetyOne.Eleven.Vanish
public import J2.Residue.Linear

/-! # Isolating the positive residue at the elevenfold point -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open MvPolynomial Residue

variable {K : Type*} [Field K]
    {P Q R S T : Plane K} {a b c d e s β J u v : K} {m n i j k t : ℕ}

theorem slide_value (h : Value P Q m n i v) (hm : 0 < m)
    (p : Polynomial K) (hp : p.coeff 0 = 0) :
    Value (subst (x K) (y K+along p) P) (subst (x K) (y K+along p) Q) m n i v := by
  obtain ⟨B,R,hw,hb,hr⟩ := h
  obtain ⟨V,H,Z,T,hc,hp',hq⟩ := hw.data
  let t := subst (x K) (y K+along p)
  have he (W : Plane K) : border (t W) = border W := by
    unfold t
    rw [border_subst]
    simp [border_along,← Polynomial.coeff_zero_eq_eval_zero,hp]
  have ht {W : Plane K} {l : ℕ} (hh : Bound (axis 1) W l) : slice (t W) l = slice W l := by
    unfold t
    rw [show y K+along p = moveY (-p) by simp [moveY],hh.slice_moveY]
  have hv : Bound (axis 1) (y K+along p) (axis 1 1) :=
    (bound_y K _).add ((along_bound p).mono (by decide))
  refine ⟨t B,t R,⟨⟨hw.monic.bound.subst (bound_x _ _) hv,
    (ht hw.monic.bound).trans hw.monic.top⟩,hw.low.subst (bound_x _ _) hv,
    t V,t H,t Z,t T,by rwa [he,he],?_,?_⟩,(he _).trans hb,?_⟩
  · simp [t,hp']
  · simp [t,hq]
  · have hR : Bound (axis 1) R (↑(m-1:ℕ)) := by rw [Nat.cast_sub hm,Nat.cast_one]; exact hw.low
    rw [← slice_coeff,ht hR,slice_coeff,hr]


theorem light_zero {p : Polynomial K} (ht : p.coeff 0 = -β)
    (hp : Light 24 P p) (hq : Light 30 Q p) (hi : i ≤ 7)
    (h : Value (center (-β) P) (center (-β) (T*Q)) 4 200 i v) : v = 0 := by
  let g := p+Polynomial.C β
  have hg : g.coeff 0 = 0 := by simp [g,ht]
  have he (W : Plane K) : subst (x K) (y K+along g) (center (-β) W) =
      subst (x K) (y K+along p) W := by
    rw [center,subst_subst,subst_x,map_add,subst_y,subst_C]
    simp [g,add_assoc]
  have hv := slide_value h (by decide) g hg
  rw [he,he,map_mul] at hv
  by_contra hx
  have hn : x K^30 ∣ zoom 6 1 (subst (x K) (y K+along p) T * subst (x K) (y K+along p) Q) := by
    rw [map_mul,zoom_eq (a := 6) (b := 1) (m := 30) hq]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have := hv.zoom_min hx (by decide) (by decide : 0 < 6) (by decide : 0 < 1)
    hp hn (by decide)
  omega

theorem Input.isolate (h : Input P Q R β J) (ht : Table P (T*Q) S 48 n 2)
    (hi : i ≤ 7) (hz : entry S i 47 = 0) : Value P (T*Q) 44 200 i 0 := by
  have hv : AtIndex P (T*Q) (44+4) 200 i 0 := ⟨_,_,ht.forward 200,hz⟩
  have hb : border P = Polynomial.C 1*((Polynomial.X-Polynomial.C 0)^44*
      (Polynomial.X-Polynomial.C (-β))^4) := by
    rw [h.data.first,mul_pow,← pow_mul]
    simp
  obtain ⟨u,v,hu,hv,he⟩ := hv.split (by decide) (by decide) (by omega) one_ne_zero
    (Ne.symm (neg_ne_zero.mpr h.nz)) hb
  obtain ⟨p,hp,h₁,h₂⟩ := h.light
  rw [light_zero hp h₁ h₂ hi hv,add_zero] at he
  rw [← he] at hu
  simpa [center] using hu

end J2.ThreeNinetyOne.Eleven
