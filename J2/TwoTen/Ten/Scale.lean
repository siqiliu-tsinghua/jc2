module

public import J2.TwoTen.Ten.Upper
public import J2.OneFortySeven.Scale

/-! # Normalizing the ramified pair to the two roots ±1 -/

@[expose] public section
noncomputable section
namespace J2.TwoTen.Ten
open MvPolynomial Residue Cluster

variable {K : Type*} [Field K] {P Q : Plane K} {s E r k : ℕ} {δ b z : K}

theorem Box.scale (h : Box P E r δ) (hb : b ≠ 0) :
    Box (dilate b 1 1 P) E r (b*δ) := by
  refine ⟨h.degree.dilate _ _ _,h.side.dilate _ _ _,?_,fun e =>
    (h.half ((mul_eq_zero.mp e).resolve_left hb)).dilate _ _ _,h.inner.dilate _ _ _⟩
  have hh : move (b*δ) (dilate b 1 1 P) = dilate b 1 1 (move δ P) := by
    simp [move,dilate,subst_subst,shiftY,mul_left_comm,mul_assoc]
  rw [hh]
  exact h.other.dilate _ _ _

theorem zoom_half (h : Bound (inward 1 2) P (-↑k)) :
    zoom 1 2 P = x K^k*focus 1 2 k P := by
  simpa [focus] using zoom_eq (a := 1) (b := 2) (m := k) h

theorem scale_half (h : Bound (inward 1 2) P (-↑k)) (hb : b ≠ 0) :
    focus 1 2 k (dilate (b⁻¹^2) 1 1 P) = dilate b⁻¹ b (b⁻¹^k) (focus 1 2 k P) := by
  apply mul_left_cancel₀ (pow_ne_zero k (show x K ≠ 0 from X_ne_zero _))
  rw [← zoom_half (h.dilate _ _ _),dilate,dilate,zoom,map_mul,subst_C,map_one,one_mul,
    subst_subst,map_mul,subst_C,subst_x,one_mul,subst_y,pow_one]
  have hh := congrArg (subst (C b⁻¹*x K) (C b*y K)) (zoom_half h)
  rw [zoom,subst_subst,map_pow,subst_x,map_mul,pow_one,subst_x,subst_y,
    map_mul,map_pow,subst_x,mul_pow,mul_pow,← map_pow,← map_pow,
    mul_mul_mul_comm (C b⁻¹),← map_mul,inv_mul_cancel₀ hb,map_one,one_mul] at hh
  rw [hh]
  ring

structure Ready (s : ℕ) (δ z b : K) (P : Plane K) : Prop where
  box : Box P (6*s) (2*s) δ
  edge : border P = (Polynomial.X^10*(Polynomial.X+Polynomial.C z)^2)^s
  pair_eq : border (focus 1 2 (2*(6*s)-2*s) P) = (pair z b)^s
  inside : Bound (inward 1 3) (center b (focus 1 2 (2*(6*s)-2*s) P)) (-(5*(s:ℤ)))

theorem Ready.scale (h : Ready s δ z b P) (hb : b ≠ 0) :
    Ready s (b⁻¹^2*δ) z 1 (dilate (b⁻¹^2) 1 1 P) := by
  refine ⟨h.box.scale (pow_ne_zero _ (inv_ne_zero hb)),by simp [border_dilate,h.edge],?_,?_⟩
  · rw [scale_half h.box.inner hb,border_dilate,h.pair_eq,
      show 2*(6*s)-2*s = 10*s by omega,pow_mul,map_pow,Polynomial.pow_comp,← mul_pow]
    congr 1
    simp only [pair,Polynomial.mul_comp,Polynomial.pow_comp,Polynomial.C_comp,Polynomial.add_comp,
      Polynomial.sub_comp,Polynomial.X_comp,map_one]
    rw [show (Polynomial.C b*Polynomial.X-Polynomial.C b)*(Polynomial.C b*Polynomial.X+Polynomial.C b) =
      Polynomial.C b^2*((Polynomial.X-1)*(Polynomial.X+1)) by ring,
      mul_pow,← pow_mul,← map_pow,show 2*5 = 10 by decide,mul_left_comm (Polynomial.C (z^2)),← mul_assoc,
      ← map_mul,← mul_pow,inv_mul_cancel₀ hb,one_pow,map_one,one_mul]
  · rw [scale_half h.box.inner hb]
    have he (V : Plane K) (t : K) : center 1 (dilate b⁻¹ b t V) =
        dilate b⁻¹ b t (center b V) := by
      simp [dilate,center,subst_subst,mul_add]
    rw [he]
    exact h.inside.dilate _ _ _

theorem Ready.upper [CharZero K] (h : Ready s δ z 1 P) :
    Upper s 1 z (chart (6*s) δ P) := by
  have ht := h.box.heavy_bound (by omega) one_ne_zero h.inside
  have he := h.box.heavy_top rfl rfl h.pair_eq
  rw [one_pow] at ht he
  exact ⟨h.box.small,h.box.large,ht,he⟩

open Polynomial in
theorem Ready.light (h : Ready s δ z 1 P) (hz : z ≠ 0) :
    Starts (center (-z)⁻¹ (atZ (6*s) 1 (chart (6*s) δ P))) (2*s) := by
  apply h.box.light hz _ h.edge (by omega)
  rw [h.edge,natDegree_pow,natDegree_mul (pow_ne_zero _ X_ne_zero)
    (pow_ne_zero _ (monic_X_add_C z).ne_zero),natDegree_X_pow,natDegree_pow,natDegree_X_add_C]
  omega

theorem prepare [CharZero K] [IsAlgClosed K] {R : Plane K} {J : K}
    (g : Input P Q R z J) (hz : z ≠ 0) :
    ∃ U V δ κ, Ready 3 δ z 1 U ∧ Ready 5 δ z 1 V ∧ κ ≠ 0 ∧
      localJac 18 30 U V = C κ*x K^46 := by
  obtain ⟨U,V,W,δ,b,h,t,hp,hq⟩ := support g hz
  have hl := t.term b (.inl rfl)
  have u : Ready 3 δ z b U := ⟨hp,h.first,t.first,hl.first⟩
  have v : Ready 5 δ z b V := ⟨hq,h.second,t.second,hl.second⟩
  refine ⟨_,_,_,_,u.scale t.nz,v.scale t.nz,?_,localJac_dilate h.equation (b⁻¹^2) 1 1 1⟩
  exact mul_ne_zero (by simpa using g.jn) (pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero t.nz)))

end J2.TwoTen.Ten
