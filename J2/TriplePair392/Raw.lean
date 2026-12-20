module

public import J2.TriplePair392.Split

/-! # Two centers and the horizontal degree cap -/

@[expose] public section
noncomputable section
namespace J2.TriplePair392
open Polynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α γ : K} {e i j k l m n r : ℕ}

open Twisted

def req (e i : ℕ) := (5*i+2-e)/3

structure Raw (P : Plane K) (e : ℕ) : Prop where
  bound : Bound (axis 0) P (↑(e*2:ℕ))
  lead : ∃ z : K, z ≠ 0 ∧ coeffX P (e*2) = C z*quad K^(e*3)
  dvd : ∀ i, quad K^(req e i) ∣ coeffX P i

private theorem single_dvd (h : Bound (dir 5 (-3)) P e) (i : ℕ) :
    (X:Polynomial K)^(req e i) ∣ coeffX P i := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [coeffX_coeff]
  by_contra hn
  have := h _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right] at this
  unfold req at hj
  omega

private theorem center_dvd {z : K} (h : Bound (dir 5 (-3)) (Residue.center z P) e) (i : ℕ) :
    (X-C z)^(req e i) ∣ coeffX P i := by
  obtain ⟨F,hF⟩ := single_dvd h i
  rw [coeffX_center] at hF
  have h₁ := congrArg (fun p : Polynomial K => p.comp (X-C z)) hF
  simp only [comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X,mul_comp,pow_comp] at h₁
  exact ⟨_,h₁⟩

private theorem quad_dvd [CharZero K] (h₁ : Bound (dir 5 (-3)) (Residue.center 1 P) e)
    (h₂ : Bound (dir 5 (-3)) (Residue.center (-1) P) e) (i : ℕ) :
    quad K^(req e i) ∣ coeffX P i := by
  have hc := Residue.coprime_linear (v := X-C (-1:K)) (z := 1) (by norm_num)
  have he : quad K = (X-C 1)*(X-C (-1:K)) := by simp [quad]; ring
  rw [he,mul_pow]
  exact hc.pow.mul_dvd (center_dvd h₁ _) (center_dvd h₂ _)


variable [CharZero K]

private theorem two (h₁ : Bound (dir 5 (-3)) (Residue.center 1 P) e)
    (h₂ : Bound (dir 5 (-3)) (Residue.center (-1) P) e)
    (h : Bound (dir 1 2) P (↑(e*14:ℕ))) (hn : coeffX P (e*2) ≠ 0) :
    Raw P e := by
  have hd := quad_dvd h₁ h₂
  refine ⟨bound_of_coeffX ?_,?_,hd⟩
  · intro i hi
    by_contra hz
    have ht := natDegree_le_of_dvd (hd i) hz
    rw [natDegree_pow,quad_degree,req] at ht
    have hne : entry P i (coeffX P i).natDegree ≠ 0 := by
      rw [← coeffX_coeff,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hz
    have hw := h _ (MvPolynomial.mem_support_iff.mpr hne)
    rw [wt_dir,idx_left,idx_right] at hw
    omega
  · have ht := hd (e*2)
    rw [show req e (e*2) = e*3 by unfold req; omega] at ht
    refine scalar_of_dvd hn ht ?_
    rw [natDegree_pow,quad_degree]
    exact row_cap h (by omega)

open MvPolynomial in
private theorem edge (h : Side P e a c d) (ha : a ≠ 0)
    (hh : Bound (inward 13 5) (near a t u P) (-(↑(69*e:ℕ):ℤ))) :
    Bound (dir 5 (-3)) (out a t u e P) e :=
  (h.read ha (by decide : 3 < 5*2) (n := e) (m := 69*e) (by omega)
    (show zoom (5*2+3) 5 (near a t u P) = _ from zoom_eq (a := 13) (b := 5) hh)).bound

open MvPolynomial in
theorem from_sides (h : Side P e a c d) (ha : a ≠ 0) (he : 0 < e)
    (hu : Triple (near a t u P) e) (hv : Triple (near a t v P) e) (hs : u ≠ v) :
    Raw (dilate 1 (β a ((u-v)/2)) 1 (out a t ((u+v)/2) e P)) e := by
  let w := (u+v)/2
  let r := β a ((u-v)/2)
  have hr : r ≠ 0 := by simp [r,β,ha,sub_ne_zero.mpr hs]
  have move (l q : K) (he : r*l+β a w = β a q) :
      center l (dilate 1 r 1 (out a t w e P)) = dilate 1 r 1 (out a t q e P) := by
    rw [← scale_center]
    congr 1
    simp only [center,out,change,offset,subst_subst,map_add,map_mul,map_pow,subst_x,subst_y,
      subst_C]
    rw [← map_mul,add_assoc (y K) (MvPolynomial.C (r*l)) (MvPolynomial.C (β a w)),← map_add,he]
  have h₁ := move 1 u (by unfold r w β; ring)
  have h₂ := move (-1) v (by unfold r w β; ring)
  refine two (by rw [h₁]; exact (edge h ha hu.1).dilate _ _ _)
    (by rw [h₂]; exact (edge h ha hv.1).dilate _ _ _) ((h.upper t w).dilate _ _ _) ?_
  have hb : Bound (inward (↑(2:ℕ)) (↑(1:ℕ))) (near a t w P) (-(↑(2*(e*6):ℕ):ℤ)) := by
    have heq : near a t w P = subst (x K) (shiftY 2 (w-u)) (near a t u P) := by
      simp only [near,shiftY,subst_subst,map_add,map_mul,map_pow,map_sub,subst_x,subst_y,subst_C]
      congr 2
      ring
    rw [heq]
    exact hu.2.subst (bound_x _ _) (bound_shiftY (by decide) _)
  intro hz
  have ht := congrArg (fun f : Polynomial K => f.coeff (e*6)) hz
  simp only [coeffX_coeff,entry_dilate,one_pow,one_mul,Polynomial.coeff_zero] at ht
  exact mul_ne_zero (pow_ne_zero _ hr) (h.corner ha he hb) ht

end J2.TriplePair392
