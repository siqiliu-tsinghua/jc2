module

public import J2.FoldPlane.Contact
public import J2.OneFortySeven.Scale
public import J2.Fold.Reduction

/-! # Keeping contact under the two independent changes of scale -/

@[expose] public section
noncomputable section
namespace J2.FoldPlane
open MvPolynomial Residue Fold

variable {K : Type*} [Field K] {P Q R U V W : Plane K} {J b z : K}
    {i j k m n r s a d : ℕ}
variable {H : Polynomial K} {A B D E M N : Plane K}
variable {T Z : Plane K} {c t u v : K}

theorem tab_dilate (P : Plane K) (t u c : K) :
    tab (dilate t u c P) = scale c u t (tab P) := by
  funext k m
  rw [tab,entry_dilate,scale,tab]; ring

theorem Agree.dilate (t u c : K) (h : Agree n P Q) :
    Agree n (J2.dilate t u c P) (J2.dilate t u c Q) := by
  obtain ⟨D,hd⟩ := h
  rw [Agree,J2.dilate,J2.dilate,← mul_sub,← map_sub,hd,map_mul,map_pow,subst_x,mul_pow]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _

theorem Contact.dilate (h : Contact P W H) (ht : t ≠ 0) (hu : u ≠ 0)
    (hz : z ≠ 0) (hc : c ≠ 0) :
    Contact (J2.dilate t u (z^2) P) (J2.dilate t u (z^2*c) W)
      (Polynomial.C z*H.comp (Polynomial.C u*Polynomial.X)) := by
  obtain ⟨A,B,M,R,J,hj,rfl,ha,hp,hw,he⟩ := h
  let j := z^4*t^6*J*u^6/c
  refine ⟨J2.dilate t u z A,J2.dilate t u (z^2*t^3) B,
    J2.dilate t u c M,J2.dilate t u (z^3*t^6) R,j,
    by simp [j,hz,ht,hj,hu,hc],border_dilate _ _ _ _,ha.dilate _ _ _,?_,?_,?_⟩
  · apply (hp.dilate t u (z^2)).trans
    apply Agree.of_eq
    simp only [J2.dilate,map_add,map_mul,map_pow,subst_x]
    ring
  · apply (hw.dilate t u (z^2*c)).trans
    apply Agree.of_eq
    simp only [J2.dilate,map_mul,map_pow]
    ring
  have hh : J2.dilate t u (z^2*t^3) B ^ 2 = J2.dilate t u (z^4*t^6) (B^2) := by
    simp only [J2.dilate,map_mul,map_pow]; ring
  rw [hh]
  apply (he.dilate t u (z^4*t^6)).trans
  apply Agree.of_eq
  have ha : (C j:Plane K)*C c = C z^4*C t^6*C J*C u^6 := by
    rw [← map_mul,show j*c = z^4*t^6*J*u^6 from div_mul_cancel₀ _ hc]
    simp only [map_mul,map_pow]
  simp only [J2.dilate,map_add,map_mul,map_pow,subst_C,subst_y]
  linear_combination -(y K)^6*(subst (C t*x K) (C u*y K) M)*ha

end J2.FoldPlane
