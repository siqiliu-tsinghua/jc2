module

public import J2.Five400.Gauge
public import J2.Residue.Dilate
public import J2.OneFortySeven.Scale

/-! # Return the three low variations to the original terminal coordinates -/

@[expose] public section
noncomputable section
namespace J2.Five400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}

variable [CharZero K] [IsAlgClosed K]


open FourClusters (atCurve atCurve_border)
open MvPolynomial (pderiv)
open GD (Agree)

variable {M : Plane K → K[X]}


variable {o : Fin 5 → Point K} {b₀ : Point K}
    {ζ μ η : Fin 5 → K[X]} {ξ : Fin 5 → K}

variable {h : K}

namespace Variation

omit [IsAlgClosed K] in
theorem low (d : Variation U V T f h J) : X^3 ∣ slice U 0 := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [slice_coeff]
  interval_cases i
  · rw [d.small]; rfl
  · exact d.firstThree.1
  · exact d.secondThree.1

omit [IsAlgClosed K] in
theorem ratio (d : Variation U V T f h J) :
    Agree 4 (C (3*h+3)*slice V 0) (C (4*h+8/3)*(f*slice U 1)) := by
  refine Agree.trans ?_ ((Agree.refl _).mul (d.residue.mul (.refl _)))
  apply Agree.of_coeff
  intro i hi
  obtain ⟨_,_,_,_,t₀⟩ := d.constantRow
  obtain ⟨u₁,_,_,v₁,_,_,_,t₁⟩ := d.gaugeOne
  obtain ⟨u₂,_,_,v₂,_,_,_,t₂⟩ := d.gaugeTwo
  obtain ⟨u₃,_,_,v₃,_,_,_,t₃⟩ := d.gaugeThree
  rw [coeff_C_mul,coeff_C_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k l => (slice T 0).coeff k * (slice U 1).coeff l)]
  interval_cases i <;>
    norm_num [Finset.sum_range_succ,slice_coeff,d.small,d.large,leftEdge,rightEdge,
      t₀,u₁,u₂,u₃,v₁,v₂,v₃,t₁,t₂,t₃] <;> ring

end Variation

section
omit [CharZero K] [IsAlgClosed K]

private theorem read_scaled (a b t : K) (ha : a ≠ 0) (ht : t ≠ 0)
    (hr : AtIndex U V 9 64 i u) :
    AtIndex (dilate 1 t a U) (dilate 1 t b V) 9 64 i (b/(a*t)*u) := by
  obtain ⟨B,R,h,rfl⟩ := hr
  refine ⟨_,_,h.scale 1 ht ha b,?_⟩
  rw [entry_dilate,one_pow,one_mul]
  norm_num
  field_simp
  simp

private theorem dilate_y (a t : K) (ht : t ≠ 0) (P : Plane K) :
    y K*dilate 1 t a P = dilate 1 t (a/t) (y K*P) := by
  rw [dilate,dilate,map_mul,subst_y]
  have hc : MvPolynomial.C (a/t)*MvPolynomial.C t = (MvPolynomial.C a : Plane K) := by
    rw [← map_mul,div_mul_cancel₀ _ ht]
  linear_combination -y K*subst (MvPolynomial.C 1*x K) (MvPolynomial.C t*y K) P * hc

private theorem scaled_column (t a : K) (P : Plane K) (j : ℕ) :
    slice (dilate 1 t a P) j = C (a*t^j)*slice P j := by
  ext i
  rw [coeff_C_mul,slice_coeff,slice_coeff,entry_dilate,one_pow,one_mul]

end


structure Balance (U V : Plane K) (f : K[X]) (r h J : K) : Prop where
  root : 6*h^2 = 1
  source : J = -4*(3*h+3)*(4*h+8/3)*r^2*(f.eval 0)^5
  low : X^3 ∣ slice U 0
  ratio : Agree 4 (C (3*h+3)*slice V 0) (C (4*h+8/3)*(f*slice U 1))

omit [IsAlgClosed K] in
theorem Variation.balance (ht : t ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a*b*t*(r^2*(f.eval 0)^5) = 1)
    (g : Variation (dilate 1 t a U) (dilate 1 t b V) T (C (b/(a*t))*f) h (a*b*t*J)) :
    Balance U V f r h J := by
  refine ⟨g.root,?_,?_,?_⟩
  · linear_combination (r^2*(f.eval 0)^5)*g.source - J*hab
  · have he := g.low
    rw [scaled_column,pow_zero,mul_one] at he
    apply X_pow_dvd_iff.mpr
    intro i hi
    have ho := X_pow_dvd_iff.mp he i hi
    rw [coeff_C_mul] at ho
    exact (mul_eq_zero.mp ho).resolve_left ha
  · have he := g.ratio
    rw [scaled_column,scaled_column,pow_zero,pow_one,mul_one,
      mul_mul_mul_comm (C (b/(a*t))),← map_mul,div_mul_cancel₀ _ (mul_ne_zero ha ht),
      mul_left_comm (C (3*h+3)),mul_left_comm (C (4*h+8/3))] at he
    apply Agree.of_coeff
    intro i hi
    have ho := he.coeff hi
    apply mul_left_cancel₀ hb
    simpa only [coeff_C_mul] using ho

theorem balance_of (hu : Bound (dir (-1) 5) U 45) (hv : Bound (dir (-1) 5) V 60)
    (hl : Leading (border U) (border V) r (f.eval 0) J)
    (hr : ∀ i < 4, AtIndex U V 9 64 i (f.coeff i))
    (hs : ∀ i < 4, AtIndex U (y K*V) 9 64 i 0)
    (he : localJac 3 4 U V = MvPolynomial.C J) :
    ∃ h, Balance U V f r h J := by
  obtain ⟨t,ht,hrt,H⟩ := hl.normalize
  have hn := hl.rn
  let a := (r^3*t^9)⁻¹
  let b := (r^4*t^12)⁻¹
  have ha : a ≠ 0 := by unfold a; positivity
  have hb : b ≠ 0 := by unfold b; positivity
  have hj : localJac 3 4 U V = MvPolynomial.C J*x K^0 := by simpa using he
  have hj' := localJac_dilate hj 1 t a b
  rw [pow_zero,pow_zero,mul_one,mul_one] at hj'
  have hh : Leading (border (dilate 1 t a U)) (border (dilate 1 t b V)) 1 1 (a*b*t*J) := by
    rw [border_dilate,border_dilate]
    exact H
  obtain ⟨T,h,g⟩ := variation (f := C (b/(a*t))*f) (hu.dilate 1 t a) (hv.dilate 1 t b) hh
    (fun i hi => by rw [coeff_C_mul]; exact read_scaled _ _ _ ha ht (hr i hi))
    (fun i hi => by
      rw [dilate_y _ _ ht]
      simpa only [mul_zero] using read_scaled a (b/t) t ha ht (hs i hi)) hj'
  refine ⟨h,g.balance ht ha hb ?_⟩
  rw [← hrt]
  unfold a b
  field_simp

theorem Fitted.balance (g : Fitted P Q R G f l J M o) (i : Fin 5) :
    ∃ h, Balance (o i).U (o i).V (weights o i) (amplitude f 4 (o i).z*(o i).d) h J := by
  have d := g.sites i
  refine balance_of d.t.bp d.t.bq (g.leading i) ?_ ?_ d.t.equation
  · intro k _
    simpa only [one_mul] using d.res.read 1 k
  · intro k hk
    have H := g.centered_moment i (m := 1) (.inl rfl) (le_refl 6) (by decide)
    rw [pow_one] at H
    have he := d.res.read (y K) k
    rw [X_pow_dvd_iff.mp H k (by omega)] at he
    exact he

end J2.Five400
