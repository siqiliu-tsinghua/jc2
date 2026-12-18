module

public import J2.Twelve375.Angle
public import J2.Coefficients.Division

/-! # A vertical residue of the second trace -/

@[expose] public section
noncomputable section
namespace J2.Twelve375
open MvPolynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V H R : Plane K} {z a b c J : K}
  {f : Polynomial K} {i j k m n : ℕ}

/-- Numerator of a differential with denominator P², after cancellation of one P. -/
def numerator (P U V : Plane K) :=
  P*(radial 30 U-pderiv 1 V)-C 2*(radial 9 P*U-pderiv 1 P*V)

theorem numerator_source (P Q : Plane K) :
    numerator P (Q*pderiv 1 Q) (Q*radial 15 Q) = C (-2)*(localJac 9 15 P Q*Q) := by
  have he : radial 30 (Q*pderiv 1 Q) = pderiv 1 (Q*radial 15 Q) := by
    have h₀ : pderiv 1 (15:Plane K) = 0 := by
      rw [← map_ofNat (C : K →+* Plane K) 15,pderiv_C]
    norm_num [radial,pderiv_mul,x]
    rw [pderiv_comm 0 1,h₀]
    ring
  rw [numerator,he,localJac,map_neg]
  ring

theorem numerator_remainder (P U V H R : Plane K) :
    numerator P U V - numerator P (U-P^2*H) (V-P^2*R) =
      P^3*(radial 12 H-pderiv 1 R) := by
  norm_num [numerator,radial,pderiv_mul,pderiv_pow,map_ofNat]
  ring

theorem numerator_low (hp : MonicY P 6) (hu : Bound (axis 1) U (↑(11:ℕ)))
    (hv : Bound (axis 1) V (↑(11:ℕ))) :
    Bound (axis 1) (numerator P U V) 17 ∧ entry (numerator P U V) 12 17 = 0 := by
  have h₁ : Bound (axis 1) (radial 30 U - pderiv 1 V) (↑(11:ℕ)) :=
    (hu.radial 30).sub ((hv.partial 1).mono (by decide))
  have h₂ : Bound (axis 1) (pderiv 1 P*V) 16 := ((hp.bound.partial 1).mul hv).mono (by decide)
  have h₃ : Bound (axis 1) (pderiv 1 V) 10 := (hv.partial 1).mono (by decide)
  refine ⟨((hp.bound.mul h₁).sub (((hp.bound.radial 9).mul hu).sub
    (h₂.mono (by decide)) |>.C_mul _)).mono (by decide),?_⟩
  have ht : slice (numerator P U V) 17 = slice (radial 12 U) 11 := by
    rw [numerator,slice_sub,hp.bound.slice_mul h₁,slice_scale,slice_sub,slice_sub,
      (hp.bound.radial 9).slice_mul hu,h₂.slice_zero (by decide),sub_zero,
      slice_radial 9,hp.top,h₃.slice_zero (by decide),sub_zero,
      slice_radial,slice_radial]
    norm_num [map_ofNat]
    ring
  rw [← slice_coeff,ht,slice_coeff,Check.entry_radial]
  norm_num

theorem exact_moment [CharZero K] (hp : MonicY P 6) (hJ : J ≠ 0)
    (hs : localJac 9 15 P Q = C J*(x K^10*U)) :
    ∃ R, Bound (axis 1) (U*Q-P^3*R) 17 ∧ entry (U*Q-P^3*R) 2 17 = 0 := by
  obtain ⟨_,hA⟩ := bound_exists (Q*pderiv 1 Q) (axis 1)
  obtain ⟨_,hB⟩ := bound_exists (Q*radial 15 Q) (axis 1)
  obtain ⟨_,hF⟩ := bound_exists (U*Q) (axis 1)
  obtain ⟨A,_,ha⟩ := (hp.pow 2).divide (by decide) hA
  obtain ⟨B,_,hb⟩ := (hp.pow 2).divide (by decide) hB
  obtain ⟨R,_,hr⟩ := (hp.pow 3).divide (by decide) hF
  refine ⟨R,hr,?_⟩
  let S := numerator P (Q*pderiv 1 Q-P^2*A) (Q*radial 15 Q-P^2*B)
  obtain ⟨hl,he⟩ := numerator_low hp (ha.mono (by decide)) (hb.mono (by decide))
  let T := C (-2*J)*(x K^10*(U*Q-P^3*R))
  let W := C (-2*J)*(x K^10*R)-(radial 12 A-pderiv 1 B)
  have hw : S-T = P^3*W := by
    have hd := numerator_remainder P (Q*pderiv 1 Q) (Q*radial 15 Q) A B
    rw [numerator_source,hs] at hd
    unfold S T W
    rw [map_mul]
    linear_combination -hd
  have hz : W = 0 := by
    by_contra hn
    obtain ⟨u,hu⟩ := top_exists (axis 1) hn
    have ht : Top (axis 1) P 6 := by
      refine ⟨hp.bound,fun h => ?_⟩
      have h₀ := hp.top
      change face (axis 1) (↑(6:ℕ)) P = 0 at h
      rw [slice,stripe,h,map_zero] at h₀
      exact zero_ne_one h₀
    have ht' : Bound (axis 1) T 17 :=
      (((bound_x K _).pow 10).mul hr).C_mul _ |>.mono (by decide)
    have hl' : Bound (axis 1) (S-T) 17 := hl.sub ht'
    rw [hw] at hl'
    have := ((ht.pow 3).mul hu).le hl'
    obtain ⟨i,_,hi⟩ := hu.realized
    rw [wt_axis] at hi
    omega
  rw [hz,mul_zero,sub_eq_zero] at hw
  change entry S 12 17 = 0 at he
  rw [hw,show T = _ from rfl,entry_scale,show
    entry (x K^10*(U*Q-P^3*R)) 12 17 = _ from entry_pad _ 2 17 10] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) hJ)

end J2.Twelve375
