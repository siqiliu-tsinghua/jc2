module

public import J2.Five400.Move

/-! # The tests by the quintic and its square -/

@[expose] public section
noncomputable section
namespace J2.Five400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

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

namespace Fitted

variable (h : Fitted P Q R G f l J M o)

include h

omit [CharZero K] [IsAlgClosed K] in
theorem factor (i : Fin 5) :
    ∃ W : Plane K, pull (o i).p G = x K^6*W ∧
      x K^6 ∣ W-along (atCurve (o i).p (pderiv 1 G))*y K := by
  obtain ⟨T,ht⟩ := taylor (o i).p G
  obtain ⟨p,hp⟩ := (pow_dvd_pow _ (by decide : 12 ≤ 81)).trans (h.fits i)
  rw [hp,map_mul,map_pow,along_X] at ht
  exact ⟨along (atCurve (o i).p (pderiv 1 G))*y K + x K^6*(along p + y K^2*T),
    by rw [ht]; ring,_,by rw [add_sub_cancel_left]⟩

omit [CharZero K] [IsAlgClosed K] in
theorem border_zero (i : Fin 5) : (border G).eval (o i).z = 0 := by
  rw [← (h.sites i).t.root,← atCurve_border,← coeff_zero_eq_eval_zero]
  exact X_pow_dvd_iff.mp (h.fits i) _ (by decide)

theorem vanish (hm : m = 1 ∨ m = 2) (hk : k < 5) : M (G^m*y K^k) = 0 := by
  have hb : Bound (dir 1 1) (G^m*y K^k) (↑(5*m+k:ℕ)) :=
    ((h.quintic.band.bound.pow m).mul ((bound_y K (dir 1 1)).pow k)).mono (by
      rw [dir_one]; omega)
  ext i
  rw [coeff_zero]
  by_cases hi : i < 25
  · exact h.early (by omega) ((h.res 512).read _ i)
  by_cases hj : i < 25+6*m
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hi)
    rw [h.sum (by omega) (by intro he; omega)]
    apply Finset.sum_eq_zero
    intro t _
    obtain ⟨W,hw,_⟩ := h.factor t
    rw [map_mul,map_pow,hw,mul_pow,← pow_mul,mul_assoc,(h.sites t).res.pad]
    exact X_pow_dvd_iff.mp (dvd_mul_right _ _) _ (by omega)
  exact coeff_eq_zero_of_natDegree_lt ((upper h.toScene h.res hb).trans_lt (by omega))

theorem orthogonal (hm : m = 1 ∨ m = 2) (hh : Low H 5) : M (G^m*H) = 0 := by
  rw [Trace.expand hh,Finset.mul_sum,(h.res 512).sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [mul_left_comm,(h.res 512).scalar,h.vanish hm (Finset.mem_range.mp hi),mul_zero]

end Fitted
namespace Fitted

variable (h : Fitted P Q R G f l J M o)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem weighted (i : Fin 5) (H : Plane K) (m : ℕ) (hj : j < 6) :
    ((o i).μ (pull (o i).p (G^m*H))).coeff (6*m+j) =
      (atCurve (o i).p H*((atCurve (o i).p (pderiv 1 G))^m*(o i).μ (y K^m))).coeff j := by
  obtain ⟨W,hw,hw'⟩ := h.factor i
  let D := atCurve (o i).p (pderiv 1 G)
  have hm := (h.sites i).res
  rw [map_mul,map_pow,hw,mul_pow,← pow_mul,mul_assoc,hm.pad,add_comm,coeff_X_pow_mul]
  have ht : x K^6 ∣ W^m*pull (o i).p H -
      (along D*y K)^m*along (atCurve (o i).p H) := by
    rw [show W^m*pull (o i).p H - (along D*y K)^m*along (atCurve (o i).p H) =
      (W^m-(along D*y K)^m)*pull (o i).p H + (along D*y K)^m*
        (pull (o i).p H - along (atCurve (o i).p H)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (hw'.trans (sub_dvd_pow_sub_pow ..)) _)
      (dvd_mul_of_dvd_right (pull_const ..) _)
  have he := Agree.coeff (hm.agree ht) hj
  rw [mul_comm _ (along _),hm.scalar,mul_pow,← map_pow,hm.scalar] at he
  exact he

theorem isolate (i : Fin 5) (hm : m = 1 ∨ m = 2) (hj : j < 6) (hl : 6*m+j ≤ 12) :
    (atCurve (o i).p (cofactor (centres o) i)*
      ((atCurve (o i).p (pderiv 1 G))^m*(o i).μ (y K^m))).coeff j = 0 := by
  let H := cofactor (centres o) i
  have he := h.sum (G := G^m*H) hl (by
    intro _ k
    rw [map_mul,map_pow,eval_mul,eval_pow,h.border_zero,zero_pow (by omega : m ≠ 0),zero_mul])
  rw [h.orthogonal hm (show Low H 5 from (cofactor_monic _ _).bound),coeff_zero,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at he
  · exact (h.weighted i H m hj).symm.trans he.symm
  intro k _ hk
  have ht : atCurve (o k).p H = 0 := by
    unfold H cofactor
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ k⟩)
    simp [centres]
  rw [h.weighted k H m hj,ht,zero_mul,coeff_zero]

theorem slope_ne (i : Fin 5) : (atCurve (o i).p (pderiv 1 G)).eval 0 ≠ 0 := by
  have ht := FourClusters.at_zero (h.quintic.slope i) (by decide)
  rw [eval_mul,eval_C] at ht
  exact (mul_ne_zero_iff.mp (ht.trans_ne h.family.mass_ne)).1

theorem centered_moment (i : Fin 5) (hm : m = 1 ∨ m = 2)
    (hk : k ≤ 6) (hl : 6*m+k ≤ 13) : X^k ∣ (o i).μ (y K^m) := by
  have ha : IsCoprime X (atCurve (o i).p (cofactor (centres o) i)) := by
    simpa using coprime_linear (cofactor_ne h.sep i)
  have hb : IsCoprime X (atCurve (o i).p (pderiv 1 G)) := by
    simpa using coprime_linear (h.slope_ne i)
  apply (hb.pow (m := k) (n := m)).dvd_of_dvd_mul_left
  apply ha.pow_left.dvd_of_dvd_mul_left
  exact X_pow_dvd_iff.mpr fun j hj => h.isolate i hm (by omega) (by omega)

end Fitted

end J2.Five400
