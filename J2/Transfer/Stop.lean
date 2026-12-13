module

public import J2.Transfer.Rotate
public import J2.Univariate.Orders

/-! # Endpoint of the auxiliary polynomial at zero defect -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P H G T : Plane K} {ω v : Weight}
  {A B E L a : ℤ}

theorem row_cross (hp : IsWeightedHomogeneous ω H A) (hg : IsWeightedHomogeneous ω G B) :
    (A:Polynomial K)*row H*Polynomial.derivative (row G) -
      (B:Polynomial K)*row G*Polynomial.derivative (row H) =
      Polynomial.C (-(ω 1:K))*row (jac H G) := by
  have h := congrArg row (euler_cross hp hg 0)
  simp only [flux,ite_true,map_sub,map_mul,map_intCast,map_neg,
    row_deriv_x,row_y,mul_one] at h
  rw [map_neg,map_intCast]
  exact h

theorem row_ne_top (hu : 0 < ω 1) (h : IsWeightedHomogeneous ω H A) (hn : H ≠ 0) :
    row H ≠ 0 :=
  profile_ne h (by decide : (0:Fin 2) ≠ 1) hu.ne' hn

theorem after_max (hu : 0 < ω 1) (hv : After ω v)
    (hh : IsWeightedHomogeneous ω H A) (ht : Top v H a) :
    ω 1*a = (ω 1*v 0-ω 0*v 1)*(row H).natDegree + v 1*A := by
  have hx := profile_top hh (by decide : (0:Fin 2) ≠ 1) hu.ne' ht.nonzero
  rw [profile_zero] at hx
  have hr (m : Exponent) (hm : m ∈ H.support) :
      ω 1*wt v m = (ω 1*v 0-ω 0*v 1)*wt (axis 0) m + v 1*A := by
    rw [← wt_eq_of_mem hh hm,wt_axis,wt_pair,wt_pair]; ring
  apply le_antisymm
  · obtain ⟨m,hm,he⟩ := ht.realized
    rw [← he,hr _ hm]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (hx.bound _ hm) hv.det.le) _
  · obtain ⟨m,hm,he⟩ := hx.realized
    rw [← he,← hr _ hm]
    exact mul_le_mul_of_nonneg_left (ht.bound _ hm) hu.le

theorem after_extrema {d e : ℤ} (hu : 0 < ω 1) (hv : After ω v)
    (hh : IsWeightedHomogeneous ω H A) (hg : IsWeightedHomogeneous ω G B)
    (he : A*(row G).natDegree = B*(row H).natDegree)
    (hf : Top v H d) (hk : Top v G e) : A*e = B*d := by
  apply mul_left_cancel₀ hu.ne'
  linear_combination A*after_max hu hv hg hk - B*after_max hu hv hh hf +
    (ω 1*v 0-ω 0*v 1)*he

variable [CharZero K] [IsAlgClosed K]

theorem stop_row_degree (hu : 0 < ω 1) (ha : 0 < A) (hc : 0 < E)
    (hh : IsWeightedHomogeneous ω H A) (hg : IsWeightedHomogeneous ω G B)
    (ht : IsWeightedHomogeneous ω T (A+B-E))
    (hn : H ≠ 0) (gn : G ≠ 0) (tn : T ≠ 0) (he : jac H G = T) (hj : jac H T = 0)
    (hd : 0 < (row H).natDegree)
    (hm : ∀ z : K, (row H).rootMultiplicity z ≠ (row H).natDegree) :
    A*(row G).natDegree = B*(row H).natDegree := by
  have h₁ := row_ne_top hu hh hn
  have h₂ := row_ne_top hu hg gn
  have h₃ := row_ne_top hu ht tn
  have hr : RowRel A (A+B-E) (row H) (row T) := by
    have h := row_cross hh ht
    rw [hj,map_zero,mul_zero,sub_eq_zero] at h
    exact h
  have hs := row_cross hh hg
  rw [he] at hs
  obtain ⟨S,hS,hw⟩ := clock_of_stop h₁ h₂ h₃ ha hc
    (neg_ne_zero.mpr (Int.cast_ne_zero.mpr hu.ne')) hr hs
  have hhigh : 1 < S.natDegree := by
    by_contra! hle
    obtain ⟨z,hz⟩ := hw.linear_root hd hle
    exact hm z hz
  have hdeg := congrArg Polynomial.natDegree hS
  rw [Polynomial.natDegree_mul h₁ h₂,Polynomial.natDegree_mul h₃ hw.nonzero] at hdeg
  have he₁ : (↑(row H).natDegree:ℤ)+(row G).natDegree =
      (row T).natDegree + (S.natDegree:ℤ) := by omega
  have he₂ := congrArg (Nat.cast : ℕ → ℤ) (hw.degree hd hhigh)
  rw [Nat.cast_mul,Nat.cast_mul,Int.toNat_of_nonneg hc.le,Int.toNat_of_nonneg ha.le] at he₂
  linear_combination A*he₁ + hr.degrees ha h₁ h₃ hd - he₂

end J2
