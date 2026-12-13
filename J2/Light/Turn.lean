module

public import J2.Light.Lift
public import J2.Moment.Turn
public import J2.Univariate.Reverse

/-! # The inverse of a finite horizontal place in a rectangular table -/

@[expose] public section
noncomputable section
namespace J2.Moment
open Polynomial Residue Light

variable {K : Type*} [Field K] {P Q : Plane K} {m n M N j i l k : ℕ} {z J : K}

theorem Box.border_reverse (hp : Box P m M) (hd : (slice P M).natDegree = m) :
    border (turn m M P) = (slice P M).reverse := by
  rw [reverse,hd]
  ext t
  rw [border_coeff,coeff_reflect]
  rcases le_or_gt t m with hl|hl
  · rw [revAt_le hl,slice_coeff]
    exact hp.read (Nat.sub_add_cancel hl) (Nat.add_zero M)
  rw [revAt_eq_self_of_lt hl,coeff_eq_zero_of_natDegree_lt (hd.trans_lt hl)]
  change entry _ 0 t = 0
  rw [← slice_coeff,(turn_bound _ _ _).right.slice_zero (by omega),coeff_zero]

theorem Box.regular [CharZero K] [IsAlgClosed K] (hp : Box P m M) (hq : Box Q n N)
    (hj : localJac m n P Q = MvPolynomial.C J*x K^i) (hn : J ≠ 0)
    (hc : (m:ℤ)+n-i = j+1) (hd : (slice P M).natDegree = m)
    (hz : z ≠ 0) (ho : (slice P M).rootMultiplicity z = k) (hk : 0 < k)
    (hm : k < M) (he : l*k = M) (ht : GD.lightTest M 1 k = false) :
    ∃ p : Polynomial K, x K^M ∣ subst (x K) (x K^l*y K+along p) (turn m M P) := by
  have hr : (border (turn m M P)).rootMultiplicity z⁻¹ = k := by
    rw [hp.border_reverse hd,order_reverse _ hz,ho]
  have hv := row_center_starts (show border (turn m M P) ≠ 0 by
    intro hh; rw [hh,rootMultiplicity_zero] at hr; omega) hr
  have ht' : localJac M N (center z⁻¹ (turn m M P)) (center z⁻¹ (turn n N Q)) =
      x K^(M+N-1)*(MvPolynomial.C (-J)*(y K+MvPolynomial.C z⁻¹)^j) := by
    rw [center,localJac_subst_y,hp.turn_eqn hq hj hc,← Nat.cast_add (R := ℤ),
      ← Nat.cast_one (R := ℤ),← Nat.cast_sub (by omega : 1 ≤ M+N),Int.toNat_natCast]
    simp [y,mul_left_comm,mul_comm]
  obtain ⟨U,path,_,hb⟩ := GD.unit_lower (c := 1) hv hk (by omega) ht'
    (by simp [hn,hz]) ht
  have hu : Deep l M U := by
    have hh := weaken (u := l) (v := 1) hb hk (by rw [one_mul,he])
    rw [Nat.cast_one,← Nat.cast_mul,he] at hh
    exact hh
  obtain ⟨p,_,rfl⟩ := arc path
  have hw := hu.subst_dvd (dvd_refl _) (dvd_mul_right _ (y K))
  rw [subst_subst,subst_x,map_add,subst_y,subst_along] at hw
  exact ⟨p,hw⟩

end J2.Moment
