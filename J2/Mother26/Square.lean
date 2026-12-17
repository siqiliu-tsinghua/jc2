module

public import J2.Mother26.Contacts
public import J2.CommonRow.Square
public import J2.DoubleRim.Read

/-! # Exact square approximation of order seventeen, of residual width fifteen -/

@[expose] public section
noncomputable section
namespace J2.Mother26
open Polynomial Residue Poles CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q T R : Plane K} {f g : K[X]} {a b d J : K} {i : ℕ}

namespace Frame
variable (h : Frame P Q f a J)
include h

theorem short (he : x K^36 ∣ Q^2-P^3) (ht : border T = f)
    (hd : x K^18 ∣ P-T^2) : False := by
  obtain ⟨U,hu⟩ := tangent_dvd h.first h.second ht h.monic.ne_zero he hd
  obtain ⟨V,hv⟩ := hd
  have hs : x K^18 ∣ Q-P*T := by
    apply x_pow_cancel (P := 2) (by rw [map_ofNat]; norm_num)
    refine ⟨x K^18*U+V*T,?_⟩
    unfold tangent at hu
    linear_combination hu+T*hv
  obtain ⟨W,hw⟩ := hs
  obtain ⟨R,S,_,hr,_,hn⟩ := h.moments
  obtain ⟨L,_,hl⟩ := hr.div
  apply hn
  apply x_dvd_entry _ (by decide : 17 < 18)
  apply low_cancel hr.low hr.monic (V := 1) (by rw [map_one]; exact ⟨0,1,by simp⟩)
    (H := L-y K*T)
  exact ⟨y K*W,by linear_combination y K*hw-hl⟩

theorem rows (hr : PowerRow 2 (tilt b P) i g) (hi : i ≤ 17) :
    30 ≤ g.natDegree ∧ 6 ≤ g.rootMultiplicity 0 ∧ 24 ≤ g.rootMultiplicity a ∧
    (i < 17 → 32 ≤ g.natDegree) := by
  have hh : PowerRow 2 P i g := by
    have he : PowerRow 2 (tilt (-b) (tilt b P)) i g := hr.shift (by decide : 0 < 1) _
    simpa [tilt_add] using he
  have h₁ := h.light hh hi
  have h₂ := h.heavy hh hi
  have := Cover.two_orders hr.nz h.unit
  omega

theorem square (he : x K^36 ∣ Q^2-P^3) (hp : Rim 32 (tilt b P) d) :
    ∃ T R : Plane K, tilt b P = T^2+x K^17*R ∧ border T = f ∧
      Rim 16 T d ∧ Rim 15 R d ∧ (border R).natDegree = 30 ∧
      (border R).rootMultiplicity 0 = 6 ∧ (border R).rootMultiplicity a = 24 := by
  have hm : MonicY (tilt b P) 64 :=
    Approx.monic_level (h.leftHigh.tilt (by decide) b) (by decide)
      (by rw [border_tilt,h.first]; exact h.monic.pow _)
      (by rw [border_tilt,h.first,natDegree_pow,h.degree])
  obtain ⟨T,ht,hT,hl⟩ := hp.square_root (m := 16) hm (by decide)
  have ht' := hT.border_sqrt h.degree h.monic (by decide)
    ((border_tilt b P).trans h.first) hl
  have hn : ¬ x K^18 ∣ tilt b P-T^2 := by
    rintro ⟨R,hr⟩
    apply h.short he ((border_tilt (-b) T).trans ht')
    refine ⟨tilt (-b) R,?_⟩
    have hw := congrArg (tilt (-b)) hr
    simpa only [map_sub,map_pow,map_mul,tilt_add,neg_add_cancel,tilt_zero,
      show tilt (-b) (x K) = x K from subst_x _ _] using hw
  obtain ⟨i,R,hr,hr'⟩ := first_nonzero_row
    (show tilt b P-T^2 ≠ 0 from fun h₀ => hn (by rw [h₀]; exact dvd_zero _))
  have hi : 0 < i := by
    by_contra! hi
    have hh := congrArg border hr
    rw [show i = 0 by omega,pow_zero,one_mul,map_sub,map_pow,border_tilt,h.first,
      ht',sub_self] at hh
    exact hr' hh.symm
  have hj : i ≤ 17 := by
    by_contra! hj
    exact hn (by rw [hr]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ hj) _)
  have hv := h.rows (b := b) (g := border R) ⟨hi,hr',T,R,hr,rfl⟩ hj
  have hx := (entry_row R i _).trans_ne
    (show (border R).coeff (border R).natDegree ≠ 0 from leadingCoeff_ne_zero.mpr hr')
  rw [← hr] at hx
  have hw := hl _ (MvPolynomial.mem_support_iff.mpr hx)
  rw [wt_axis,idx_right] at hw
  obtain rfl : i = 17 := by omega
  have hh := hp.sub (ht.power 2)
  rw [hr] at hh
  have hs : Rim 15 R d := DoubleRim.unpad hh rfl
  have hy := hs.vertical_degree _ (MvPolynomial.mem_support_iff.mpr
    (show entry R 0 (border R).natDegree ≠ 0 from (border_coeff ..).symm.trans_ne
      (leadingCoeff_ne_zero.mpr hr')))
  rw [wt_axis,idx_right] at hy
  have := Cover.two_orders hr' h.unit
  exact ⟨T,R,by rw [← hr];ring,ht',ht,hs,by omega,by omega,by omega⟩

end Frame

end J2.Mother26
