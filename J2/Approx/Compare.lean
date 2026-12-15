module

public import J2.Approx.Free
public import J2.Approx.PowerZoom
public import J2.GD.Orders

/-! # Recovery of powers from the high coefficients of a finite set of rows -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K] {S T P : Plane K} {f g : K[X]} {m n l q : ℕ}

namespace Approx

theorem align_power [IsAlgClosed K] (hn : 0 < n) (hf : f ≠ 0) (he : f^n = g^n) :
    ∃ c : K, c^n = 1 ∧ f = C c*g := by
  have hg : g ≠ 0 := by
    intro hz
    rw [hz,zero_pow hn.ne'] at he
    exact pow_ne_zero _ hf he
  obtain ⟨p,hp⟩ := GD.dvd_of_orders (q := f) hg (fun z => by
    apply Nat.le_of_mul_le_mul_left _ hn
    rw [← order_pow hg,← order_pow hf,he])
  have hn' : p ≠ 0 := fun h => hf (by rw [hp,h,mul_zero])
  have hd := congrArg natDegree he
  rw [natDegree_pow,natDegree_pow] at hd
  have hi := Nat.eq_of_mul_eq_mul_left hn hd
  rw [hp,natDegree_mul hg hn'] at hi
  rw [eq_C_of_natDegree_eq_zero (by omega : p.natDegree = 0),mul_comm] at hp
  refine ⟨p.coeff 0,?_,hp⟩
  rw [hp,mul_pow,← map_pow] at he
  apply C_injective (R := K)
  rw [map_one]
  exact mul_right_cancel₀ (pow_ne_zero n hg) (he.trans (one_mul _).symm)

variable [CharZero K]

/-- On each of the first l rows, knowing only the entries at and above
the degree of the linearized power determines the root, up to a constant. -/
theorem compare_rows [IsAlgClosed K] (hn : 1 < n) (hl : 0 < l) (hm : 0 < m)
    (hs : (border S).natDegree = m)
    (he : ∀ i < l, ∀ j, (n-1)*m ≤ j → entry (S^n-T^n) i j = 0) :
    ∃ c : K, c^n = 1 ∧ x K^l ∣ S-MvPolynomial.C c*T := by
  have hd : (border S^n-border T^n).natDegree < (n-1)*m := by
    by_contra! hle
    have hh := he 0 hl _ hle
    rw [entry,← border_coeff,map_sub,map_pow,map_pow,coeff_natDegree,
      leadingCoeff_eq_zero] at hh
    rw [hh,natDegree_zero] at hle
    exact Nat.not_le.mpr (Nat.mul_pos (by omega) hm) hle
  obtain ⟨c,hc,h₀⟩ := align_power (by omega) (ne_zero_of_natDegree_gt (hs.trans_gt hm))
    (GD.power_unique (by omega) hs hm hd)
  let V := MvPolynomial.C c*T
  have ht : border S = border V := by rw [show V = _ from rfl,map_mul,border_C,h₀]
  have hv : V^n = T^n := by rw [show V = _ from rfl,mul_pow,← map_pow,hc,map_one,one_mul]
  rw [← hv] at he
  refine ⟨c,hc,?_⟩
  change x K^l ∣ S-V
  by_contra hh
  obtain ⟨i,W,hw,hw'⟩ := first_nonzero_row (show S-V ≠ 0 by
    rintro h; exact hh (by rw [h]; exact dvd_zero _))
  have hi : 0 < i := by
    by_contra! h
    have hb := congrArg border hw
    rw [show i = 0 by omega,pow_zero,one_mul,map_sub,ht,sub_self] at hb
    exact hw' hb.symm
  have hi' : i < l := by
    by_contra! h
    exact hh (by rw [hw]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ h) _)
  obtain ⟨Z,hZ,hz⟩ := correction V W hi n
  have hv' : border V ≠ 0 := ne_zero_of_natDegree_gt (by rw [← ht,hs]; exact hm)
  have hb : (n:K[X]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv'' := mul_ne_zero hb (pow_ne_zero (n-1) hv')
  have hg : (n-1)*m ≤ (border Z).natDegree := by
    rw [hz,natDegree_mul hv'' hw',natDegree_mul hb (pow_ne_zero _ hv'),natDegree_pow,← ht,hs]
    omega
  have ha := he i hi' _ hg
  rw [show S = V+x K^i*W by rw [← hw]; ring,hZ,add_sub_cancel_left,entry_row,
    coeff_natDegree,leadingCoeff_eq_zero,hz] at ha
  exact mul_ne_zero hv'' hw' ha

end Approx

theorem PowerRow.degree_of_lift [CharZero K] [IsAlgClosed K] (h : PowerRow n P q f)
    (hn : 1 < n) (hm : 0 < m) (hs : (border S).natDegree = m)
    (hd : x K^l ∣ P-S^n) (hq : q < l) : (n-1)*m ≤ f.natDegree := by
  by_contra! hlt
  obtain ⟨T,W,ht,hw⟩ := h.repr
  have hh (i : ℕ) (hi : i < q+1) (j : ℕ) (hj : (n-1)*m ≤ j) :
      entry (S^n-T^n) i j = 0 := by
    rw [show S^n-T^n = P-T^n-(P-S^n) by ring,entry_sub,x_dvd_entry hd (by omega : i < l),
      sub_zero,ht]
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|hu
    · rw [entry_row,hw,coeff_eq_zero_of_natDegree_lt (hlt.trans_le hj)]
    exact entry_x_pow_mul hu _ _
  obtain ⟨c,hc,ht'⟩ := Approx.compare_rows hn (by omega) hm hs hh
  have hv := dvd_add ((pow_dvd_pow _ hq).trans hd) (ht'.trans
    (sub_dvd_pow_sub_pow S (MvPolynomial.C c*T) n))
  rw [sub_add_sub_cancel,mul_pow,← map_pow,hc,map_one,one_mul] at hv
  apply h.nz
  ext j
  have hh' := x_dvd_entry hv (Nat.lt_succ_self q) j
  rw [ht,entry_row,hw] at hh'
  exact hh'.trans (coeff_zero _).symm

end J2
