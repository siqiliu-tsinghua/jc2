module

public import J2.MomentLimit.Width
public import J2.Light.Turn

/-! # Common integral depth from the two leading moment coefficients -/

@[expose] public section
noncomputable section
namespace J2.MomentLimit
open Polynomial Residue Moment Light

variable {K : Type*} [Field K] {P Q B R S T : Plane K}
    {m k l a b E F i N : ℕ} {c : ℤ} {p q : Polynomial K}
variable {d s : ℕ}
variable {j u : ℕ} {z J : K} [CharZero K] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem partner_at (hp : (border P).rootMultiplicity z = m) (hq : border Q ≠ 0)
    (hm : 0 < m) (hd : s < d) (hE : E = d*m) (hF : F = d*l)
    (hj : localJac E F P Q = x K^(E+F-s)*T) :
    (border Q).rootMultiplicity z = l := by
  have h₁ : s < E := by
    rw [hE]
    exact hd.trans_le (Nat.le_mul_of_pos_right _ hm)
  have h₂ := congrArg border hj
  rw [border_localJac,map_mul,map_pow,border_x,zero_pow (by omega : E+F-s ≠ 0),
    zero_mul,sub_eq_zero,mul_comm (derivative _)] at h₂
  have hrel : RowRel E F (border P) (border Q) := h₂
  have hn : border P ≠ 0 := by
    intro he
    rw [he,rootMultiplicity_zero] at hp
    omega
  have ho := hrel.orders (by omega) hn hq
    (hm.trans_le (hp.symm.le.trans (order_le_degree _ _))) z
  rw [hp] at ho
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < E)
  calc
    _ = F*m := by exact_mod_cast ho
    _ = E*l := by rw [hE,hF]; ring

theorem regular_at (h : Mark P Q m p) (g : Mark P (y K*Q) m q)
    (hp : (slice P m).eval 0 = 1) (hq : border Q ≠ 0)
    (hm : 0 < m) (hd : s < d) (hE : E = d*m) (hF : F = d*l)
    (hj : localJac E F P Q = x K^(E+F-s)*T)
    (hz : (border P).rootMultiplicity z = m) (hn : (border T).eval z ≠ 0)
    (ho : Odd l) (hh : ((E:ℤ)+i-F)*m = E) (hi : p.coeff i = 0 → p = 0)
    (hh' : ((E:ℤ)+j-F)*m = 2*E) (hj' : p = 0 → q.coeff j ≠ 0) :
    ∃ L : Polynomial K, x K^E ∣ subst (x K) (x K^d*y K+along L) P := by
  suffices ∃ G : Polynomial K, Deep d E (move G P) by
    obtain ⟨G,hG⟩ := this
    have hw := hG.subst_dvd (dvd_refl _) (dvd_mul_right _ (y K))
    rw [move,subst_subst,subst_x,moveY,map_sub,subst_y,subst_along,sub_eq_add_neg,← map_neg] at hw
    exact ⟨_,hw⟩
  by_cases h₀ : p.coeff i = 0
  · obtain rfl := hi h₀
    have ht := partner_at hz hq hm hd hE hF hj
    have hu : Starts (center z Q) l := row_center_starts hq ht
    have hv : border (center z P) = X^m := by
      obtain ⟨B,R,hr,hB,_⟩ := (h.poly_unit hp).jet hm (by decide : 0 < 1)
      have he : border P = (X-C z)^m := by
        rw [← hB]
        exact eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C z).pow _) hr.monic.border_monic
          (by rw [← hz,hB]; exact pow_rootMultiplicity_dvd _ _)
          (by rw [hr.monic.border_degree,natDegree_pow,natDegree_X_sub_C,mul_one])
      rw [border_center,he,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right]
    have hj₀ : localJac E F (center z P) (center z Q) = x K^(E+F-s)*center z T := by
      rw [center,localJac_subst_y,hj]; simp [y]
    have hnt : (border (center z T)).eval 0 ≠ 0 := by simpa [border_center,eval_comp] using hn
    have h₁ := h.shift hm (-C z)
    have h₂ := h.next g hm (-C z)
    rw [show move (-C z) = center z by simp [move,moveY,center]] at h₁ h₂
    rw [mul_zero,add_zero] at h₂
    obtain ⟨G,hG⟩ := full_width h₁ h₂ hv hu hm hd hE hF hj₀ hnt ho hh' (hj' rfl)
    have he : move G (center z P) = move (G-C z) P := by
      simp [move,moveY,center,subst_subst,sub_eq_add_neg,add_comm,add_left_comm]
    exact ⟨_,he ▸ hG⟩
  have hle := (Nat.le_mul_of_pos_left m (by omega : 0 < d)).trans_eq hE.symm
  obtain ⟨G,_,hG⟩ := h.locate hm hp (power_of_jac_at hj)
    (by exact_mod_cast (Nat.mul_le_mul_right m hd.le).trans_eq hE.symm) h₀ hh
    (k := d) (by omega) hE.symm.le
  rw [← Nat.cast_mul,← hE] at hG
  exact ⟨G,hG⟩

omit [IsAlgClosed K] in
theorem partner (hp : (border P).rootMultiplicity z = m) (hq : border Q ≠ 0)
    (hm : 0 < m) (hd : 1 < d) (hE : E = d*m) (hF : F = d*l)
    (hj : localJac E F P Q = x K^(E+F-1)*T) :
    (border Q).rootMultiplicity z = l :=
  partner_at hp hq hm hd hE hF hj

theorem regular (h : Mark P Q m p) (g : Mark P (y K*Q) m q)
    (hp : (slice P m).eval 0 = 1) (hq : border Q ≠ 0)
    (hm : 0 < m) (hd : 1 < d) (hE : E = d*m) (hF : F = d*l)
    (hj : localJac E F P Q = x K^(E+F-1)*T)
    (hz : (border P).rootMultiplicity z = m) (hn : (border T).eval z ≠ 0)
    (ho : Odd l) (hh : ((E:ℤ)+i-F)*m = E) (hi : p.coeff i = 0 → p = 0)
    (hh' : ((E:ℤ)+j-F)*m = 2*E) (hj' : p = 0 → q.coeff j ≠ 0) :
    ∃ L : Polynomial K, x K^E ∣ subst (x K) (x K^d*y K+along L) P :=
  regular_at h g hp hq hm hd hE hF hj hz hn ho hh hi hh' hj'

theorem rectangle (hp : Box P m E) (hq : Box Q l F)
    (he : localJac m l P Q = MvPolynomial.C J*x K^u) (hn : J ≠ 0)
    (hc : (m:ℤ)+l-u = k+1)
    (ht : (slice P E).eval 0 = 1) (ht' : (slice Q F).eval 0 = 1)
    (hv : (slice P E).natDegree = m) (hz : z ≠ 0) (hr : (slice P E).rootMultiplicity z = m)
    (hm : 0 < m) (hd : 1 < d) (hE : E = d*m) (hF : F = d*l) (ho : Odd l)
    (h : Mark (Moment.turn m E P) (Moment.turn l F Q) m p)
    (g : Mark (Moment.turn m E P) (y K*Moment.turn l F Q) m q)
    (hh : ((E:ℤ)+i-F)*m = E) (hi : p.coeff i = 0 → p = 0)
    (hh' : ((E:ℤ)+j-F)*m = 2*E) (hj' : p = 0 → q.coeff j ≠ 0) :
    ∃ L : Polynomial K, x K^E ∣ subst (x K) (x K^d*y K+along L) (Moment.turn m E P) := by
  have h₁ : 0 < E := hE ▸ Nat.mul_pos (by omega) hm
  have hj : localJac E F (Moment.turn m E P) (Moment.turn l F Q) =
      x K^(E+F-1)*(MvPolynomial.C (-J)*y K^k) := by
    rw [hp.turn_eqn hq he hc,show ((E:ℤ)+F-1).toNat = E+F-1 by omega]
    ring
  have h₂ : border (Moment.turn l F Q) ≠ 0 := by
    have hx := hq.turn_top ht'
    rw [slice_border] at hx
    intro h₀
    rw [h₀,coeff_zero] at hx
    exact zero_ne_one hx
  exact regular h g (hp.turn_top ht) h₂ hm hd hE hF hj
    (z := z⁻¹) (by rw [hp.border_reverse hv,order_reverse _ hz,hr])
    (by simp [hn,hz]) ho hh hi hh' hj'

end J2.MomentLimit
