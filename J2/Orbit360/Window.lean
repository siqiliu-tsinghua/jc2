module

public import J2.Orbit360.Octic
public import J2.OuterFour.Window

/-! # Removing the second-order addition to the larger output -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


variable [CharZero K]

theorem difference_order (hp : border P = f^3) (hf : f ≠ 0)
    (hj : localJac 6 8 P Q = MvPolynomial.C J*x K^9)
    (he : Q^3-P^4 = x K^i*U) (hi : i < 9) :
    RowRel 2 (24-i) f (border U) := by
  have hh : localJac 6 24 P (Q^3-P^4) = 3*Q^2*(MvPolynomial.C J*x K^9) := by
    rw [localJac_sub]
    have ha := localJac_pow 6 8 P Q 3
    have hb := localJac_pow 6 6 P P 4
    rw [hj] at ha
    rw [show localJac 6 6 P P = 0 by unfold localJac; ring,mul_zero] at hb
    change localJac 6 24 P (Q^3) = 3*Q^2*(MvPolynomial.C J*x K^9) at ha
    change localJac 6 24 P (P^4) = 0 at hb
    rw [ha,hb,sub_zero]
  have ht := localJac_pad (show 24-(i:ℤ) ≤ 24 by omega) 6 P U
  rw [show (24-(24-(i:ℤ))).toNat = i by omega] at ht
  rw [he,ht] at hh
  have h₀ : border (localJac 6 (24-i) P U) = 0 := by
    rw [← coeffX_zero,← coeffX_pad _ i 0,hh,mul_comm (MvPolynomial.C J),
      ← mul_assoc,mul_right_comm,mul_comm _ (x K^9)]
    exact coeffX_vanish (dvd_mul_right _ _) (by omega)
  rw [← coeffX_zero] at h₀
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_radial] at h₀
  norm_num [coeffX_zero,hp,derivative_pow,map_ofNat] at h₀
  unfold RowRel
  norm_num
  apply mul_left_cancel₀ (mul_ne_zero (show (3:K[X]) ≠ 0 by norm_num) (pow_ne_zero 2 hf))
  linear_combination h₀

theorem angle_fix (hp : border P = f^3) (hq : border Q = f^4)
    (hs : f.rootMultiplicity z = 1) (hd : 0 < f.natDegree)
    (hj : localJac 6 8 P Q = MvPolynomial.C J*x K^9) :
    ∃ c, x K^3 ∣ (fixQ 2 c P Q)^3-P^4 := by
  obtain ⟨U,hU⟩ := OuterFour.window hp hq hs hd hj
  have hf := ne_zero_of_natDegree_gt hd
  have hr := difference_order hp hf hj hU (by decide)
  have he : RowRel 2 22 f (f^11) := by
    unfold RowRel
    norm_num [derivative_pow,map_ofNat]
    ring
  obtain ⟨c,hc⟩ : ∃ c, border U = C c*f^11 := by
    by_cases hu : border U = 0
    · exact ⟨0,by simp [hu]⟩
    obtain ⟨c,_,hc⟩ := hr.unique he (by decide) hf hu (pow_ne_zero _ hf)
    exact ⟨c,hc⟩
  obtain ⟨W,hW⟩ := x_dvd (P := U-MvPolynomial.C c*(Q^2*P)) (by
    rw [map_sub,map_mul,border_C,map_mul,map_pow,hp,hq,hc]; ring)
  let d := c/3
  have h₃ : 3*MvPolynomial.C (σ := Fin 2) d = MvPolynomial.C c := by
    rw [← map_ofNat MvPolynomial.C,← map_mul,show 3*d = c by unfold d; ring]
  refine ⟨d,W+3*MvPolynomial.C d^2*Q*x K*P^2-MvPolynomial.C d^3*x K^3*P^3,?_⟩
  rw [fixQ]
  linear_combination hU+x K^2*hW-x K^2*Q^2*P*h₃

theorem normal (h : Face 3 4 2 5 8 P Q f J) (hs : f.rootMultiplicity z = 1) :
    ∃ c, x K^4 ∣ (fixQ 2 c P Q)^3-P^4 := by
  have hd : 0 < f.natDegree := by rw [h.degree]; decide
  obtain ⟨c,U,hU⟩ := angle_fix h.first h.second hs hd h.equation
  have hr := difference_order h.first h.monic.ne_zero (fix_face h c).equation hU (by decide)
  have hn : border U = 0 := by
    by_contra he
    have := hr.orders (by decide) h.monic.ne_zero he hd z
    rw [hs] at this
    omega
  obtain ⟨V,hv⟩ := x_dvd hn
  exact ⟨c,V,by rw [hU,hv,← mul_assoc,← pow_succ]⟩

end J2.Orbit360
