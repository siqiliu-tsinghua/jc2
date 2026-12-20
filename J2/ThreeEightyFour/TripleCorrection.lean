module

public import J2.Poles.Column
public import J2.Poles.Face
import J2.GD.Jet.Quotient
import J2.Local.Improve

/-! # A common correction before taking the square of the quotient -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.TripleColumn
open MvPolynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K]
    {P Q R : Plane K} {J : K} {f : Polynomial K}

theorem correct_row_face (h : Face 3 4 4 3 20 P Q f J) (hz : f.rootMultiplicity 0 = 1) :
    ∃ c : K, x K^5 ∣ Q^3-P^4-C c*(x K^4*(P*Q^2)) := by
  have hj : localJac 12 16 P Q = C J*x K^25 := h.equation
  have hw : x K^25 ∣ localJac 12 48 P (Q^3-P^4) := by
    have ha : localJac 12 48 P (P^4) = 0 := by
      have ht := localJac_pow 12 12 P P 4
      rw [show localJac 12 12 P P = 0 by unfold localJac;ring,mul_zero] at ht
      exact ht
    rw [localJac_sub,ha,sub_zero,show localJac 12 48 P (Q^3) =
      ↑(3:ℕ)*Q^(3-1)*localJac 12 16 P Q from localJac_pow 12 16 P Q 3,hj]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hn : border P ≠ 0 := by rw [h.first]; exact pow_ne_zero 3 h.monic.ne_zero
  have hm : 0 < (border P).natDegree := by rw [h.first,Polynomial.natDegree_pow,h.degree];decide
  have ho : (border P).rootMultiplicity 0 = 3 := by
    rw [h.first,order_pow h.monic.ne_zero,hz,mul_one]
  have hi : x K^1 ∣ Q^3-P^4 := by
    rw [pow_one]
    apply x_dvd
    simp [h.first,h.second,← pow_mul]
  have hd (i : ℕ) (hi : 0 < i) (hl : i < 4) (hu : x K^i ∣ Q^3-P^4) :
      x K^(i+1) ∣ Q^3-P^4 := by
    apply GD.bracket_step (z := 0) hw (by decide) rfl hn hm hu (by omega)
    rw [ho]
    intro k he
    change (12:ℤ)*k = (48-i)*3 at he
    omega
  obtain ⟨U,hU⟩ := hd 3 (by decide) (by decide)
    (hd 2 (by decide) (by decide) (hd 1 (by decide) (by decide) hi))
  rw [hU] at hw
  have ht := GD.bracket_order hw (by decide)
  have hr : RowRel 12 16 (border P) (border Q) := by
    have ht := congrArg border hj
    rw [border_localJac,map_mul,map_pow,border_x,zero_pow (by decide : 25 ≠ 0),mul_zero,
      sub_eq_zero] at ht
    rw [RowRel,ht,mul_comm (Polynomial.derivative _)]
  have hv : RowRel 12 (48-↑(3+1:ℕ)) (border P) (border (P*Q^2)) := by
    rw [map_mul,map_pow]
    exact (show RowRel 12 12 (border P) (border P) from rfl).mul (hr.pow 2)
  have hg : border (P*Q^2) ≠ 0 := by
    rw [map_mul,map_pow,h.second]
    exact mul_ne_zero hn (pow_ne_zero _ (pow_ne_zero _ h.monic.ne_zero))
  obtain ⟨c,hc⟩ : ∃ c, border U = Polynomial.C c*border (P*Q^2) := by
    by_cases hu : border U = 0
    · exact ⟨0,by simp [hu]⟩
    obtain ⟨c,_,hc⟩ := ht.unique hv (by decide) hn hu hg
    exact ⟨c,hc⟩
  refine ⟨c,?_⟩
  rw [hU,show 3+1 = 4 by decide,mul_left_comm (C c),← mul_sub,pow_succ (x K) 4]
  exact mul_dvd_mul_left _ (x_dvd (by rw [map_sub,map_mul,border_C,hc,sub_self]))

theorem correct_row (h : Data 3 4 4 3 20 5 P Q R f J) (hz : f.rootMultiplicity 0 = 1) :
    ∃ c : K, x K^5 ∣ Q^3-P^4-C c*(x K^4*(P*Q^2)) := correct_row_face h.toFace hz

theorem cube_shift (c : K) (hc : x K^5 ∣ Q^3-P^4-C c*(x K^4*(P*Q^2))) :
    x K^5 ∣ (Q-C (c/3)*(x K^4*P))^3-P^4 := by
  obtain ⟨D,hD⟩ := hc
  refine ⟨D + 3*C (c/3)^2*x K^3*P^2*Q - C (c/3)^3*x K^7*P^3,?_⟩
  have he : (C c : Plane K) = 3*C (c/3) := by
    have ht := congrArg (fun t : K => (C t : Plane K)) (show c = 3*(c/3) by ring)
    simpa [map_ofNat] using ht
  rw [he] at hD
  linear_combination hD

theorem corrected (h : Data 3 4 4 3 20 5 P Q R f J) (hz : f.rootMultiplicity 0 = 1) :
    ∃ V S, Data 3 4 4 3 20 5 P V S f J ∧ x K^5 ∣ V^3-P^4 := by
  obtain ⟨c,hc⟩ := correct_row h hz
  let V := Q-C (c/3)*(x K^4*P)
  have hb : Bound (dir 1 5) V ((80:ℕ)*↑(5:ℕ)) := by
    apply h.table.second.sub
    exact ((((bound_x K _).pow 4).mul h.table.first).C_mul _).mono (by decide)
  obtain ⟨S,ht⟩ := table h.table.monic (by decide) (by decide) h.table.first hb
  refine ⟨V,S,{ h with second := ?_, equation := ?_, table := ht },cube_shift c hc⟩
  · simp [V,h.second]
  · change localJac 12 16 P (Q-C (c/3)*(x K^4*P)) = C J*x K^25
    rw [localJac_sub,localJac_C_mul,show localJac 12 16 P (x K^4*P) =
        x K^4*localJac 12 12 P P from localJac_pad (by decide : (12:ℤ) ≤ 16) 12 P P,
      show localJac 12 12 P P = 0 by unfold localJac;ring,mul_zero,mul_zero,sub_zero]
    exact h.equation

end J2.ThreeEightyFour.TripleColumn
