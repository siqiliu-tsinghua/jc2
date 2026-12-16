module

public import J2.IntegralTwo.Data
public import J2.IntegralAxis.Root

/-! # Centered normalization and reversal of the first two corrections -/

@[expose] public section
noncomputable section
namespace J2.IntegralTwo
open Polynomial IntegralAxis GD

variable {K : Type*} [Field K] {P Q : Plane K} {p k n : ℕ} {J j h v w s u a b c d r t : K}
    {R A B F G H I M N U V W T : Polynomial K}

variable {f g z e φ ψ : Polynomial K}

theorem Data.shift (h : Data A B H j s u a b d) (r : K) :
    Data (taylor r A) (taylor r B) (taylor r H) j s (u+r*s) a (b+r*a) d := by
  have hc (x : K) : taylorAlgHom r (C x) = C x := taylor_C r x
  have hd (A : Polynomial K) : (taylorAlgHom r A).natDegree = A.natDegree := natDegree_taylor A r
  refine ⟨by rw [natDegree_taylor,h.degA],by rw [natDegree_taylor,h.degB],
    by rw [natDegree_taylor]; exact h.degH,h.jn,?_,?_,?_,?_⟩
  · have e := congrArg (taylorAlgHom r) h.angle
    simp only [br,map_sub,map_mul,map_natCast,hc,shift_derivative] at e
    exact e
  · by_contra! he
    exact h.motion.elim (· he.1) (· (by simpa [he.1] using he.2))
  · have e := h.width
    rw [← hd] at e
    simp only [map_sub,map_mul,map_ofNat,map_pow,shift_flow] at e
    exact e
  have e := congrArg (taylorAlgHom r) h.response
  simp only [map_sub,map_add,map_mul,map_ofNat,shift_flow,hc] at e
  exact e

theorem Data.scale (h : Data A B H j s u a b d) (hr : r ≠ 0) (ht : t ≠ 0) :
    Data (C r*A) (C t*B) (C r*H) (r*t*j) s u a b (r*d) := by
  refine ⟨by rw [natDegree_C_mul hr,h.degA],by rw [natDegree_C_mul ht,h.degB],
    (natDegree_C_mul_le ..).trans_lt h.degH,mul_ne_zero (mul_ne_zero hr ht) h.jn,?_,
    h.motion,?_,?_⟩
  · rw [map_mul,map_mul,← h.angle]
    simp only [br,derivative_C_mul]
    ring
  · rw [scale_flow,show 4*(C r*A)*(C r*H)-(C r*flow 4 2 s u A)^2 =
      C (r^2)*(4*A*H-flow 4 2 s u A^2) by rw [map_pow]; ring]
    exact (natDegree_C_mul_le ..).trans h.width
  rw [scale_flow,scale_flow,scale_flow,map_mul]
  linear_combination C r*h.response

theorem Data.normalize [CharZero K] (h : Data A B H j s u a b d) :
    ∃ (A B H : K[X]) (j s u a b d : K), Data A B H j s u a b d ∧
    A.Monic ∧ B.Monic ∧ A.coeff 7 = 0 := by
  obtain ⟨r,hr⟩ := kill_next (n := 7) h.degA
  have ha : taylor r A ≠ 0 := ne_zero_of_natDegree_gt
    (show 0 < (taylor r A).natDegree by rw [natDegree_taylor,h.degA]; decide)
  have hb : taylor r B ≠ 0 := ne_zero_of_natDegree_gt
    (show 0 < (taylor r B).natDegree by rw [natDegree_taylor,h.degB]; decide)
  have hl := (h.shift r).scale (inv_ne_zero (leadingCoeff_ne_zero.mpr ha))
    (inv_ne_zero (leadingCoeff_ne_zero.mpr hb))
  refine ⟨_,_,_,_,_,_,_,_,_,hl,?_,?_,?_⟩
  · rw [mul_comm]; exact GD.unit_monic ha
  · rw [mul_comm]; exact GD.unit_monic hb
  rw [coeff_C_mul,hr,mul_zero]

theorem Data.mirror (h : Data A B H j s u a b d) :
    Agree 8 (4*reflect 8 A*reflect 8 H) (spin 8 0 s u (reflect 8 A)^2) ∧
    Agree 8 (2*reflect 8 H)
      (spin 8 4 s u (spin 8 0 s u (reflect 8 A))+spin 8 0 a b (reflect 8 A)) := by
  have hf := (flow_le 4 2 s u A).trans h.degA.le
  have hl := mirror_order (show (4*A*H-flow 4 2 s u A^2).natDegree+8 ≤ 8+8 by
    have := h.width; omega)
  rw [mul_assoc,pow_two,reflect_sub,← Nat.cast_ofNat (R := Polynomial K) (n := 4),
    mirror_nat,reflect_mul _ _ h.degA.le h.degH.le,reflect_mul _ _ hf hf,Nat.cast_ofNat,
    ← mul_assoc,← pow_two,mirror_flow h.degA.le (by decide) (m := 0) rfl] at hl
  refine ⟨hl,?_⟩
  have hr := congrArg (reflect 8) h.response
  rw [reflect_sub,reflect_add,← Nat.cast_ofNat (R := Polynomial K) (n := 2),
    mirror_nat,Nat.cast_ofNat,mirror_flow hf (by decide) (m := 4) rfl,
    mirror_flow h.degA.le (by decide) (m := 0) rfl,
    mirror_flow h.degA.le (by decide) (m := 0) rfl] at hr
  unfold Agree
  rw [← sub_sub,hr,add_sub_cancel_left]
  exact mirror_order (by simp)

end J2.IntegralTwo
