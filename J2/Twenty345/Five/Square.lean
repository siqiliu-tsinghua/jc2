module

public import J2.Twenty345.Five.Positions
public import J2.Twenty345.Poles

/-! # The square congruence determines four low coefficients of the complementary factor -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Five
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {F : Type*} [Field F] [CharP F 5] {G U V E : Polynomial F} {z w r : F} {j : ℕ}

theorem root_square (hz : G.eval z ≠ 0) {b k : F} (hk : k ≠ 0)
    (h : (X-C z)^5 ∣ C b*E^2-C k*G^2) :
    ∃ a, a ≠ 0 ∧ (X-C z)^5 ∣ G-C a*E := by
  have he := eval_dvd (x := z) h
  simp only [eval_pow,eval_sub,eval_X,eval_C,sub_self,zero_pow (by decide : 5 ≠ 0),
    zero_dvd_iff,eval_mul,sub_eq_zero] at he
  have hn : E.eval z ≠ 0 := fun e => mul_ne_zero hk (pow_ne_zero 2 hz)
    (by rw [← he,e,zero_pow (by decide : 2 ≠ 0),mul_zero])
  let a := G.eval z/E.eval z
  have ha : a*E.eval z = G.eval z := div_mul_cancel₀ _ hn
  have hb : k*a^2 = b := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hn)
    rw [mul_assoc,← mul_pow,ha,he]
  have hj : (G+C a*E).eval z ≠ 0 := by
    rw [eval_add,eval_mul,eval_C,ha]
    grind only
  refine ⟨a,div_ne_zero hz hn,?_⟩
  apply (Residue.coprime_linear hj).pow_left.dvd_of_dvd_mul_right
  obtain ⟨W,hW⟩ := h
  refine ⟨-C k⁻¹*W,?_⟩
  apply mul_left_cancel₀ (C_ne_zero.mpr hk)
  rw [← hb,map_mul,map_pow] at hW
  have hh : C k*C k⁻¹ = (1 : Polynomial F) := by rw [← map_mul,mul_inv_cancel₀ hk,map_one]
  linear_combination -hW + (X-C z)^5*W*hh

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z₀ : ResidueField A} {i : ι}
variable {w₀ : ResidueField A} {B : Polynomial A}
variable [CharP (ResidueField A) 5]

theorem Centers.square (p : Centers s x m z₀ w₀ j) (h : Patch s x m u)
    (l : Law s x m B) (hb : B.natDegree ≤ 1) (hu : u ∣ 5) :
    ∃ E : Polynomial (ResidueField A), E.natDegree ≤ B.natDegree ∧
      (X-C z₀)^5 ∣ part s (red x) m 0 - E*(X-C w₀)^j := by
  obtain ⟨b,k,_,hk,hd⟩ := h.five_square l (by omega) rfl p.left hu
  rw [part_same p.right.doubles p.count,part_same p.right.singles p.light,
    ← pow_mul,mul_assoc _ ((X-C w₀)^(j*4)),← pow_add,
    show j*4+(5-2*j) = 5+j*2 by have := p.bound;omega,pow_add,pow_mul] at hd
  let q := X-C w₀
  let R := B.map (residue A)
  let e := C b*R^2
  have hv := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (fifth_dvd q z₀)
    ((q^j)^2)) e
  have hx : (X-C z₀)^5 ∣ C (b*q.eval z₀^5)*(R*q^j)^2 - C k*(part s (red x) m 0)^2 := by
    convert dvd_sub hd hv using 1
    simp only [e,R,q,map_mul,map_pow]
    ring
  obtain ⟨a,_,ha⟩ := root_square (part_nonzero p.left.extra) hk hx
  rw [← mul_assoc] at ha
  exact ⟨_,(natDegree_C_mul_le _ _).trans natDegree_map_le,ha⟩

end J2.Twenty345.Five
