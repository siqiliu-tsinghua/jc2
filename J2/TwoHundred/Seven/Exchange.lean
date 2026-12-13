module

public import J2.TwoHundred.Seven.Frame

/-! # First polynomial exchange for the conjugate sevenfold groups -/

@[expose] public section
noncomputable section
namespace J2.TwoHundred.Seven
open Polynomial Residue

variable {K : Type*} [Field K] {P Q R T U : Plane K} {f g : Polynomial K} {a J : K}
  {e i j : ℕ}

def factor (a : K) (g : Polynomial K) := C (a^2)⁻¹*g
def move (T : Plane K) := subst (x K) (y K+x K) T

theorem factor_ne (ha : a ≠ 0) (hg : g ≠ 0) : factor a g ≠ 0 :=
  mul_ne_zero (C_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ ha))) hg

structure ExchangeData (e : ℕ) (P T : Plane K) (a : K) (g : Polynomial K) : Prop extends
    Frame e P a g where
  nz : a ≠ 0
  gm : g.Monic
  gd : g.natDegree = 3
  gn : g.eval 0 ≠ 0
  eqn : Exchange.scale 2 (factor a g) T = vertical (factor a g)^(2*e)*light e P

theorem Frame.exchange (h : Frame e P a g) (ha : a ≠ 0) (hm : g.Monic)
    (hd : g.natDegree = 3) (hn : g.eval 0 ≠ 0) : ∃ T, ExchangeData e P T a g := by
  obtain ⟨T,he⟩ := Exchange.inverse (k := 2*e) (by decide : 0 < 2)
    (factor_ne ha hm.ne_zero) h.grid h.box (by
      intro i
      rw [factor,mul_pow,← map_pow,C_mul_dvd (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ ha)))]
      exact h.divisible i)
  exact ⟨T,h,ha,hm,hd,hn,he⟩

namespace ExchangeData

variable (h : ExchangeData e P T a g)
include h

theorem row (hi : i ≤ 2*e) : coeffX T i = factor a g^(2*e-i)*coeffX (light e P) (2*i) := by
  apply mul_left_cancel₀ (pow_ne_zero i (factor_ne h.nz h.gm.ne_zero))
  rw [← Exchange.row (by decide : 0 < 2),h.eqn,← map_pow,coeffX_vertical_mul,
    ← mul_assoc,← pow_add,Nat.add_sub_of_le hi]

theorem initial : ∃ c : K, c ≠ 0 ∧ border T = C c*g^(2*e)*X^e := by
  obtain ⟨c,hc,he⟩ := h.toFrame.initial
  refine ⟨((a^2)⁻¹)^(2*e)*c,mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ h.nz))) hc,?_⟩
  rw [← coeffX_zero,h.row (Nat.zero_le _),Nat.sub_zero,mul_zero,coeffX_zero,he,
    factor,mul_pow,map_mul,map_pow]
  ring

theorem base : ∃ c : K, c ≠ 0 ∧ border (move T) = C c*g^(2*e)*X^e := by
  obtain ⟨c,hc,he⟩ := h.initial
  refine ⟨c,hc,?_⟩
  simp only [move,border_subst,map_add,border_x,border_y,add_zero,comp_X,he]

theorem light_dvd (hi : i ≤ 2*e) :
    ∃ p : Polynomial K, coeffX T i = g^(2*e-i)*p ∧
      ∀ j, i+2*j < 2*e → p.coeff j = 0 := by
  refine ⟨C (((a^2)⁻¹)^(2*e-i))*coeffX (light e P) (2*i),?_,?_⟩
  · rw [h.row hi,factor,mul_pow,map_pow]; ring
  intro j hj
  rw [coeff_C_mul,coeffX_coeff]
  apply mul_eq_zero_of_right
  by_contra hn
  have hh := h.bounds (MvPolynomial.mem_support_iff.mpr hn)
  rw [idx_left,idx_right] at hh
  omega

end ExchangeData

theorem Sheet.exchange [CharZero K] [IsAlgClosed K] (h : Sheet P Q R f g a J) :
    ∃ T U : Plane K, ExchangeData 3 P T a g ∧ ExchangeData 4 Q U a g ∧
      localJac 6 8 (move T) (move U) =
        MvPolynomial.C (J/2)*x K^13*move (vertical (factor a g)) := by
  obtain ⟨hp,hq⟩ := h.frames
  obtain ⟨T,ht⟩ := hp.exchange h.nz h.gm h.gd h.nonzero
  obtain ⟨U,hu⟩ := hq.exchange h.nz h.gm h.gd h.nonzero
  have hj : localJac 12 16 (light 3 P) (light 4 Q) = MvPolynomial.C J*x K^26 := by
    have he := inward_source hp.floor hq.floor h.equation
    rw [Int.cast_one,one_mul J] at he
    exact he
  have hb : localJac 6 8 T U = MvPolynomial.C (J/2)*x K^13*vertical (factor a g) := by
    have he := Exchange.source (n := 13) (by decide : 0 < 2)
      (factor_ne h.nz h.gm.ne_zero) ht.eqn hu.eqn hj rfl
    norm_num at he
    exact he
  refine ⟨T,U,ht,hu,?_⟩
  rw [move,move,localJac_subst_y,hb,map_mul,map_mul,map_pow,subst_x,subst_C,
    map_add,show MvPolynomial.pderiv 1 (y K) = 1 from MvPolynomial.pderiv_X_self 1,
    show MvPolynomial.pderiv 1 (x K) = 0 from MvPolynomial.pderiv_X_of_ne (by decide),
    add_zero,mul_one]
  rfl

end J2.TwoHundred.Seven
