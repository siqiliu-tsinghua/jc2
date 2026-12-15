module

public import J2.ElevenFive.Constant
public import J2.ElevenFive.Shapes

/-! # The three normalized families of elevenfold 3 to 5 angles in characteristic 29 -/

@[expose] public section
noncomputable section
namespace J2.ElevenFive
open Polynomial

variable {K : Type*} [Field K] {a b t J : K} {f g l : Polynomial K} {m n i j : ℕ}

local notation "L" => Good.linear
local notation "Φ" => frobenius K 29

def family (m n : ℕ) (t : K) := L 1^m*L t^n

theorem dilate_linear (d a : K) : Good.dilate d (L a) = L (a*d) := by
  rw [Good.linear,map_add,map_one,map_mul,Good.dilate_C,Good.dilate_X,← mul_assoc,← map_mul]
  rfl

theorem family_dilate (ha : a ≠ 0) (b : K) (m n : ℕ) :
    Good.dilate a⁻¹ (L a^m*L b^n) = family m n (b/a) := by
  rw [map_mul,map_pow,map_pow,dilate_linear,dilate_linear,mul_inv_cancel₀ ha,← div_eq_mul_inv]
  rfl

variable [CharP K 29]

theorem Special.seven_contraction (h : Special (L a^7*L b^3) (L a^2*L b^5) (L a^6*L b^15)) :
    contract 29 (L a^20*L b^21) = (L b).map Φ := by
  have hz : L (0:K) = 1 := by simp [Good.linear]
  have hh := h.test 0 (by rw [hz]; ring)
  rw [hz,Polynomial.map_one,one_pow,mul_one] at hh
  rw [show (L a^7*L b^3)^4*(L a^2*L b^5)^25 =
    L a^20*L b^21*(L a^2*L b^4)^29 by ring,Good.contract_mul_power (by decide)] at hh
  simp only [Polynomial.map_pow,Polynomial.map_mul] at hh
  have ha : (L a).map Φ ≠ 0 := by rw [frob_linear]; exact Good.linear_ne _
  have hb : (L b).map Φ ≠ 0 := by rw [frob_linear]; exact Good.linear_ne _
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 4 hb))
  linear_combination hh

theorem Special.two_contraction (h : Special (L a^2*L b^3) (L a^13*L b^5) (L a^10*L b^15)) :
    contract 29 (L a^14*L b^21) = (L b).map Φ := by
  have hh := h.test a (by ring)
  rw [show (L a^2*L b^3)^4*(L a^13*L b^5)^25 =
    L a^14*L b^21*(L a^11*L b^4)^29 by ring,Good.contract_mul_power (by decide)] at hh
  simp only [Polynomial.map_pow,Polynomial.map_mul] at hh
  have ha : (L a).map Φ ≠ 0 := by rw [frob_linear]; exact Good.linear_ne _
  have hb : (L b).map Φ ≠ 0 := by rw [frob_linear]; exact Good.linear_ne _
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 13 ha) (pow_ne_zero 4 hb))
  linear_combination hh

theorem Special.mixed_contraction (h : Special (L a^7*L b^2) (L a^2*L b^13) (L a^6*L b^10)) :
    contract 29 (L a^20*L b^14) = 1 := by
  have hh := h.test b (by ring)
  rw [show (L a^7*L b^2)^4*(L a^2*L b^13)^25 =
    L a^20*L b^14*(L a^2*L b^11)^29 by ring,Good.contract_mul_power (by decide)] at hh
  simp only [Polynomial.map_pow,Polynomial.map_mul] at hh
  have ha : (L a).map Φ ≠ 0 := by rw [frob_linear]; exact Good.linear_ne _
  have hb : (L b).map Φ ≠ 0 := by rw [frob_linear]; exact Good.linear_ne _
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 13 hb))
  linear_combination hh

inductive Mark : Polynomial K → K → Prop
  | positive (t : K) (h : (family 20 21 t).coeff 29 = t^29) : Mark (family 7 3 t) t
  | negative (t : K) (h : (family 14 21 t).coeff 29 = t^29) : Mark (family 2 3 t) t
  | mixed (t : K) (hn : t ≠ 0) (hu : t ≠ 1) (h : (family 20 14 t).coeff 29 = 0) :
      Mark (family 7 2 t) t

theorem read_contraction (ha : a ≠ 0) (h : contract 29 (L a^m*L b^n) = (L t).map Φ) :
    (family m n (b/a)).coeff 29 = (t/a)^29 := by
  have he := congrArg (fun p => coeff p 1) h
  rw [coeff_contract (by decide),one_mul,frob_linear] at he
  have hx : (L a^m*L b^n).coeff 29 = t^29 := by
    rw [← pow_one (L (t^29)),coeff_linear, Nat.choose_self,Nat.cast_one,one_mul,pow_one] at he
    exact he
  rw [← family_dilate ha,Good.coeff_dilate,hx,div_eq_mul_inv,mul_pow]

theorem Special.classify [IsAlgClosed K] (h : Special f g l) :
    ∃ a t, a ≠ 0 ∧ Mark (Good.dilate a f) t := by
  cases h.shape with
  | small a ha => exact (h.small ha).elim
  | large a b ha => exact (h.large ha).elim
  | seven a b ha =>
    refine ⟨a⁻¹,b/a,inv_ne_zero ha,?_⟩
    rw [family_dilate ha]
    exact .positive _ (read_contraction ha h.seven_contraction)
  | two a b ha =>
    refine ⟨a⁻¹,b/a,inv_ne_zero ha,?_⟩
    rw [family_dilate ha]
    exact .negative _ (read_contraction ha h.two_contraction)
  | mixed a b ha hb hab =>
    refine ⟨a⁻¹,b/a,inv_ne_zero ha,?_⟩
    rw [family_dilate ha]
    apply Mark.mixed _ (div_ne_zero hb ha) (fun e => hab ((div_eq_one_iff_eq ha).mp e).symm)
    have hh := h.mixed_contraction
    have hz : L (0:K) = 1 := by simp [Good.linear]
    rw [← Polynomial.map_one Φ,← hz] at hh
    simpa using read_contraction ha hh

end J2.ElevenFive
