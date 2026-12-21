module

public import J2.ThreeNinetyOne.Eleven.ThirteenTranslate

/-! # Translating the first variation of the seventh power -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

namespace Fold
local notation "L" => Good.linear
variable {s : K}

/-- The five directions of the first variation in the double pole case. -/
def ray (s t a b q : K) :=
  C s*X^2*L 1^38 + C t*X^2*L 1^39 + C a*X^2*L 1^40 +
    C b*X^3*L 1^40 + C q*X^7*L 1^40

/-- The explicit representative in the translated variable. -/
def cycle (y : K[X]) (s t a b d : K) :=
  C s^7*(y^39-2*y^32+y^25) + C t^7*(y^46-2*y^39+y^32) +
  C a^7*(y^4-2*y^46+y^39) + C b^7*(y^11-3*y^4+3*y^46-y^39) +
  5*C d*(y^32-3*y^25+5*y^18-5*y^11+3*y^4-y^46)

theorem degree_cycle (s t a b d : K) : (cycle (L 1) s t a b d).natDegree < 49 := by
  have hl : (L (1:K)).natDegree ≤ 1 := by simpa using lin_degree (1:K) 1
  unfold cycle
  compute_degree!
  omega

theorem shift_cycle (s t a b d : K) : shift (cycle (L 1) s t a b d) = cycle X s t a b d := by
  have he : (L (1:K)).comp (X-1) = X := shift_line
  simp only [shift,cycle,add_comp,sub_comp,mul_comp,pow_comp,C_comp,ofNat_comp,he,Nat.cast_ofNat]

theorem at18 (s t a b d : K) : (cycle X s t a b d).coeff 18 = 25*d := by
  simp only [cycle,← map_pow,← map_ofNat C 5,← map_ofNat C 2,← map_ofNat C 3,
    ← map_mul,coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow]
  norm_num
  ring

theorem at25 (s t a b d : K) : (cycle X s t a b d).coeff 25 = s^7 - 15*d := by
  simp only [cycle,← map_pow,← map_ofNat C 5,← map_ofNat C 2,← map_ofNat C 3,
    ← map_mul,coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow]
  norm_num
  ring

variable [CharP K 7]

theorem seventh_line : (X:K[X])^7 = L 1^7 - 1 := by
  rw [linear,map_one,one_mul,add_pow_char _ _ 7,one_pow,add_sub_cancel_left]

def unfolded (y : K[X]) (s t a b q : K) :=
  C s^7*X^14*y^25 + C t^7*X^14*y^32 + C a^7*X^14*y^39 +
    C b^7*X^21*y^39 + C q^7*X^49*y^39

theorem unfold_ray (s t a b q : K) :
    Agree 49 (L 1^4*ray s t a b q^7) (unfolded (L 1) s t a b q) := by
  have ha := high_unit (linear_zero (1:K))
  rw [show L 1^4*ray s t a b q^7 = (L 1^49)^5*unfolded (L 1) s t a b q by
    simp only [ray,unfolded,add_pow_char _ _ 7]; ring]
  simpa only [one_pow,one_mul] using (ha.pow 5).mul
    (Agree.refl (unfolded (L 1) s t a b q))

set_option maxHeartbeats 850000 in
theorem cyclic (s t a b q d : K) :
    Agree 49 (L 1^4*(ray s t a b q^7 + C d*(5*L 1^35*carry (X^7))))
      (cycle (L 1) s t a b d) := by
  let y := L (1:K)
  rw [mul_add]
  apply ((unfold_ray s t a b q).add (Agree.refl _)).trans
  have h₇ : (X:K[X])^7 = y^7 - 1 := seventh_line
  have ha : (X:K[X])^49 ∣ y^49 - 1 := high_unit (linear_zero 1)
  obtain ⟨r,hr⟩ := ha
  rw [Agree]
  refine ⟨C q^7*y^39 + r *
    (C a^7*y^4+C b^7*(y^11-3*y^4)+5*C d*(y^32-3*y^25+5*y^18-5*y^11+3*y^4)),?_⟩
  rw [mul_add (X^49),← mul_assoc (X^49) r,← hr]
  unfold unfolded cycle carry
  rw [show (X:K[X])^14 = (X^7)^2 by ring,show (X:K[X])^21 = (X^7)^3 by ring,h₇]
  unfold y
  ring

end Fold

end Thirteen

end J2.ThreeNinetyOne.Eleven
