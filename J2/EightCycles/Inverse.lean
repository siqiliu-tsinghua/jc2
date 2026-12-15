module

public import J2.EightCycles.Reduction
public import J2.EightCycles.Span

/-! # The first Frobenius multiplier at a simple root -/

@[expose] public section
noncomputable section
namespace J2.EightCycles
open Check.Packed Polynomial

variable {K ι : Type*} [Field K] [CharP K 97] {t v : K}
    {s : Finset ι} {a b : ι → K}

def modulus : Word := word [62,63,17,42,27,2,10,89,1]

def slope : Word := word [63,34,126,108,10,60,623,8]

def raw : Word := prod (prod indet indet) (prod (prod slope slope) slope)

def factorRow : Row := [43,37,35,56,25,20,47,38]

omit [CharP K 97] in
theorem model_ok (ht : (model K).IsRoot t) : Encodes t modulus 0 := by
  have he := at_ok t [62,63,17,42,27,2,10,89,1]
  suffices atPoint t [62,63,17,42,27,2,10,89,1] = 0 from this ▸ he
  norm_num [model,IsRoot] at ht
  norm_num [atPoint]
  linear_combination ht

omit [CharP K 97] in
theorem raw_ok (t : K) : Encodes t raw (weight (model K) t) := by
  have hs : Encodes t slope ((derivative (model K)).eval t) := by
    have he := at_ok t [63,34,126,108,10,60,623,8]
    suffices atPoint t [63,34,126,108,10,60,623,8] = (derivative (model K)).eval t from
      this ▸ he
    norm_num [atPoint,model,derivative_mul,derivative_pow]
    ring
  simpa only [raw,weight,sq,pow_succ,pow_zero,one_mul] using
    ((variable_word t).mul (variable_word t)).mul ((hs.mul hs).mul hs)

theorem inverse_weight (ht : (model K).IsRoot t) :
    weight (model K) t^48 * atPoint t factorRow = 1 := by
  have hf := model_ok ht
  have hw := at_ok t [67,79,94,2,2,56,25,27]
  have he := equal_ok (by decide : 0 < 97) hf (raw_ok t) hw
    (q := [84,27,64,45,63,61,1,8,27,95,34,15,14,5,60,70]) (by decide +kernel)
  rw [← he] at hw
  have hs := at_ok t [43,85,87,94,12,33,83,76]
  rw [raised_ok (by decide : 0 < 97) hf hw hs (d := 48)
    (cs := [([33,32,46,85,83,69,26,45],[77,33,8,68,68,84,12]),
      ([92,8,34,87,79,39,17,67],[94,69,11,74,23,28,70]),
      ([48,58,15,81,44,0,70,95],[5,57,39,13,34,54,93]),
      ([68,89,86,54,64,4,34,25],[67,74,8,80,85,90,54]),
      ([67,79,94,2,2,56,25,27],[83,47,75,85,56,81,68,60,41,28,85,65,0,8])]) (by decide +kernel)] at hs
  exact equal_ok (by decide : 0 < 97) hf (hs.mul (at_ok t factorRow)) (word_one t)
    (q := [14,67,90,10,69,46,22]) (by decide +kernel)

theorem regular (t : K) (ht : (model K).IsRoot t) : weight (model K) t ≠ 0 := by
  intro hz
  have := inverse_weight ht
  simp [hz] at this

theorem next_value (ht : (model K).IsRoot t) (hv : v^2*weight (model K) t = 1) :
    v^97 = v*atPoint t factorRow := by
  have hh := congrArg (fun x : K => x^48) hv
  simp only [mul_pow,← pow_mul,one_pow] at hh
  have he : v^(2*48) = atPoint t factorRow := by
    apply mul_right_cancel₀ (pow_ne_zero 48 (regular t ht))
    rw [hh,mul_comm,inverse_weight ht]
  rw [show 97 = 2*48+1 by rfl,pow_succ,he,mul_comm]

end J2.EightCycles
